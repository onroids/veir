import Veir.Parser.LLVM.Source.Equivalence

/-! Printing regenerated local names needs only printable global names and
nonempty function bodies. It does not require typing or reference validity. -/
namespace Veir.PrintableSource
open LLVMParserProp NameResolutionSketch LLVMSource.Equivalence

theorem digits_nameChars (h : digitsNum cs n) : ∀ c ∈ cs, nameChar c := by
  have digit {c n} (h : digitNum c n) : nameChar c := by cases h <;> decide
  induction h with
  | singleDigit h => simpa using digit h
  | digits _ h ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih c hc
    · simpa using List.mem_singleton.mp hc ▸ digit h

theorem bareName_generated (h : bareName stem) (n : Nat) : bareName (stem ++ toString n) := by
  have hd : ∀ c ∈ (toString n).toList, nameChar c := by
    simpa [toString, Nat.repr] using digits_nameChars (digitsNum_toDigits n)
  unfold bareName at h ⊢
  rw [String.toList_append]
  cases hs : stem.toList with
  | nil => simp [hs] at h
  | cons c cs =>
    simp only [hs] at h
    simpa [or_imp, forall_and] using And.intro h.1 (And.intro h.2 hd)

@[simp] theorem sourceName_bare (id : ValueId) : bareName id.sourceName := by
  cases id <;> apply bareName_generated <;> decide

@[simp] theorem blockName_bare (i : BlockId) : bareName (blockName i) :=
  bareName_generated (by decide) i

theorem bareName_label (h : bareName s) : labelName s := by
  refine ⟨?_, h.nameChars⟩
  intro he; subst s; exact h

/-- A token segment that can precede a valid end-of-file-terminated stream. -/
def Body (ts : List Token) : Prop :=
  ∀ t ∈ ts, IsValidToken t ∧ ¬t.isTrivia ∧ t ≠ .Eof

@[simp] theorem body_nil : Body [] := by simp [Body]
@[simp] theorem body_cons : Body (t :: ts) ↔
    (IsValidToken t ∧ ¬t.isTrivia ∧ t ≠ .Eof) ∧ Body ts := by simp [Body]
@[simp] theorem body_append : Body (xs ++ ys) ↔ Body xs ∧ Body ys := by
  constructor
  · intro h; exact ⟨fun t ht => h t (List.mem_append_left _ ht), fun t ht => h t (List.mem_append_right _ ht)⟩
  · rintro ⟨hx, hy⟩ t ht; exact (List.mem_append.mp ht).elim (hx t) (hy t)
@[simp] theorem body_flatMap (xs : List α) (f : α → List Token) :
    Body (xs.flatMap f) ↔ ∀ x ∈ xs, Body (f x) := by
  constructor
  · intro h x hx t ht; exact h t (List.mem_flatMap.mpr ⟨x, hx, ht⟩)
  · intro h t ht; obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht; exact h x hx t ht

theorem Body.intersperse {tss : List (List Token)} (h : ∀ ts ∈ tss, Body ts) (hs : Body sep) :
    Body (tss.intersperse sep).flatten := by
  induction tss with
  | nil => simp
  | cons ts tss ih =>
    cases tss with
    | nil => simpa using h ts (by simp)
    | cons u us => simpa using And.intro (h ts (by simp)) (And.intro hs (ih (by simp_all)))

theorem Body.eof (h : Body ts) : IsValidTokenStream (ts ++ [.Eof]) := by
  induction ts with
  | nil => exact .eof
  | cons t ts ih =>
    have ht := h t (by simp)
    exact .cons ht.1 ht.2.1 ht.2.2 (ih fun x hx => h x (by simp [hx]))

@[simp] theorem type_body (ty : LLType) : Body ty.tokens := by
  cases ty; simp [LLType.tokens, IsValidToken, Token.isTrivia]

@[simp] theorem value_body (v : ResolvedValue) : Body (unresolveValue v).tokens := by
  cases v <;> simp [unresolveValue, Value.tokens, IsValidToken, Token.isTrivia]

@[simp] theorem binop_body (op : BinOp) : Body op.tokens := by
  cases op <;> simp [BinOp.tokens, IsValidToken, Token.isTrivia]

@[simp] theorem inst_body (inst : ResolvedInst) : Body (unresolveInst inst).tokens := by
  cases inst with
  | bin inst => cases inst; simp [unresolveInst, Inst.tokens, BinInst.tokens, IsValidToken, Token.isTrivia]
  | phi ty incoming =>
    simp only [unresolveInst, Inst.tokens, body_cons, body_append, type_body]
    refine ⟨by simp [IsValidToken, Token.isTrivia], Body.intersperse ?_ ?_⟩
    · intro ts hts
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hts
      obtain ⟨⟨pred, value⟩, _, rfl⟩ := List.mem_map.mp he
      simp [PhiIncoming.tokens, IsValidToken, Token.isTrivia]
    · simp [IsValidToken, Token.isTrivia]

@[simp] theorem terminator_body (ret : LLType) (term : ResolvedTerminator) :
    Body (unresolveTerminator ret term).tokens := by
  cases term <;> simp [unresolveTerminator, Terminator.tokens, TypeValue.tokens,
    IsValidToken, Token.isTrivia]

theorem blocks_body (ret : LLType) (next : Nat) (blocks : List (ResolvedBlock × BlockId)) :
    Body ((unresolveBlocks ret next blocks).flatMap BasicBlock.tokens) := by
  induction blocks generalizing next with
  | nil => simp [unresolveBlocks]
  | cons block blocks ih =>
    obtain ⟨block, id⟩ := block
    simp [unresolveBlocks, BasicBlock.tokens, Instruction.tokens, IsValidToken,
      Token.isTrivia, bareName_label (blockName_bare id), ih]
    rintro _ inst i _ rfl
    simp

theorem function_body (f : ResolvedFunction) (hn : bareName f.header.name) :
    Body (unresolveFunction f).tokens := by
  have hp : Body (((f.header.params.mapIdx fun i p => { p with name := (ValueId.param i).sourceName }).map
      Param.tokens).intersperse [.punct .comma]).flatten := by
    apply Body.intersperse
    · intro ts hts
      obtain ⟨param, hp, rfl⟩ := List.mem_map.mp hts
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
      simp [Param.tokens, IsValidToken, Token.isTrivia]
    · simp [IsValidToken, Token.isTrivia]
  simpa [unresolveFunction, FuncDef.tokens, FuncHeader.tokens, IsValidToken, Token.isTrivia, hn] using
    And.intro hp ((body_flatMap _ _).mp (blocks_body f.header.retType 0 f.blocks.toList.zipIdx))

theorem unresolveBlocks_length (ret : LLType) (next : Nat) (blocks : List (ResolvedBlock × BlockId)) :
    (unresolveBlocks ret next blocks).length = blocks.length := by
  induction blocks generalizing next with
  | nil => rfl
  | cons block blocks ih => cases block; simp [unresolveBlocks, ih]

theorem unresolve_wellFormed (m : ResolvedModule)
    (hn : ∀ f ∈ m.funcs, bareName f.header.name)
    (hb : ∀ f ∈ m.funcs, 0 < f.blocks.size) : (unresolveModule m).WellFormed := by
  constructor
  · intro f hf
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hf
    have hl : 0 < (unresolveFunction source).blocks.length := by
      simpa [unresolveFunction, unresolveBlocks_length] using hb source hs
    exact List.ne_nil_of_length_pos hl
  · apply Body.eof
    simpa only [unresolveModule, Module.tokens, body_flatMap, List.forall_mem_map] using
      fun f hf => function_body f (hn f hf)

/-- Text parsing recovers the regenerated source AST exactly. -/
theorem unresolve_parse_print (m : ResolvedModule)
    (hn : ∀ f ∈ m.funcs, bareName f.header.name)
    (hb : ∀ f ∈ m.funcs, 0 < f.blocks.size) :
    parse (unresolveModule m).print = .ok (unresolveModule m) :=
  parse_print_round_trip _ (unresolve_wellFormed m hn hb)


/-- The only names kept by unresolution are global function names. -/
def PrintableNames (m : ResolvedModule) : Prop :=
  ∀ f ∈ m.funcs, bareName f.header.name

theorem printableNames_of_equiv (h : m.Equiv n) (hn : PrintableNames n) : PrintableNames m := by
  intro f hf
  obtain ⟨g, hg, he⟩ := ResolvesList.mem_left h hf
  rw [function_name_eq he]
  exact hn g hg

theorem resolve_round_trip_of_refs (m : ResolvedModule)
    (hv : ∀ f ∈ m.funcs, ValidResolvedFunction f) :
    ∃ m', resolveModule (unresolveModule m) = some m' ∧ m'.Equiv m.normalizeLiterals := by
  obtain ⟨fs⟩ := m
  simp only [unresolveModule, resolveModule_iff, ResolvesModule, ResolvedModule.Equiv, ResolvedModule.normalizeLiterals]
  induction fs with
  | nil => exact ⟨⟨[]⟩, .nil, .nil⟩
  | cons f fs ih =>
    obtain ⟨g, hg, he⟩ := resolveFunction_round_trip f (hv f (by simp))
    obtain ⟨m', hr, hm⟩ := ih (fun x hx => hv x (by simp [hx]))
    exact ⟨⟨g :: m'.funcs⟩, .cons ((resolveFunction_iff _ _).mp hg) hr, .cons he.equiv hm⟩

end Veir.PrintableSource
