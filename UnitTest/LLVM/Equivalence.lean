import Veir.Parser.LLVM.Equivalence
import UnitTest.LLVM.Fixtures

namespace Veir.LLVMFrontend.Equivalence.Examples

open LLVMParserProp NameResolutionSketch LLVMSource Skeleton Fixtures

def literalFunction (width : Nat) (value : Int) (localName : String) : ResolvedFunction :=
  ⟨⟨.int width, "literal", [⟨.int width, localName⟩]⟩, #[⟨[], .ret (.intConst value)⟩]⟩

theorem signless_and_local_names :
    function (literalFunction 8 300 "x") = function (literalFunction 8 44 "renamed") :=
  function_eq_of_equiv (by decide) (by decide) (EqModuloRenaming.equiv (by cbv))

theorem i1_signed_spellings :
    function (literalFunction 1 (-1) "x") = function (literalFunction 1 1 "x") :=
  function_eq_of_equiv (by decide) (by decide) (EqModuloRenaming.equiv (by cbv))

theorem i1_unsigned_attribute : (IntegerAttr.ofInt (-1) (.signless 1)).value = 1 := by decide

def permutedLoop : ResolvedFunction :=
  ⟨loopSource.header, #[⟨[], .br 1⟩,
    ⟨[.phi (.int 32) [(1, .ref (.inst 1)), (0, .intConst 0)],
      .bin (.bin .xor (.int 32) (.ref (.inst 0)) (.intConst 1))], .br 1⟩]⟩

theorem loop_equiv : loopSource.Equiv permutedLoop := by
  refine ⟨rfl, ?_⟩
  simp only [ResolvedFunction.normalizeLiterals, ResolvedFunction.eraseLocalNames,
    Array.toList_map, loopSource, permutedLoop, List.map_cons, List.map_nil]
  refine ResolvesList.cons ?_ (ResolvesList.cons ?_ .nil)
  · exact ⟨.nil, rfl⟩
  · refine ⟨ResolvesList.cons ?_ (ResolvesList.cons ?_ .nil), rfl⟩
    · exact ⟨rfl, List.Perm.swap _ _ _⟩
    · rfl

theorem loop_domains : FunctionDomain loopSource ∧ FunctionDomain permutedLoop := by
  constructor <;> apply functionDomain_iff.mpr <;> refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [loopSource, checkBlocks, collectBlockPredecessors, addPredecessor, checkPhi,
      ResolvedTerminator.successors, PhiInputsAgree]; rfl
  · unfold PhiTypes; decide
  · unfold ConditionTypes; decide
  · simp [permutedLoop, loopSource, checkBlocks, collectBlockPredecessors, addPredecessor, checkPhi,
      ResolvedTerminator.successors, PhiInputsAgree]; rfl
  · unfold PhiTypes; decide
  · unfold ConditionTypes; decide

theorem loop_phi_permutation : function loopSource = function permutedLoop :=
  function_eq_of_equiv loop_domains.1 loop_domains.2 loop_equiv

theorem module_phi_permutation :
    expand ⟨⟨[loopSource]⟩, by simpa [ModuleDomain] using loop_domains.1⟩ =
    expand ⟨⟨[permutedLoop]⟩, by simpa [ModuleDomain] using loop_domains.2⟩ :=
  expand_eq_of_equiv _ _ (.cons loop_equiv .nil)

#print axioms signless_and_local_names
#print axioms i1_signed_spellings
#print axioms i1_unsigned_attribute
#print axioms loop_phi_permutation
#print axioms module_phi_permutation

end Veir.LLVMFrontend.Equivalence.Examples
