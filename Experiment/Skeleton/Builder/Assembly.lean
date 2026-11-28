import Experiment.Skeleton.Paths
import Experiment.Skeleton.Builder.ShapeLemmas

namespace Veir.SkeletonPrototype

variable {Code : Type} [IsOpCode Code]

/-- Restriction of containment positions to a subtree. This also shifts reference
interpretations, so allocation uses it only for reference-free shapes. Wiring
keeps the original global placement and absolute references. -/
def Placement.below (p : Placement) (prePath : OpPath) : Placement where
  operation path := p.operation (prePath ++ path)
  region path := p.region ⟨prePath ++ path.owner, path.index⟩
  block path := p.block ⟨⟨prePath ++ path.region.owner, path.region.index⟩, path.index⟩

theorem eraseReferences_no_refs {s : Operation Code}
    (hp : (eraseReferences s).at path = some op) :
    op.label.operands = #[] ∧ op.label.successors = #[] := by
  rw [eraseReferences_at] at hp
  obtain ⟨source, _, rfl⟩ := Option.map_eq_some_iff.mp hp
  cases source with
  | mk label regions => simp [eraseReferences_mk, Operation.label]

variable {ctx : WfIRContext Code} {p : Placement} {prePath : OpPath}

theorem OperationRealizes.fromBelow (h : OperationRealizes ctx (p.below prePath) path op)
    (emptyOperands : op.label.operands = #[]) (emptySuccessors : op.label.successors = #[]) :
    OperationRealizes ctx p (prePath ++ path) op := by
  refine ⟨h.inBounds, h.code, h.properties, h.attributes, h.results, ?_, ?_, ?_⟩
  · simpa [emptyOperands, Placement.below] using h.operands
  · simpa [emptySuccessors, Placement.below] using h.successors
  · simpa [Placement.below] using h.regions

theorem RegionRealizes.fromBelow (h : RegionRealizes ctx (p.below prePath) path region) :
    RegionRealizes ctx p ⟨prePath ++ path.owner, path.index⟩ region := by
  exact ⟨h.inBounds, h.parent, h.blocks⟩

theorem BlockRealizes.fromBelow (h : BlockRealizes ctx (p.below prePath) path block) :
    BlockRealizes ctx p ⟨⟨prePath ++ path.region.owner, path.region.index⟩, path.index⟩ block := by
  refine ⟨h.inBounds, h.parent, h.arguments, ?_⟩
  simpa [Placement.below, BlockPath.child, List.append_assoc] using h.operations

/-- Pointwise full-list assembly, separated from injectivity and mutation. -/
theorem OperationRealizes.assembleShape {s : Operation Code}
    (noReferences : ∀ path op, s.at path = some op →
      op.label.operands = #[] ∧ op.label.successors = #[])
    (root : OperationRealizes ctx p [] s)
    (children : ∀ step child, s.at [step] = some child →
      (p.below [step]).Realizes ctx child) :
    ∀ path op, s.at path = some op → OperationRealizes ctx p path op := by
  intro path op hp
  cases path with
  | nil => cases hp; exact root
  | cons step rest =>
    have he := Operation.at_append s [step] rest
    simp only [List.singleton_append] at he
    rw [he] at hp
    obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hobs := (children step child hc).operations rest op hp
    have hempty := noReferences (step :: rest) op (by simpa [he, hc] using hp)
    exact hobs.fromBelow hempty.1 hempty.2

theorem RegionRealizes.assembleShape {s : Operation Code}
    (regions : ∀ i region, s.regionAt ⟨[], i⟩ = some region →
      RegionRealizes ctx p ⟨[], i⟩ region)
    (children : ∀ step child, s.at [step] = some child →
      (p.below [step]).Realizes ctx child) :
    ∀ path region, s.regionAt path = some region → RegionRealizes ctx p path region := by
  rintro ⟨owner, i⟩ region hp
  cases owner with
  | nil => exact regions i region hp
  | cons step rest =>
    have he := Operation.regionAt_prefixed s [step] ⟨rest, i⟩
    simp only [List.singleton_append] at he
    rw [he] at hp
    obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
    exact ((children step child hc).regions ⟨rest, i⟩ region hp).fromBelow

theorem BlockRealizes.assembleShape {s : Operation Code}
    (blocks : ∀ r i block, s.blockAt ⟨⟨[], r⟩, i⟩ = some block →
      BlockRealizes ctx p ⟨⟨[], r⟩, i⟩ block)
    (children : ∀ step child, s.at [step] = some child →
      (p.below [step]).Realizes ctx child) :
    ∀ path block, s.blockAt path = some block → BlockRealizes ctx p path block := by
  rintro ⟨⟨owner, r⟩, i⟩ block hp
  cases owner with
  | nil => exact blocks r i block hp
  | cons step rest =>
    have he := Operation.blockAt_prefixed s [step] ⟨⟨rest, r⟩, i⟩
    simp only [List.singleton_append] at he
    rw [he] at hp
    obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp hp
    exact ((children step child hc).blocks ⟨⟨rest, r⟩, i⟩ block hp).fromBelow

/-- Pure full-list assembly. Injectivity is supplied separately, so this helper
also supports an embedded root. The detached builder can derive injectivity. -/
theorem Placement.Realizes.assembleShape {s : Operation Code}
    (injective : p.InjectiveOn s)
    (noReferences : ∀ path op, s.at path = some op →
      op.label.operands = #[] ∧ op.label.successors = #[])
    (root : OperationRealizes ctx p [] s)
    (regions : ∀ i region, s.regionAt ⟨[], i⟩ = some region →
      RegionRealizes ctx p ⟨[], i⟩ region)
    (blocks : ∀ r i block, s.blockAt ⟨⟨[], r⟩, i⟩ = some block →
      BlockRealizes ctx p ⟨⟨[], r⟩, i⟩ block)
    (children : ∀ step child, s.at [step] = some child →
      (p.below [step]).Realizes ctx child) : p.Realizes ctx s :=
  ⟨injective, OperationRealizes.assembleShape noReferences root children,
    RegionRealizes.assembleShape regions children, BlockRealizes.assembleShape blocks children⟩

/-- Every represented region already has an owner, so it cannot be one of the
still-detached direct regions being assembled around completed children. -/
theorem Placement.Realizes.region_ne_detached {s : Operation Code} (h : p.Realizes ctx s)
    {path : RegionPath} {region : Region (Operation Code)}
    {outer : RegionPtr} (detached : outer.getParent! ctx.raw = none)
    (hp : s.regionAt path = some region) : p.region path ≠ outer := by
  intro he
  have parent := (h.regions path region hp).parent
  rw [he, detached] at parent
  contradiction

/-- Every represented block belongs to an internal region. -/
theorem Placement.Realizes.block_ne_detached {s : Operation Code} (h : p.Realizes ctx s)
    {path : BlockPath} {block : Block (Operation Code)} {target : BlockPtr}
    (detached : target.getParent! ctx.raw = none)
    (hp : s.blockAt path = some block) : p.block path ≠ target := by
  intro he
  have parent := (h.blocks path block hp).parent
  rw [he, detached] at parent
  contradiction

end Veir.SkeletonPrototype
