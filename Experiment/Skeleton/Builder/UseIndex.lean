import Std.Data.HashMap.Lemmas

namespace Veir.SkeletonPrototype.Builder
/-- Right-to-left scan: each occurrence remembers the prior suffix head of its target. -/
structure Scan (Use Target : Type) [BEq Use] [Hashable Use] [BEq Target] [Hashable Target] where
  first : Std.HashMap Target Use := ∅
  next : Std.HashMap Use (Option Use) := ∅

def scan [BEq Use] [Hashable Use] [BEq Target] [Hashable Target]
    (rows : List (Use × Target)) : Scan Use Target :=
  rows.foldr (fun (u,v) state =>
    let next := state.first[v]?
    ⟨state.first.insert v u, state.next.insert u next⟩) {}

/-- The same scan on reversed rows gives previous uses. No per-target list searches remain. -/
structure UseIndex (Use Target : Type) [BEq Use] [Hashable Use] [BEq Target] [Hashable Target] where
  first : Std.HashMap Target Use
  next : Std.HashMap Use (Option Use)
  previous : Std.HashMap Use (Option Use)

def indexUses [BEq Use] [Hashable Use] [BEq Target] [Hashable Target]
    (rows : List (Use × Target)) : UseIndex Use Target :=
  let forward := scan rows
  ⟨forward.first, forward.next, (scan rows.reverse).next⟩

end Veir.SkeletonPrototype.Builder
