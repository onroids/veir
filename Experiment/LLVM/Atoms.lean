import Experiment.Skeleton.Schema
import Experiment.LLVM.Source.Attributes

/-! Pure constructors for the supported LLVM fragment. -/

namespace Veir.LLVMFrontend

open LLVMParserProp NameResolutionSketch LLVMSource SkeletonPrototype

abbrev Op := SkeletonPrototype.Operation OpCode

def bodyBlock (function : OpPath) (index : Nat) : BlockPath := ⟨⟨function, 0⟩, index⟩

def leaf (code : Llvm) (props : propertiesOf code) (results : Array TypeAttr := #[])
    (operands : Array ValueRef := #[]) (successors : Array BlockPath := #[]) : Op :=
  .mk { code := ofDialect OpCode code
        properties := HasDialect.ofDialectProperties OpCode code props
        results, operands, successors } []

def constant (ty : LLType) (n : Int) : Op :=
  let .int w := ty
  leaf .mlir__constant { value := .integer (IntegerAttr.ofInt n (.signless w)) } #[lowerType ty]

/-- Shared by location scanning and emission: literals contribute exactly one at-use constant. -/
def literalOps (ty : LLType) : ResolvedValue → Array Op
  | .ref _ => #[]
  | .intConst n => #[constant ty n]

/-- Position scanning only inspects syntax; it never constructs or normalizes an attribute. -/
def literalOpCount : ResolvedValue → Nat
  | .ref _ => 0
  | .intConst _ => 1

theorem literalOps_size (ty : LLType) (v : ResolvedValue) :
    (literalOps ty v).size = literalOpCount v := by cases v <;> rfl

def functionOp (header : FuncHeader) (blocks : List (SkeletonPrototype.Block Op)) : Op :=
  .mk {
    code := ofDialect OpCode Llvm.func
    properties := HasDialect.ofDialectProperties OpCode Llvm.func {
      sym_name := ⟨header.name.toUTF8⟩
      function_type := {
        inputs := header.params.toArray.map (fun p => (lowerType p.ty).val)
        outputs := #[(lowerType header.retType).val] }
      extra := defaultFuncExtra } }
    [⟨blocks⟩]

def moduleOp (functions : List Op) : Op :=
  .mk {
    code := ofDialect OpCode Builtin.module
    properties := HasDialect.ofDialectProperties OpCode Builtin.module default
    attributes := defaultModuleAttrs }
    [⟨[⟨#[], functions⟩]⟩]

end Veir.LLVMFrontend
