import Veir.Parser.NameResolutionSketch
import Veir.IR.Attribute

/-! Pure type translation and default attributes for the supported LLVM fragment.
These functions do not allocate or inspect graph nodes. -/

namespace Veir.LLVMSource

open LLVMParserProp NameResolutionSketch

def defaultFuncExtra : DictionaryAttr where
  entries := #[("CConv".toUTF8, .cconvAttr ⟨"ccc"⟩), ("linkage".toUTF8, .linkageAttr ⟨"external"⟩),
    ("unnamed_addr".toUTF8, .integerAttr { value := 0, type := .signless 64 }),
    ("visibility_".toUTF8, .integerAttr { value := 0, type := .signless 64 })]

def defaultModuleAttrs : DictionaryAttr where
  entries := #[("dlti.dl_spec".toUTF8, .dlSpecAttr ⟨"!llvm.ptr = dense<64> : vector<4xi64>, \
i1 = dense<8> : vector<2xi64>, i8 = dense<8> : vector<2xi64>, i16 = dense<16> : vector<2xi64>, \
i32 = dense<32> : vector<2xi64>, i64 = dense<[32, 64]> : vector<2xi64>, f16 = dense<16> : vector<2xi64>, \
f64 = dense<64> : vector<2xi64>, f128 = dense<128> : vector<2xi64>, \"dlti.endianness\" = \"little\""⟩),
    ("llvm.module_asm".toUTF8, .arrayAttr ⟨#[]⟩), ("llvm.target_triple".toUTF8, .stringAttr ⟨"".toUTF8⟩)]

def lowerType : LLType → TypeAttr
  | .int width => TypeAttr.of IntegerType (.signless width)

def instructionType : ResolvedInst → LLType
  | .bin (.bin _ ty _ _) | .phi ty _ => ty


/-- Materialized signless attributes also agree at width one, where the printed
unsigned value differs from the signed normalization used by source Equiv. -/
theorem integerAttr_normalize (w : Nat) (n : Int) :
    IntegerAttr.ofInt (BitVec.ofInt w n).toInt (.signless w) = IntegerAttr.ofInt n (.signless w) := by
  simp only [IntegerAttr.ofInt, IntegerAttr.normalizeValue]
  split <;> simp only [IntegerType.signless, BitVec.ofInt_toInt]

end Veir.LLVMSource
