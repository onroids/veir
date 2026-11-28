import Veir.Parser.LLVM.RoundTrip

/-!
Public LLVM fragment importer and printer.

`parseAndLower_correct` relates text parsing and name resolution to the independent
source-domain and graph interpretation. `reverseModule_represents` proves the
decoder recovers equivalent source. `parseAndLower_printLLVM_round_trip` composes
these results for `PrintableModule`, preserving the rooted graph up to isomorphism.

See `LLVM/README.md` for the supported fragment and the proof boundaries. The
implementation is split into source validation, pure expansion, a generic graph
builder, and readback; migration proofs live outside the maintained library.
-/
