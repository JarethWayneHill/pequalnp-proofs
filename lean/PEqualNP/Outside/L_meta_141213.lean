import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [8]⟩
  ], 9⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_141213

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141213 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844643973660723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141213.witness, PEqualNP.Outside.L_meta_141213.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
