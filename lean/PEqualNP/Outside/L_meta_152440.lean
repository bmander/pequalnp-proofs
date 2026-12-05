import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152440

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152440

open PEqualNP.Outside.L_meta_152440

theorem PEqualNP.Outside.L_meta_152440 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925739440394325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
