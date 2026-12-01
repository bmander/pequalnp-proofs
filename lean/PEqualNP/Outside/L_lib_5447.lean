import PEqualNP.Defs

set_option maxRecDepth 16000 in
theorem PEqualNP.Outside.L_lib_5447 :
  let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((87169528 : Nat) + (2745732050 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  refine ⟨({
    ![1, 0, 2, 0, 1, 0],
    ![2, 0, 1, 0, 2, 0],
    ![0, 2, 0, 1, 1, 0],
    ![1, 0, 0, 2, 0, 1],
    ![0, 2, 1, 0, 0, 2],
    ![1, 1, 2, 0, 1, 1],
    ![1, 1, 0, 2, 0, 0],
    ![0, 0, 2, 1, 0, 0],
    ![2, 1, 1, 0, 0, 2],
    ![2, 0, 0, 1, 2, 1],
    ![1, 1, 2, 1, 0, 1],
    ![1, 2, 1, 2, 1, 1]
    } : Finset (Fin 6 → Fin 3)), ?_, ?_⟩
  · decide +kernel
  · decide +kernel
