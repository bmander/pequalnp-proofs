import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33629_aux.Circ

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def nonlinear (g : Gate) : Bool :=
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))

private def depths (width : ℕ) (C : Circuit) : List ℕ :=
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> revert h <;> decide

private theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

private theorem zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

private theorem b2z_decide_eq_one (t : ZMod 2) : b2z (decide (t = 1)) = t := by
  revert t
  decide

private theorem gate_eval_one_affine (op : GateOp) :
    ∃ c0 c1 : ZMod 2, ∀ x : Bool, b2z (op.eval [x]) = c0 + c1 * b2z x := by
  refine ⟨b2z (op.eval [false]), b2z (op.eval [true]) + b2z (op.eval [false]), fun x => ?_⟩
  cases x
  · simp [b2z]
  · simp only [b2z, ↓reduceIte, mul_one]
    generalize op.eval [false] = a
    generalize op.eval [true] = b
    cases a <;> cases b <;> decide

private theorem gate_eval_two_poly (op : GateOp) :
    ∃ c0 c1 c2 : ZMod 2, ∀ x y : Bool,
      b2z (op.eval [x, y]) = c0 + c1 * b2z x + c2 * b2z y +
        b2z (xor (xor (op.eval [false, false]) (op.eval [false, true]))
                 (xor (op.eval [true, false]) (op.eval [true, true]))) * (b2z x * b2z y) := by
  refine ⟨b2z (op.eval [false, false]),
    b2z (op.eval [true, false]) + b2z (op.eval [false, false]),
    b2z (op.eval [false, true]) + b2z (op.eval [false, false]), fun x y => ?_⟩
  cases x <;> cases y <;>
  · generalize op.eval [false, false] = a
    generalize op.eval [false, true] = b
    generalize op.eval [true, false] = c
    generalize op.eval [true, true] = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem foldr_max_le_iff (l : List ℕ) (k : ℕ) :
    l.foldr max 0 ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private theorem mem_le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr max 0 :=
  (foldr_max_le_iff l (l.foldr max 0)).1 (le_refl _) a ha

private def runFold {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun l g => l ++ [step l g]) init

private theorem runFold_length {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) :
    (runFold step init gs).length = init.length + gs.length := by
  unfold runFold
  induction gs generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private theorem runFold_append {α : Type} (step : List α → Gate → α) (init : List α)
    (gs1 gs2 : List Gate) :
    runFold step init (gs1 ++ gs2) = runFold step (runFold step init gs1) gs2 := by
  unfold runFold
  exact List.foldl_append

private theorem getD_append_left {α : Type} (l1 l2 : List α) (i : ℕ) (d0 : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d0 = l1.getD i d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_of_ge {α : Type} (l : List α) (i : ℕ) (d0 : α) (hi : l.length ≤ i) :
    l.getD i d0 = d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem runFold_getD_prefix {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (w : ℕ) (d0 : α) (hw : w < init.length) :
    (runFold step init gs).getD w d0 = init.getD w d0 := by
  unfold runFold
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hw' : w < (init ++ [step init g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih (init ++ [step init g]) hw', getD_append_left _ _ _ _ hw]

private theorem runFold_getD_gate {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (idx : ℕ) (hidx : idx < gs.length) (d0 : α) :
    (runFold step init gs).getD (init.length + idx) d0 =
      step (runFold step init (gs.take idx)) (gs[idx]) := by
  have hsplit : gs = gs.take idx ++ [gs[idx]] ++ gs.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx gs]
    rw [List.append_assoc, List.singleton_append]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hidx)).symm
  conv_lhs => rw [hsplit]
  rw [runFold_append, runFold_append]
  have hlen_take : (runFold step init (gs.take idx)).length = init.length + idx := by
    rw [runFold_length, List.length_take, min_eq_left (le_of_lt hidx)]
  have hlen1 : init.length + idx < (runFold step (runFold step init (gs.take idx)) [gs[idx]]).length := by
    rw [runFold_length, hlen_take, List.length_singleton]; omega
  rw [runFold_getD_prefix step _ (gs.drop (idx + 1)) (init.length + idx) d0 hlen1]
  unfold runFold
  simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  have heq : init.length + idx = (gs.take idx |>.foldl (fun l g => l ++ [step l g]) init).length :=
    hlen_take.symm
  rw [List.getElem?_append_right (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq)]
  rfl

private theorem wires_eq_runFold (C : Circuit) (x : List Bool) :
    C.wires x = runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) x C.gates :=
  rfl

private theorem depths_eq_runFold (width : ℕ) (C : Circuit) :
    depths width C = runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate width 0) C.gates :=
  rfl

private theorem oneEach_length {n m : ℕ} (a : Fin n) (b : Fin m) :
    (oneEach a b).length = n + m := by
  simp [oneEach]

private theorem oneEach_getD_left {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ) (hw : w < n) :
    (oneEach a b).getD w false = decide ((⟨w, hw⟩ : Fin n) = a) := by
  unfold oneEach
  rw [getD_append_left _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem oneEach_getD_right {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ)
    (hlo : n ≤ w) (hhi : w < n + m) :
    (oneEach a b).getD w false = decide ((⟨w - n, by omega⟩ : Fin m) = b) := by
  unfold oneEach
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hlo])]
  simp only [List.length_ofFn]
  have hlt : w - n < m := by omega
  simp [hlt]

private theorem gateAt_eq_getElem (C : Circuit) (idx : ℕ) (hidx : idx < C.gates.length) :
    gateAt C idx = C.gates[idx] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hidx]

private theorem wires_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (a : Fin n) (b : Fin m) (idx : ℕ) (hidx : idx < C.gates.length) :
    (C.wires (oneEach a b)).getD (n + m + idx) false =
      C.gates[idx].op.eval (C.gates[idx].inputs.map fun i => (C.wires (oneEach a b)).getD i false) := by
  rw [wires_eq_runFold]
  have hlen : (oneEach a b).length = n + m := oneEach_length a b
  have h1 := runFold_getD_gate (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    (oneEach a b) C.gates idx hidx false
  rw [hlen] at h1
  rw [h1]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i false hlt2).symm

private theorem depths_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (idx : ℕ) (hidx : idx < C.gates.length) :
    (depths (n + m) C).getD (n + m + idx) 0 =
      (C.gates[idx].inputs.map fun i => (depths (n + m) C).getD i 0).foldr max 0 +
        (nonlinear C.gates[idx]).toNat := by
  rw [depths_eq_runFold]
  have hlen : (List.replicate (n + m) 0).length = n + m := List.length_replicate
  have h1 := runFold_getD_gate (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
    (List.replicate (n + m) 0) C.gates idx hidx 0
  rw [hlen] at h1
  rw [h1]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i 0 hlt2).symm

private theorem depths_getD_input (width : ℕ) (C : Circuit) (w : ℕ) (hw : w < width) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, runFold_getD_prefix _ _ _ w 0 (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem depths_getD_oob (width : ℕ) (C : Circuit) (w : ℕ) (hw : width + C.gates.length ≤ w) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, getD_of_ge _ w 0]
  rw [runFold_length, List.length_replicate]
  exact hw

private theorem matrix_rank_zero {n m : ℕ} :
    (0 : Matrix (Fin n) (Fin m) (ZMod 2)).rank = 0 := by
  simp [Matrix.rank]

private theorem matrix_rank_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega

private theorem matrix_rank_sum_le {ι : Type} [DecidableEq ι] {n m : ℕ}
    (S : Finset ι) (f : ι → Matrix (Fin n) (Fin m) (ZMod 2)) :
    (∑ i ∈ S, f i).rank ≤ ∑ i ∈ S, (f i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)

private theorem matrix_rank_decomp {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    ∃ (a : Fin B.rank → Fin n → ZMod 2) (b : Fin B.rank → Fin m → ZMod 2),
      B = ∑ k : Fin B.rank, Matrix.vecMulVec (a k) (b k) := by
  let bas := Module.finBasis (ZMod 2) (LinearMap.range B.mulVecLin)
  let a : Fin B.rank → Fin n → ZMod 2 := fun k => (bas k).1
  let b : Fin B.rank → Fin m → ZMod 2 := fun k j =>
    bas.repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  refine ⟨a, b, ?_⟩
  ext i j
  have hcol : B.mulVecLin (Pi.single j 1) = ∑ k : Fin B.rank, (b k j) • (a k) := by
    have h1 := bas.sum_repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  have hi := congrFun hcol i
  have hlhs : B.mulVecLin (Pi.single j 1) i = B i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hi
  rw [hi, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

private def anchor {n m : ℕ} (u : Fin n) (v : Fin m)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun a b => M a b + M a v + M u b + M u v

private theorem anchor_zero {n m : ℕ} (u : Fin n) (v : Fin m) :
    anchor u v (0 : Matrix (Fin n) (Fin m) (ZMod 2)) = 0 := by
  ext a b; simp [anchor]

private theorem anchor_add {n m : ℕ} (u : Fin n) (v : Fin m)
    (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (A + B) = anchor u v A + anchor u v B := by
  ext a b; simp only [anchor, Matrix.add_apply]; ring

private theorem anchor_smul {n m : ℕ} (u : Fin n) (v : Fin m) (c : ZMod 2)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (c • A) = c • anchor u v A := by
  ext a b; simp only [anchor, Matrix.smul_apply, smul_eq_mul]; ring

private def IsSep {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Prop :=
  ∃ (α : Fin n → ZMod 2) (β : Fin m → ZMod 2), ∀ a b, M a b = α a + β b

private theorem anchor_of_isSep {n m : ℕ} (u : Fin n) (v : Fin m)
    {M : Matrix (Fin n) (Fin m) (ZMod 2)} (hM : IsSep M) :
    anchor u v M = 0 := by
  obtain ⟨α, β, h⟩ := hM
  ext a b
  simp only [anchor, h, Matrix.zero_apply]
  calc α a + β b + (α a + β v) + (α u + β b) + (α u + β v)
      = (α a + α a) + (α u + α u) + (β b + β b) + (β v + β v) := by ring
    _ = 0 := by simp [zmod2_add_self]

private theorem isSep_const {n m : ℕ} (c : ZMod 2) :
    IsSep (Matrix.of (fun (_ : Fin n) (_ : Fin m) => c)) :=
  ⟨fun _ => c, fun _ => 0, fun _ _ => by simp⟩

private theorem isSep_add {n m : ℕ} {A B : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) (hB : IsSep B) : IsSep (A + B) := by
  obtain ⟨α1, β1, h1⟩ := hA
  obtain ⟨α2, β2, h2⟩ := hB
  refine ⟨fun a => α1 a + α2 a, fun b => β1 b + β2 b, fun a b => ?_⟩
  simp only [Matrix.add_apply, h1, h2]
  ring

private theorem isSep_smul {n m : ℕ} (c : ZMod 2) {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) : IsSep (c • A) := by
  obtain ⟨α, β, h⟩ := hA
  refine ⟨fun a => c * α a, fun b => c * β b, fun a b => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, h]
  ring

private theorem anchor_vecMulVec_rank_le_one {n m : ℕ} (u : Fin n) (v : Fin m)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    (anchor u v (Matrix.vecMulVec α β)).rank ≤ 1 := by
  have heq : anchor u v (Matrix.vecMulVec α β) =
      Matrix.vecMulVec (fun a => α a + α u) (fun b => β b + β v) := by
    ext a b
    simp only [anchor, Matrix.vecMulVec_apply]
    ring
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private theorem countP_eq_card_filter {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = ((Finset.univ : Finset (Fin l.length)).filter (fun idx => p l[idx.val] = true)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
    have hs : ∑ idx : Fin (xs.length + 1), (if p (x :: xs)[idx.val] = true then 1 else 0) =
        (if p x = true then 1 else 0) + ∑ idx : Fin xs.length, (if p xs[idx.val] = true then 1 else 0) :=
      Fin.sum_univ_succ (fun idx : Fin (xs.length + 1) => if p (x :: xs)[idx.val] = true then 1 else 0)
    change (∑ idx : Fin xs.length, if p xs[idx.val] = true then 1 else 0) +
        (if p x = true then 1 else 0) =
      ∑ idx : Fin (xs.length + 1), if p (x :: xs)[idx.val] = true then 1 else 0
    rw [hs, Nat.add_comm]

private theorem forward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (C : Circuit) (tap : Fin q → ℕ)
    (hRB : ReadsBack (n + m) C)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hcnt : C.gates.countP nonlinear ≤ t)
    (htap : ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩) :
    let F := ZMod 2
    let Mask := Fin q → F
    let Mat := Matrix (Fin n) (Fin m) F
    let entry := fun j a b => if G j a b then (1 : F) else 0
    let anchored : Fin q → Mat := fun j a b =>
      entry j a b + entry j a v + entry j u b + entry j u v
    ∃ blocks : Mask → Mat,
      (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
      (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro F Mask Mat entry anchored
  let N := C.gates.length
  let val : ℕ → Mat := fun w a b => b2z ((C.wires (oneEach a b)).getD w false)
  let dep : ℕ → ℕ := fun w => (depths (n + m) C).getD w 0
  have hval_in_left : ∀ w < n, IsSep (val w) := by
    intro w hw
    refine ⟨fun a => b2z (decide ((⟨w, hw⟩ : Fin n) = a)), fun _ => 0, fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_left a b w hw, add_zero]
  have hval_in_right : ∀ w, n ≤ w → w < n + m → IsSep (val w) := by
    intro w hlo hhi
    refine ⟨fun _ => 0, fun b => b2z (decide ((⟨w - n, by omega⟩ : Fin m) = b)), fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_right a b w hlo hhi, zero_add]
  have hval_oob : ∀ w, n + m + N ≤ w → val w = 0 := by
    intro w hw
    ext a b
    simp only [val, wires_eq_runFold]
    rw [getD_of_ge _ w false (by rw [runFold_length, oneEach_length]; exact hw)]
    rfl
  have hdep0_sep : ∀ w : ℕ, dep w = 0 → IsSep (val w) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdep0
      by_cases hlt1 : w < n
      · exact hval_in_left w hlt1
      · by_cases hlt2 : w < n + m
        · exact hval_in_right w (by omega) hlt2
        · by_cases hlt3 : w < n + m + N
          · let idx := w - (n + m)
            have hidx : idx < C.gates.length := by omega
            have hw_eq : w = n + m + idx := by omega
            set g := C.gates[idx]
            have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
              rw [hw_eq]
              exact depths_getD_gate C hRB idx hidx
            rw [hdep0] at hdep_g
            have hnl0 : (nonlinear g).toNat = 0 := by omega
            have hnl_false : nonlinear g = false := by
              cases h : nonlinear g
              · rfl
              · simp [h] at hnl0
            have hmax0 : (g.inputs.map dep).foldr max 0 = 0 := by omega
            have hin_dep0 : ∀ i ∈ g.inputs, dep i = 0 := by
              intro i hi
              have hle : dep i ≤ 0 := by
                rw [← hmax0]
                exact mem_le_foldr_max (List.mem_map_of_mem hi)
              exact Nat.eq_zero_of_le_zero hle
            have hin_lt : ∀ i ∈ g.inputs, i < w := by
              intro i hi
              have hrb := hRB idx hidx i
              rw [gateAt_eq_getElem C idx hidx] at hrb
              have := hrb hi
              omega
            have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem hidx)
            have hval_g : ∀ a b, val w a b =
                b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
              intro a b
              simp only [val]
              rw [hw_eq, wires_getD_gate C hRB a b idx hidx]
            rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
            · refine ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => ?_⟩
              rw [hval_g a b, hlist]; simp
            · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
                ext a b
                rw [hval_g a b, hlist]
                exact haff ((C.wires (oneEach a b)).getD i1 false)
              rw [hcomb]
              exact isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)
            · have hrest : rest = [] := by
                rw [hlist] at hglen
                cases rest with
                | nil => rfl
                | cons _ _ => simp at hglen
              subst hrest
              obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
              have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
                unfold nonlinear at hnl_false
                rw [hlist] at hnl_false
                simpa using hnl_false
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hi2_sep : IsSep (val i2) :=
                ih i2 (hin_lt i2 (by simp [hlist])) (hin_dep0 i2 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
                ext a b
                rw [hval_g a b, hlist]
                have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                  ((C.wires (oneEach a b)).getD i2 false)
                rw [hxor_false] at hp
                simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
                exact hp
              rw [hcomb]
              exact isSep_add (isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)) (isSep_smul c2 hi2_sep)
          · rw [hval_oob w (by omega)]
            exact isSep_const 0
  let NL1 : Finset (Fin N) :=
    Finset.univ.filter (fun idx => nonlinear C.gates[idx.val] = true ∧ dep (n + m + idx.val) = 1)
  have hNL1_le : NL1.card ≤ t := by
    have hsub : NL1 ⊆ Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true) := by
      intro idx hidx
      simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx.1
    calc NL1.card
        ≤ (Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true)).card :=
          Finset.card_le_card hsub
      _ = C.gates.countP nonlinear := (countP_eq_card_filter nonlinear C.gates).symm
      _ ≤ t := hcnt
  let Mgate : Fin N → Mat := fun idx => anchor u v (val (n + m + idx.val))
  have hMgate_rank : ∀ idx ∈ NL1, (Mgate idx).rank ≤ 2 := by
    intro idx hidx
    simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    obtain ⟨hnl, hdep1⟩ := hidx
    set g := C.gates[idx.val]
    have hlen2 : g.inputs.length = 2 := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.1
    have hxor_true : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = true := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.2
    rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, _ | ⟨_, _⟩⟩⟩
    · simp [hlist] at hlen2
    · simp [hlist] at hlen2
    · have hdep_g : dep (n + m + idx.val) = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat :=
        depths_getD_gate C hRB idx.val idx.isLt
      rw [hdep1, hnl, hlist] at hdep_g
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_true] at hdep_g
      have hdi1 : dep i1 = 0 := by omega
      have hdi2 : dep i2 = 0 := by omega
      obtain ⟨α1, β1, h1⟩ := hdep0_sep i1 hdi1
      obtain ⟨α2, β2, h2⟩ := hdep0_sep i2 hdi2
      obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
      have hdecomp : Mgate idx =
          anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1) := by
        have hsep_part : IsSep (Matrix.of fun (a : Fin n) (b : Fin m) =>
            c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          refine ⟨fun a => c0 + c1 * α1 a + c2 * α2 a + α1 a * α2 a,
            fun b => c1 * β1 b + c2 * β2 b + β1 b * β2 b, fun a b => ?_⟩
          simp only [Matrix.of_apply]
          ring
        have hval_eq : val (n + m + idx.val) =
            (Matrix.vecMulVec α1 β2 + Matrix.vecMulVec α2 β1) +
            (Matrix.of fun (a : Fin n) (b : Fin m) =>
              c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          ext a b
          have hw := wires_getD_gate C hRB a b idx.val idx.isLt
          have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
            ((C.wires (oneEach a b)).getD i2 false)
          rw [hxor_true] at hp
          have hv1 : b2z ((C.wires (oneEach a b)).getD i1 false) = α1 a + β1 b := h1 a b
          have hv2 : b2z ((C.wires (oneEach a b)).getD i2 false) = α2 a + β2 b := h2 a b
          change b2z ((C.wires (oneEach a b)).getD (n + m + idx.val) false) = _
          rw [hw, show C.gates[idx.val] = g from rfl, hlist]
          simp only [List.map_cons, List.map_nil]
          rw [hp, hv1, hv2]
          simp only [b2z, ↓reduceIte, one_mul, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
          ring
        change anchor u v (val (n + m + idx.val)) = _
        rw [hval_eq, anchor_add, anchor_add, anchor_of_isSep u v hsep_part, add_zero]
      rw [hdecomp]
      calc (anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1)).rank
          ≤ (anchor u v (Matrix.vecMulVec α1 β2)).rank + (anchor u v (Matrix.vecMulVec α2 β1)).rank :=
            matrix_rank_add_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (anchor_vecMulVec_rank_le_one u v α1 β2)
            (anchor_vecMulVec_rank_le_one u v α2 β1)
        _ = 2 := rfl
    · simp [hlist] at hlen2
  have hdep1_span : ∀ w : ℕ, dep w ≤ 1 →
      ∃ coeff : Fin N → F, anchor u v (val w) = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdw
      by_cases h0 : dep w = 0
      · refine ⟨0, ?_⟩
        rw [anchor_of_isSep u v (hdep0_sep w h0)]
        simp
      · have hdw1 : dep w = 1 := by omega
        have hge : n + m ≤ w := by
          by_contra hlt
          have := depths_getD_input (n + m) C w (by omega)
          exact h0 this
        have hlt : w < n + m + N := by
          by_contra hge2
          have := depths_getD_oob (n + m) C w (by omega)
          exact h0 this
        let idx : Fin N := ⟨w - (n + m), by omega⟩
        have hw_eq : w = n + m + idx.val := by simp [idx]; omega
        set g := C.gates[idx.val]
        by_cases hnl : nonlinear g = true
        · have hmem : idx ∈ NL1 := by
            simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hnl, by rw [← hw_eq]; exact hdw1⟩
          refine ⟨fun k => if k = idx then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single idx]
          · simp [Mgate, hw_eq]
          · intro k _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · have hnl_false : nonlinear g = false := Bool.eq_false_iff.2 hnl
          have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
            rw [hw_eq]; exact depths_getD_gate C hRB idx.val idx.isLt
          have hin_le1 : ∀ i ∈ g.inputs, dep i ≤ 1 := by
            intro i hi
            have hle := mem_le_foldr_max (List.mem_map_of_mem (f := dep) hi)
            omega
          have hin_lt : ∀ i ∈ g.inputs, i < w := by
            intro i hi
            have hrb := hRB idx.val idx.isLt i
            rw [gateAt_eq_getElem C idx.val idx.isLt] at hrb
            have := hrb hi
            omega
          have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem idx.isLt)
          have hval_g : ∀ a b, val w a b =
              b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
            intro a b
            simp only [val]
            rw [hw_eq, wires_getD_gate C hRB a b idx.val idx.isLt]
          rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
          · refine ⟨0, ?_⟩
            have hsep : IsSep (val w) := ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => by
              rw [hval_g a b, hlist]; simp⟩
            rw [anchor_of_isSep u v hsep]; simp
          · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
              ext a b; rw [hval_g a b, hlist]
              exact haff ((C.wires (oneEach a b)).getD i1 false)
            rw [hcomb, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, hcf1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
          · have hrest : rest = [] := by
              rw [hlist] at hglen
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hglen
            subst hrest
            obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
            have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
              unfold nonlinear at hnl_false
              rw [hlist] at hnl_false
              simpa using hnl_false
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            obtain ⟨cf2, hcf2⟩ := ih i2 (hin_lt i2 (by simp [hlist])) (hin_le1 i2 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k + c2 * cf2 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
              ext a b; rw [hval_g a b, hlist]
              have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                ((C.wires (oneEach a b)).getD i2 false)
              rw [hxor_false] at hp
              simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
              exact hp
            rw [hcomb, anchor_add, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, anchor_smul, hcf1, hcf2, Finset.smul_sum, Finset.smul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [add_smul, smul_smul, smul_smul]
  have hrep_j : ∀ j : Fin q, ∃ coeff : Fin N → F,
      anchored j = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro j
    obtain ⟨hdep_j, hrepr_j⟩ := htap j
    obtain ⟨coeff, hcoeff⟩ := hdep1_span (tap j) hdep_j
    refine ⟨coeff, ?_⟩
    have hval_j : val (tap j) = entry j := by
      ext a b
      have hr := hrepr_j a b
      change (C.wires (oneEach a b)).getD (tap j) false = G j a b at hr
      simp only [val, entry, b2z, hr]
    change anchor u v (entry j) = _
    rw [← hval_j]
    exact hcoeff
  choose coeff hcoeff using hrep_j
  let maskOf : Fin N → Mask := fun idx j => coeff j idx
  let blocks : Mask → Mat := fun h => ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), Mgate idx
  refine ⟨blocks, ?_, ?_⟩
  · intro j
    rw [hcoeff j]
    have hpart : ∀ idx ∈ NL1, coeff j idx • Mgate idx = (maskOf idx j) • Mgate idx := fun _ _ => rfl
    calc ∑ idx ∈ NL1, coeff j idx • Mgate idx
        = ∑ h : Mask, ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), coeff j idx • Mgate idx := by
          rw [Finset.sum_fiberwise_of_maps_to (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ = ∑ h : Mask, (h j) • blocks h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hm : maskOf idx = h := (Finset.mem_filter.1 hidx).2
          rw [← hm]
  · have hstep : ∀ h : Mask, ((blocks h).rank + 1) / 2 ≤
        (NL1.filter (fun idx => maskOf idx = h)).card := by
      intro h
      let Sh := NL1.filter (fun idx => maskOf idx = h)
      have hrank_le : (blocks h).rank ≤ 2 * Sh.card := by
        calc (blocks h).rank
            ≤ ∑ idx ∈ Sh, (Mgate idx).rank := matrix_rank_sum_le Sh Mgate
          _ ≤ ∑ _idx ∈ Sh, 2 := Finset.sum_le_sum fun idx hidx =>
              hMgate_rank idx (Finset.mem_filter.1 hidx).1
          _ = 2 * Sh.card := by simp [Nat.mul_comm]
      change ((blocks h).rank + 1) / 2 ≤ Sh.card
      omega
    calc ∑ h : Mask, ((blocks h).rank + 1) / 2
        ≤ ∑ h : Mask, (NL1.filter (fun idx => maskOf idx = h)).card :=
          Finset.sum_le_sum fun h _ => hstep h
      _ = NL1.card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := maskOf) (t := Finset.univ)
            (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ ≤ t := hNL1_le

private def GoodCirc (n m : ℕ) (gs : List Gate) : Prop :=
  ReadsBack (n + m) ⟨gs, 0⟩ ∧ ∀ g ∈ gs, g.inputs.length ≤ 2

private def valOf {n m : ℕ} (gs : List Gate) (w : ℕ) (a : Fin n) (b : Fin m) : ZMod 2 :=
  b2z (((Circuit.mk gs 0).wires (oneEach a b)).getD w false)

private def depOf (n m : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  (depths (n + m) ⟨gs, 0⟩).getD w 0

private theorem valOf_append_prefix {n m : ℕ} (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) (a : Fin n) (b : Fin m) :
    valOf (gs1 ++ gs2) w a b = valOf gs1 w a b := by
  simp only [valOf, wires_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) gs1).length := by
    rw [runFold_length, oneEach_length]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w false hlen]

private theorem depOf_append_prefix (n m : ℕ) (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) :
    depOf n m (gs1 ++ gs2) w = depOf n m gs1 w := by
  simp only [depOf, depths_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) gs1).length := by
    rw [runFold_length, List.length_replicate]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w 0 hlen]

private theorem goodCirc_append_gate {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    GoodCirc n m (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro j hj i hi
    rw [gateAt_eq_getElem ⟨gs ++ [g], 0⟩ j hj] at hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt] at hi
      have hrb := hgs.1 j hlt i
      rw [gateAt_eq_getElem ⟨gs, 0⟩ j hlt] at hrb
      exact hrb hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi
      exact hin i hi
  · intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h2
    · exact hgs.2 g' h1
    · simp only [List.mem_singleton] at h2
      rw [h2]; exact hlen

private theorem append_gate_eval {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    let gs' := gs ++ [g]
    let w := n + m + gs.length
    GoodCirc n m gs' ∧
    w < n + m + gs'.length ∧
    gs'.countP nonlinear = gs.countP nonlinear + (nonlinear g).toNat ∧
    depOf n m gs' w = (g.inputs.map (depOf n m gs)).foldr max 0 + (nonlinear g).toNat ∧
    ∀ (a : Fin n) (b : Fin m),
      valOf gs' w a b = b2z (g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires (oneEach a b)).getD i false)) := by
  intro gs' w
  have hgood' : GoodCirc n m gs' := goodCirc_append_gate gs hgs g hlen hin
  have hidx : gs.length < gs'.length := by simp [gs']
  have hget : gs'[gs.length] = g := by simp [gs']
  refine ⟨hgood', by simp [w, gs'], ?_, ?_, ?_⟩
  · simp only [gs', List.countP_append, List.countP_cons, List.countP_nil]
    cases nonlinear g <;> simp
  · have hd := depths_getD_gate ⟨gs', 0⟩ hgood'.1 gs.length hidx
    change (depths (n + m) ⟨gs', 0⟩).getD (n + m + gs.length) 0 = _
    rw [hd, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    exact depOf_append_prefix n m gs [g] i (hin i hi)
  · intro a b
    have hw := wires_getD_gate ⟨gs', 0⟩ hgood'.1 a b gs.length hidx
    change b2z (((Circuit.mk gs' 0).wires (oneEach a b)).getD w false) = _
    rw [hw, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    have hpre := valOf_append_prefix gs [g] i (hin i hi) a b
    exact b2z_inj hpre

private theorem buildConst0 {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = 0 := by
  let g : Gate := ⟨GateOp.or, []⟩
  have hnl : nonlinear g = false := by decide
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by decide) (by simp [g])
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b; rw [hval a b]; rfl

private theorem buildXor {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b + valOf gs y a b := by
  let g1 : Gate := ⟨GateOp.mod 2, [x, y]⟩
  have hnl1 : nonlinear g1 = false := rfl
  obtain ⟨hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := append_gate_eval gs hgs g1 (by simp [g1]) (by
    intro i hi; simp only [g1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  set gs1 := gs ++ [g1]
  set w1 := n + m + gs.length
  let g2 : Gate := ⟨GateOp.not, [w1]⟩
  have hnl2 : nonlinear g2 = false := rfl
  obtain ⟨hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := append_gate_eval gs1 hgood1 g2 (by simp [g2]) (by
    intro i hi; simp only [g2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi]; exact hw1lt)
  refine ⟨[g1, g2], n + m + gs1.length, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gs1, List.append_assoc] using hgood2
  · simp [gs1]
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hcnt2, hcnt1, hnl1, hnl2]; simp
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hdep2, hnl2]
    simp only [g2, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_false,
      Nat.max_zero, add_zero]
    rw [hdep1, hnl1]
    simp [g1]
  · intro a b
    have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hval2 a b]
    have hv1 := hval1 a b
    have hbit1 : ((Circuit.mk gs1 0).wires (oneEach a b)).getD w1 false =
        g1.op.eval [((Circuit.mk gs 0).wires (oneEach a b)).getD x false,
                    ((Circuit.mk gs 0).wires (oneEach a b)).getD y false] :=
      b2z_inj hv1
    simp only [g1, g2, List.map_cons, List.map_nil, hbit1, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildAnd {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear + 1 ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) + 1 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b * valOf gs y a b := by
  let g : Gate := ⟨GateOp.and, [x, y]⟩
  have hnl : nonlinear g = true := rfl
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by simp [g]) (by
    intro i hi; simp only [g, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b
    rw [hval a b]
    simp only [g, List.map_cons, List.map_nil, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildXorList {n m : ℕ} (ws : List ℕ) (dmax : ℕ) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ dmax) →
      ∃ (extra : List Gate) (w : ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        depOf n m gs' w ≤ dmax ∧
        ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = (ws.map (fun i => valOf gs i a b)).sum := by
  induction ws with
  | nil =>
    intro gs hgs _
    obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildConst0 gs hgs
    exact ⟨extra, w, hgood', hwlt, hcnt, by omega, fun a b => by simpa using hval a b⟩
  | cons x rest ih =>
    intro gs hgs hws
    obtain ⟨hx_lt, hx_dep⟩ := hws x (by simp)
    obtain ⟨extra1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ :=
      ih gs hgs (fun i hi => hws i (by simp [hi]))
    set gs1 := gs ++ extra1
    have hx_lt1 : x < n + m + gs1.length := by
      simp only [gs1, List.length_append]; omega
    obtain ⟨extra2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ :=
      buildXor gs1 hgood1 x w1 hx_lt1 hw1lt
    refine ⟨extra1 ++ extra2, w2, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [gs1, List.append_assoc] using hgood2
    · simpa [gs1, List.append_assoc] using hw2lt
    · rw [← List.append_assoc, hcnt2, hcnt1]
    · rw [← List.append_assoc, hdep2, depOf_append_prefix n m gs extra1 x hx_lt]
      exact max_le hx_dep hdep1
    · intro a b
      rw [← List.append_assoc, hval2 a b, valOf_append_prefix gs extra1 x hx_lt a b, hval1 a b]
      rfl

private theorem buildSep {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = α a + β b := by
  let wsL : List ℕ := ((List.finRange n).filter (fun i => decide (α i = 1))).map Fin.val
  let wsR : List ℕ := ((List.finRange m).filter (fun j => decide (β j = 1))).map (fun j => n + j.val)
  let ws : List ℕ := wsL ++ wsR
  have hws : ∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ 0 := by
    intro i hi
    rcases List.mem_append.1 hi with hL | hR
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hL
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ k.val (by omega)]⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hR
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ (n + k.val) (by omega)]⟩
  obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildXorList ws 0 gs hgs hws
  refine ⟨extra, w, hgood', hwlt, hcnt, Nat.eq_zero_of_le_zero hdep, fun a b => ?_⟩
  rw [hval a b]
  simp only [ws, List.map_append, List.sum_append]
  have hLsum : (wsL.map (fun i => valOf gs i a b)).sum = α a := by
    have hmap : wsL.map (fun i => valOf gs i a b) =
        ((List.finRange n).filter (fun i => decide (α i = 1))).map
          (fun i => b2z (decide (i = a))) := by
      simp only [wsL, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ i.val false (by rw [oneEach_length]; omega),
        oneEach_getD_left a b i.val i.isLt]
    rw [hmap]
    have hnodup : ((List.finRange n).filter (fun i => decide (α i = 1))).Nodup :=
      (List.nodup_finRange n).filter _
    have hsum_fin : (((List.finRange n).filter (fun i => decide (α i = 1))).map
        (fun i => b2z (decide (i = a)))).sum =
        ∑ i ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset,
          b2z (decide (i = a)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases ha : α a = 1
    · have hmem : a ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_single a]
      · simp [b2z, ha]
      · intro i _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have ha0 : α a = 0 := by rcases zmod2_cases (α a) with h | h; exact h; exact False.elim (ha h)
      have hnot : a ∉ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_zero]
      · exact ha0.symm
      · intro i hi
        have hne : i ≠ a := fun heq => hnot (heq ▸ hi)
        simp [b2z, hne]
  have hRsum : (wsR.map (fun i => valOf gs i a b)).sum = β b := by
    have hmap : wsR.map (fun i => valOf gs i a b) =
        ((List.finRange m).filter (fun j => decide (β j = 1))).map
          (fun j => b2z (decide (j = b))) := by
      simp only [wsR, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ (n + j.val) false (by rw [oneEach_length]; omega),
        oneEach_getD_right a b (n + j.val) (by omega) (by omega)]
      have hfin : (⟨n + j.val - n, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left n j.val)
      rw [hfin]
    rw [hmap]
    have hnodup : ((List.finRange m).filter (fun j => decide (β j = 1))).Nodup :=
      (List.nodup_finRange m).filter _
    have hsum_fin : (((List.finRange m).filter (fun j => decide (β j = 1))).map
        (fun j => b2z (decide (j = b)))).sum =
        ∑ j ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset,
          b2z (decide (j = b)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases hb : β b = 1
    · have hmem : b ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_single b]
      · simp [b2z, hb]
      · intro j _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have hb0 : β b = 0 := by rcases zmod2_cases (β b) with h | h; exact h; exact False.elim (hb h)
      have hnot : b ∉ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_zero]
      · exact hb0.symm
      · intro j hj
        have hne : j ≠ b := fun heq => hnot (heq ▸ hj)
        simp [b2z, hne]
  rw [hLsum, hRsum]

private structure PairItem (n m q : ℕ) where
  mask : Fin q → ZMod 2
  a1 : Fin n → ZMod 2
  b1 : Fin m → ZMod 2
  a2 : Fin n → ZMod 2
  b2 : Fin m → ZMod 2

private theorem buildPairs {n m q : ℕ} (ps : List (PairItem n m q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      ∃ (extra : List Gate) (ws : List (PairItem n m q × ℕ)),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear + ps.length ∧
        ws.map Prod.fst = ps ∧
        ∀ pw ∈ ws, pw.2 < n + m + gs'.length ∧ depOf n m gs' pw.2 = 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' pw.2 a b = (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b) := by
  induction ps with
  | nil =>
    intro gs hgs
    exact ⟨[], [], by simpa using hgs, by simp, rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
    intro gs hgs
    obtain ⟨ex1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs p.a1 p.b2
    set gs1 := gs ++ ex1
    obtain ⟨ex2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := buildSep gs1 hgood1 p.a2 p.b1
    set gs2 := gs1 ++ ex2
    have hw1lt2 : w1 < n + m + gs2.length := by simp only [gs2, List.length_append]; omega
    obtain ⟨ex3, w3, hgood3, hw3lt, hcnt3, hdep3, hval3⟩ := buildAnd gs2 hgood2 w1 w2 hw1lt2 hw2lt
    set gs3 := gs2 ++ ex3
    obtain ⟨ex4, ws4, hgood4, hcnt4, hmap4, hprop4⟩ := ih gs3 hgood3
    refine ⟨ex1 ++ ex2 ++ ex3 ++ ex4, (p, w3) :: ws4, ?_, ?_, ?_, ?_⟩
    · simpa [gs3, gs2, gs1, List.append_assoc] using hgood4
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq, hcnt4, hcnt3, hcnt2, hcnt1]
      simp only [List.length_cons]
      omega
    · simp [hmap4]
    · intro pw hpw
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq]
      rcases List.mem_cons.1 hpw with rfl | hrest
      · refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [depOf_append_prefix n m gs3 ex4 w3 hw3lt, hdep3,
            depOf_append_prefix n m gs1 ex2 w1 hw1lt, hdep1, hdep2]
          rfl
        · intro a b
          rw [valOf_append_prefix gs3 ex4 w3 hw3lt a b, hval3 a b,
            valOf_append_prefix gs1 ex2 w1 hw1lt a b, hval1 a b, hval2 a b]
      · exact hprop4 pw hrest

private theorem buildOutputs {n m q : ℕ}
    (ws : List (PairItem n m q × ℕ)) (α : Fin q → Fin n → ZMod 2) (β : Fin q → Fin m → ZMod 2)
    (js : List (Fin q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ pw ∈ ws, pw.2 < n + m + gs.length ∧ depOf n m gs pw.2 ≤ 1) →
      ∃ (extra : List Gate) (taps : Fin q → ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        ∀ j ∈ js,
          taps j < n + m + gs'.length ∧ depOf n m gs' (taps j) ≤ 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' (taps j) a b = α j a + β j b +
              ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
                (fun pw => valOf gs pw.2 a b)).sum := by
  induction js with
  | nil =>
    intro gs hgs _
    exact ⟨[], fun _ => 0, by simpa using hgs, by simp, fun _ h => by simp at h⟩
  | cons j0 rest ih =>
    intro gs hgs hws
    obtain ⟨ex1, wsep, hgood1, hwseplt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs (α j0) (β j0)
    set gs1 := gs ++ ex1
    let sel := (ws.filter (fun pw => decide (pw.1.mask j0 = 1))).map Prod.snd
    have hlist : ∀ i ∈ wsep :: sel, i < n + m + gs1.length ∧ depOf n m gs1 i ≤ 1 := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hsel
      · exact ⟨hwseplt, by omega⟩
      · obtain ⟨pw, hpwf, rfl⟩ := List.mem_map.1 hsel
        have hpw := (List.mem_filter.1 hpwf).1
        obtain ⟨hlt, hdep⟩ := hws pw hpw
        exact ⟨by simp only [gs1, List.length_append]; omega,
          by rw [depOf_append_prefix n m gs ex1 pw.2 hlt]; exact hdep⟩
    obtain ⟨ex2, wout, hgood2, hwoutlt, hcnt2, hdep2, hval2⟩ :=
      buildXorList (wsep :: sel) 1 gs1 hgood1 hlist
    set gs2 := gs1 ++ ex2
    have hws2 : ∀ pw ∈ ws, pw.2 < n + m + gs2.length ∧ depOf n m gs2 pw.2 ≤ 1 := by
      intro pw hpw
      obtain ⟨hlt, hdep⟩ := hws pw hpw
      have hEq : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
      exact ⟨by rw [hEq, List.length_append]; omega,
        by rw [hEq, depOf_append_prefix n m gs (ex1 ++ ex2) pw.2 hlt]; exact hdep⟩
    obtain ⟨ex3, taps3, hgood3, hcnt3, htaps3⟩ := ih gs2 hgood2 hws2
    let taps : Fin q → ℕ := fun j => if j = j0 then wout else taps3 j
    refine ⟨ex1 ++ ex2 ++ ex3, taps, ?_, ?_, ?_⟩
    · simpa [gs2, gs1, List.append_assoc] using hgood3
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq, hcnt3, hcnt2, hcnt1]
    · intro j hj
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq]
      by_cases hjj0 : j = j0
      · subst hjj0
        simp only [taps, ↓reduceIte]
        refine ⟨by simp only [List.length_append]; omega,
          by rw [depOf_append_prefix n m gs2 ex3 wout hwoutlt]; exact hdep2, fun a b => ?_⟩
        rw [valOf_append_prefix gs2 ex3 wout hwoutlt a b, hval2 a b]
        simp only [List.map_cons, List.sum_cons, sel, List.map_map]
        have h1 : valOf gs1 wsep a b = α j a + β j b := hval1 a b
        have hmap_eq : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            ((fun i => valOf gs1 i a b) ∘ Prod.snd)) =
            ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
              (fun pw => valOf gs pw.2 a b)) := by
          refine List.map_congr_left fun pw hpw => ?_
          have hpw_mem := (List.mem_filter.1 hpw).1
          exact valOf_append_prefix gs ex1 pw.2 (hws pw hpw_mem).1 a b
        rw [h1, hmap_eq]
      · have hjrest : j ∈ rest := by
          rcases List.mem_cons.1 hj with rfl | hr
          · exact False.elim (hjj0 rfl)
          · exact hr
        simp only [taps, hjj0, ↓reduceIte]
        obtain ⟨hlt3, hdep3, hval3⟩ := htaps3 j hjrest
        refine ⟨hlt3, hdep3, fun a b => ?_⟩
        rw [hval3 a b]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun pw hpw => ?_)
        have hpw_mem := (List.mem_filter.1 hpw).1
        have hEq2 : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
        rw [hEq2]
        exact valOf_append_prefix gs (ex1 ++ ex2) pw.2 (hws pw hpw_mem).1 a b

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (f : α → List β) (L : List α) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem backward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (blocks : (Fin q → ZMod 2) → Matrix (Fin n) (Fin m) (ZMod 2))
    (hsum : ∀ j : Fin q,
      (fun a b => (if G j a b then (1 : ZMod 2) else 0) +
        (if G j a v then (1 : ZMod 2) else 0) +
        (if G j u b then (1 : ZMod 2) else 0) +
        (if G j u v then (1 : ZMod 2) else 0)) =
      ∑ h : Fin q → ZMod 2, (h j) • blocks h)
    (hrank : (∑ h : Fin q → ZMod 2, ((blocks h).rank + 1) / 2) ≤ t) :
    ∃ (C : Circuit) (tap : Fin q → ℕ),
      ReadsBack (n + m) C ∧
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      C.gates.countP nonlinear ≤ t ∧
      ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩ := by
  let F := ZMod 2
  let Mask := Fin q → F
  let entry : Fin q → Fin n → Fin m → F := fun j a b => if G j a b then 1 else 0
  let anchored : Fin q → Matrix (Fin n) (Fin m) F := fun j a b =>
    entry j a b + entry j a v + entry j u b + entry j u v
  have hdec : ∀ h : Mask, ∃ (a : Fin (blocks h).rank → Fin n → F)
      (b : Fin (blocks h).rank → Fin m → F),
      blocks h = ∑ k : Fin (blocks h).rank, Matrix.vecMulVec (a k) (b k) :=
    fun h => matrix_rank_decomp (blocks h)
  choose ra rb hrab using hdec
  let mkPairs : Mask → List (PairItem n m q) := fun h =>
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    (List.finRange p).map fun k =>
      ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩
  have hmkPairs_len : ∀ h : Mask, (mkPairs h).length = ((blocks h).rank + 1) / 2 := by
    intro h; simp [mkPairs]
  have hmkPairs_mask : ∀ h : Mask, ∀ item ∈ mkPairs h, item.mask = h := by
    intro h item hmem
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hmem
    rfl
  have hmkPairs_sum : ∀ (h : Mask) (a : Fin n) (b : Fin m),
      ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum = blocks h a b := by
    intro h a b
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    have h1 : ((mkPairs h).map fun it => it.a1 a * it.b1 b + it.a2 a * it.b2 b).sum =
        ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) := by
      simp only [mkPairs, List.map_map]
      have hfin : ((List.finRange p).map ((fun it : PairItem n m q => it.a1 a * it.b1 b + it.a2 a * it.b2 b) ∘
          fun k => ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩)).sum =
          ∑ k : Fin p, (getA (2 * k.val) a * getB (2 * k.val) b +
            getA (2 * k.val + 1) a * getB (2 * k.val + 1) b) := by
        rw [← List.sum_toFinset _ (List.nodup_finRange p)]
        have hto : (List.finRange p).toFinset = Finset.univ := by ext x; simp
        rw [hto]
        rfl
      rw [hfin]
      exact Fin.sum_univ_eq_sum_range (fun k => getA (2 * k) a * getB (2 * k) b +
        getA (2 * k + 1) a * getB (2 * k + 1) b) p
    have h2 : ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) =
        ∑ k ∈ Finset.range (2 * p), getA k a * getB k b := by
      clear h1
      induction p with
      | zero => simp
      | succ p0 ihp =>
        rw [Finset.sum_range_succ, ihp, show 2 * (p0 + 1) = 2 * p0 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h3 : ∑ k ∈ Finset.range (2 * p), getA k a * getB k b =
        ∑ k ∈ Finset.range r, getA k a * getB k b := by
      have hle : r ≤ 2 * p := by omega
      symm
      refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => ?_
      have hge : ¬ k < r := by simp only [Finset.mem_range] at hnot; exact hnot
      simp [getA, hge]
    have h4 : ∑ k ∈ Finset.range r, getA k a * getB k b = blocks h a b := by
      rw [← Fin.sum_univ_eq_sum_range]
      rw [hrab h, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [getA, getB, k.isLt, Matrix.vecMulVec_apply]
    rw [h1, h2, h3, h4]
  let masksList : List Mask := (Finset.univ : Finset Mask).toList
  let ps : List (PairItem n m q) := masksList.flatMap mkPairs
  have hps_len : ps.length ≤ t := by
    have hlen : ps.length = ∑ h : Mask, ((blocks h).rank + 1) / 2 := by
      simp only [ps, List.length_flatMap, masksList]
      have hmap : (Finset.univ : Finset Mask).toList.map (fun h => (mkPairs h).length) =
          (Finset.univ : Finset Mask).toList.map (fun h => ((blocks h).rank + 1) / 2) :=
        List.map_congr_left fun h _ => hmkPairs_len h
      rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset Mask))]
      have hto : (Finset.univ : Finset Mask).toList.toFinset = Finset.univ := by ext h; simp
      rw [hto]
    rw [hlen]; exact hrank
  have hps_sum : ∀ (j : Fin q) (a : Fin n) (b : Fin m),
      ((ps.filter (fun p => decide (p.mask j = 1))).map
        (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum = anchored j a b := by
    intro j a b
    have hfilt : ps.filter (fun p => decide (p.mask j = 1)) =
        (masksList.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
      simp only [ps, List.filter_flatMap]
      have h1 : ∀ (L : List Mask),
          (L.flatMap (fun h => (mkPairs h).filter (fun p => decide (p.mask j = 1)))) =
          (L.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
        intro L
        induction L with
        | nil => simp
        | cons h rest ihL =>
          simp only [List.flatMap_cons, List.filter_cons]
          by_cases hhj : h j = 1
          · have hfilt_all : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = mkPairs h :=
              List.filter_eq_self.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_all, ihL]
          · have hfilt_nil : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = [] :=
              List.filter_eq_nil_iff.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_nil, ihL]
      exact h1 masksList
    rw [hfilt, List.map_flatMap, list_sum_flatMap]
    have hmap2 : ((masksList.filter (fun h => decide (h j = 1))).map
        (fun h => ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum)) =
        (masksList.filter (fun h => decide (h j = 1))).map (fun h => blocks h a b) :=
      List.map_congr_left fun h _ => hmkPairs_sum h a b
    rw [hmap2]
    have hnd : (masksList.filter (fun h => decide (h j = 1))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.sum_toFinset _ hnd]
    have hto : (masksList.filter (fun h => decide (h j = 1))).toFinset =
        (Finset.univ : Finset Mask).filter (fun h => h j = 1) := by
      ext h; simp [masksList]
    rw [hto]
    have hs := congrFun (congrFun (hsum j) a) b
    change anchored j a b = (∑ h : Mask, (h j) • blocks h) a b at hs
    rw [hs, Matrix.sum_apply]
    symm
    calc ∑ h : Mask, ((h j) • blocks h) a b
        = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), ((h j) • blocks h) a b := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot => ?_
          have hne : h j ≠ 1 := by simpa using hnot
          have h0 : h j = 0 := by rcases zmod2_cases (h j) with h0 | h1; exact h0; exact False.elim (hne h1)
          simp [h0]
      _ = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), blocks h a b := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have h1 : h j = 1 := (Finset.mem_filter.1 hh).2
          simp [h1]
  have hgood0 : GoodCirc n m [] := ⟨fun j hj => by simp at hj, fun _ h => by simp at h⟩
  obtain ⟨ex1, ws, hgood1, hcnt1, hmap1, hprop1⟩ := buildPairs ps [] hgood0
  set gs1 := [] ++ ex1
  let α : Fin q → Fin n → F := fun j a =>
    entry j a v + ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
  let β : Fin q → Fin m → F := fun j b =>
    entry j u b + entry j u v +
      ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
  have hws1 : ∀ pw ∈ ws, pw.2 < n + m + gs1.length ∧ depOf n m gs1 pw.2 ≤ 1 := by
    intro pw hpw
    obtain ⟨hlt, hdep, _⟩ := hprop1 pw hpw
    exact ⟨hlt, by omega⟩
  obtain ⟨ex2, taps, hgood2, hcnt2, htaps2⟩ := buildOutputs ws α β (List.finRange q) gs1 hgood1 hws1
  set gs2 := gs1 ++ ex2
  refine ⟨⟨gs2, 0⟩, taps, hgood2.1, hgood2.2, ?_, ?_⟩
  · rw [hcnt2, hcnt1]; simp; exact hps_len
  · intro j
    obtain ⟨_, hdepj, hvalj⟩ := htaps2 j (List.mem_finRange j)
    refine ⟨hdepj, fun a b => ?_⟩
    apply b2z_inj
    change valOf gs2 (taps j) a b = entry j a b
    rw [hvalj a b]
    have hws_sum : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
        (fun pw => valOf gs1 pw.2 a b)).sum =
        ((ps.filter (fun p => decide (p.mask j = 1))).map
          (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum := by
      have h1 : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => valOf gs1 pw.2 a b)) =
          ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b))) := by
        refine List.map_congr_left fun pw hpw => ?_
        exact (hprop1 pw (List.mem_filter.1 hpw).1).2.2 a b
      rw [h1]
      have h2 : (ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b)) =
          ((ws.map Prod.fst).filter (fun p => decide (p.mask j = 1))).map
            (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b)) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [h2, hmap1]
    rw [hws_sum]
    have hsplit_sum : ∀ (L : List (PairItem n m q)),
        (L.map (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum =
        (L.map (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum +
        (L.map (fun p => p.a1 a * p.a2 a)).sum +
        (L.map (fun p => p.b1 b * p.b2 b)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p rest ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ring
    rw [hsplit_sum, hps_sum j a b]
    dsimp only [α, β, anchored]
    set sA := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
    set sB := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
    have hz : ∀ t : F, t + t = 0 := zmod2_add_self
    calc entry j a v + sA + (entry j u b + entry j u v + sB) +
          (entry j a b + entry j a v + entry j u b + entry j u v + sA + sB)
        = entry j a b + (entry j a v + entry j a v) + (entry j u b + entry j u b) +
          (entry j u v + entry j u v) + (sA + sA) + (sB + sB) := by ring
      _ = entry j a b := by simp only [hz, add_zero]

theorem main_aux :
    let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      (g.inputs.length == 2) &&
      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
    let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
        (List.replicate width 0)
    let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
        ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
          PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩
    ∀ (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (u : Fin n) (v : Fin m) (t : ℕ),
      let F := ZMod 2
      let Mask := Fin q → F
      let Mat := Matrix (Fin n) (Fin m) F
      let entry := fun j a b => if G j a b then (1 : F) else 0
      let anchored : Fin q → Mat := fun j a b =>
        entry j a b + entry j a v + entry j u b + entry j u v
      fits n m q G t ↔
        ∃ blocks : Mask → Mat,
          (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
          (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro nl dp ft n m q G u v t F Mask Mat entry anchored
  constructor
  · rintro ⟨C, tap, hRB, hfan, hcnt, htap⟩
    exact forward_aux G u v t C tap hRB hfan hcnt htap
  · rintro ⟨blocks, hsum, hrank⟩
    exact backward_aux G u v t blocks hsum hrank

end PEqualNP.Outside.L_meta_33629_aux.Circ

namespace PEqualNP.Outside.L_meta_33629_aux.ThreeBall

private abbrev K := ZMod 2
private abbrev V (k : ℕ) := Fin k → K

private lemma zmod2_add_self (x : K) : x + x = 0 := by
  revert x; decide

private lemma zmod2_vec_add_self {k : ℕ} (x : V k) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

private lemma zmod2_mat_add_self {k : ℕ} (M : Matrix (Fin k) (Fin k) K) : M + M = 0 := by
  ext i j
  exact zmod2_add_self (M i j)

private lemma zmod2_eq_zero_or_one (x : K) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma finrank_sup_le {k : ℕ} (U W : Submodule K (V k)) :
    Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K ↥U + Module.finrank K ↥W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

private lemma mat_add_mulVecLin {k : ℕ} (X Y : Matrix (Fin k) (Fin k) K) (v : V k) :
    (X + Y).mulVecLin v = X.mulVecLin v + Y.mulVecLin v :=
  Matrix.add_mulVec X Y v

private lemma rank_add_le {k : ℕ} (X Y : Matrix (Fin k) (Fin k) K) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  have hsub : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [mat_add_mulVecLin]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact le_trans (Submodule.finrank_mono hsub) (finrank_sup_le _ _)

private lemma card_filter_submodule {k : ℕ} (W : Submodule K (V k)) [DecidablePred (· ∈ W)] :
    ((Finset.univ : Finset (V k)).filter (fun v => v ∈ W)).card = 2 ^ Module.finrank K ↥W := by
  have : Module.Free K ↥W := Module.Free.of_divisionRing K ↥W
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank K ↥W)) K ↥W) := ⟨Module.finBasis K ↥W⟩
  have hcard : Fintype.card ↥W = ((Finset.univ : Finset (V k)).filter (fun v => v ∈ W)).card :=
    Fintype.card_subtype _
  rw [← hcard, Fintype.card_congr b.equivFun.toEquiv, Fintype.card_pi]
  simp [ZMod.card]

private lemma finrank_map_equiv {k : ℕ} (e : V k ≃ₗ[K] V k) (U : Submodule K (V k)) :
    Module.finrank K ↥(U.map e.toLinearMap) = Module.finrank K ↥U := by
  have h := LinearMap.finrank_range_add_finrank_ker (e.toLinearMap.comp U.subtype)
  have hker0 : LinearMap.ker (e.toLinearMap.comp U.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact e.injective.comp Subtype.val_injective
  have hrange : LinearMap.range (e.toLinearMap.comp U.subtype) = U.map e.toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hrange, hker0, finrank_bot, add_zero] at h
  exact h

private lemma linearEquiv_of_rank_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (hA : A.rank = k) :
    Nonempty (V k ≃ₗ[K] V k) ∧ Function.Bijective A.mulVecLin := by
  have hfin : Module.finrank K (V k) = k := by
    simp [V]
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin]
    exact hA
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.1 htop
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.2 hsurj
  exact ⟨⟨LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩⟩, ⟨hinj, hsurj⟩⟩

private lemma exists_disjoint_subspace {k : ℕ} (eT eIT : V k ≃ₗ[K] V k)
    (heIT : ∀ v : V k, eIT v = v + eT v) :
    ∀ m : ℕ, 2 * m ≤ k →
      ∃ U : Submodule K (V k),
        Module.finrank K ↥U = m ∧ U ⊓ U.map eT.toLinearMap = ⊥
  | 0, _ => by
      refine ⟨⊥, by simp, by simp⟩
  | m + 1, hm => by
      classical
      rcases exists_disjoint_subspace eT eIT heIT m (by omega) with ⟨U, hU_dim, hU_disj⟩
      let TU : Submodule K (V k) := U.map eT.toLinearMap
      let W : Submodule K (V k) := U ⊔ TU
      have hTU_dim : Module.finrank K ↥TU = m := by
        rw [finrank_map_equiv, hU_dim]
      have hW_dim : Module.finrank K ↥W = 2 * m := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U TU
        rw [hU_disj, finrank_bot, add_zero, hU_dim, hTU_dim] at h
        show Module.finrank K ↥(U ⊔ TU) = 2 * m
        omega
      let Wfin : Finset (V k) := Finset.univ.filter (fun v => v ∈ W)
      have hWcard : Wfin.card = 2 ^ (2 * m) := by
        rw [card_filter_submodule W, hW_dim]
      let Bad1 : Finset (V k) := Wfin
      let Bad2 : Finset (V k) := Finset.univ.filter (fun v => eT v ∈ W)
      let Bad3 : Finset (V k) := Finset.univ.filter (fun v => eIT v ∈ W)
      have hBad2 : Bad2.card = 2 ^ (2 * m) := by
        rw [← hWcard]
        refine Finset.card_bij (fun v _ => eT v) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
        · intro v1 _ v2 _ h; exact eT.injective h
        · intro w hw
          refine ⟨eT.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eT.apply_symm_apply w⟩
          rw [eT.apply_symm_apply]
          exact (Finset.mem_filter.1 hw).2
      have hBad3 : Bad3.card = 2 ^ (2 * m) := by
        rw [← hWcard]
        refine Finset.card_bij (fun v _ => eIT v) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
        · intro v1 _ v2 _ h; exact eIT.injective h
        · intro w hw
          refine ⟨eIT.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eIT.apply_symm_apply w⟩
          rw [eIT.apply_symm_apply]
          exact (Finset.mem_filter.1 hw).2
      have hUnion_lt : (Bad1 ∪ Bad2 ∪ Bad3).card < (Finset.univ : Finset (V k)).card := by
        have h1 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
        have h2 := Finset.card_union_le Bad1 Bad2
        have huniv : (Finset.univ : Finset (V k)).card = 2 ^ k := by
          rw [Finset.card_univ, Fintype.card_pi]
          simp [ZMod.card]
        have hpow_le : 4 * 2 ^ (2 * m) ≤ 2 ^ k := by
          have : 4 * 2 ^ (2 * m) = 2 ^ (2 * m + 2) := by
            rw [pow_add]; ring
          rw [this]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ (2 * m) := pow_pos (by decide) _
        rw [huniv]
        have : Bad1.card = 2 ^ (2 * m) := hWcard
        omega
      have hex_v : ∃ v : V k, v ∉ Bad1 ∪ Bad2 ∪ Bad3 := by
        by_contra hall
        push Not at hall
        have heq : Bad1 ∪ Bad2 ∪ Bad3 = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          exact hall v
        rw [heq] at hUnion_lt
        exact lt_irrefl _ hUnion_lt
      rcases hex_v with ⟨v, hv_not⟩
      have hv_nW : v ∉ W := fun h => hv_not
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)))
      have hTv_nW : eT v ∉ W := fun h => hv_not
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)))
      have hITv_nW : v + eT v ∉ W := fun h => hv_not
        (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ v, by rw [heIT v]; exact h⟩))
      let U' : Submodule K (V k) := U ⊔ Submodule.span K {v}
      have hv_nU : v ∉ U := fun h => hv_nW (Submodule.mem_sup_left h)
      have hU'_dim : Module.finrank K ↥U' = m + 1 := by
        have hinf : U ⊓ Submodule.span K {v} = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          rcases hx with ⟨hxU, hxS⟩
          change x ∈ U at hxU
          change x ∈ Submodule.span K {v} at hxS
          rw [Submodule.mem_span_singleton] at hxS
          rcases hxS with ⟨a, rfl⟩
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simp
          · rw [one_smul] at hxU
            exact absurd hxU hv_nU
        have hspan_dim : Module.finrank K ↥(Submodule.span K {v}) = 1 := by
          have hv0 : v ≠ 0 := fun h0 => hv_nU (h0 ▸ U.zero_mem)
          exact finrank_span_singleton hv0
        have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {v})
        rw [hinf, finrank_bot, add_zero, hU_dim, hspan_dim] at h
        exact h
      have hU'_disj : U' ⊓ U'.map eT.toLinearMap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rcases hx with ⟨hx1, hx2⟩
        rcases Submodule.mem_sup.1 hx1 with ⟨u1, hu1, s1, hs1, hxeq1⟩
        rw [Submodule.mem_span_singleton] at hs1
        rcases hs1 with ⟨a, rfl⟩
        rcases Submodule.mem_map.1 hx2 with ⟨y, hy, hyeq⟩
        rcases Submodule.mem_sup.1 hy with ⟨u2, hu2, s2, hs2, hyeq2⟩
        rw [Submodule.mem_span_singleton] at hs2
        rcases hs2 with ⟨b, rfl⟩
        have hx_eq : u1 + a • v = eT u2 + b • eT v := by
          rw [hxeq1, ← hyeq, ← hyeq2, map_add, map_smul]
          rfl
        have hcomb : a • v + b • eT v = u1 + eT u2 := by
          have h1 := congrArg (fun z : V k => z + u1 + b • eT v) hx_eq
          have hl : u1 + a • v + u1 + b • eT v = a • v + b • eT v := by
            calc
              u1 + a • v + u1 + b • eT v = (u1 + u1) + (a • v + b • eT v) := by abel
              _ = 0 + (a • v + b • eT v) := by rw [zmod2_vec_add_self]
              _ = a • v + b • eT v := zero_add _
          have hr : eT u2 + b • eT v + u1 + b • eT v = u1 + eT u2 := by
            calc
              eT u2 + b • eT v + u1 + b • eT v = (u1 + eT u2) + (b • eT v + b • eT v) := by abel
              _ = (u1 + eT u2) + 0 := by rw [zmod2_vec_add_self]
              _ = u1 + eT u2 := add_zero _
          rw [hl, hr] at h1
          exact h1
        have hWmem : a • v + b • eT v ∈ W := by
          rw [hcomb]
          exact Submodule.add_mem_sup hu1 ⟨u2, hu2, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl
        · simp only [zero_smul, add_zero] at hxeq1 hx_eq
          have hu1_in : u1 ∈ U ⊓ TU := ⟨hu1, by rw [hx_eq]; exact ⟨u2, hu2, rfl⟩⟩
          rw [hU_disj] at hu1_in
          rw [← hxeq1]
          exact hu1_in
        · simp only [zero_smul, one_smul, zero_add] at hWmem
          exact absurd hWmem hTv_nW
        · simp only [zero_smul, one_smul, add_zero] at hWmem
          exact absurd hWmem hv_nW
        · simp only [one_smul] at hWmem
          exact absurd hWmem hITv_nW
      exact ⟨U', hU'_dim, hU'_disj⟩

private lemma exists_witness_min_p {k p q r : ℕ} (A B : Matrix (Fin k) (Fin k) K)
    (hA : A.rank = k) (hB : B.rank = k) (hAB : (A + B).rank = k)
    (hpq : p ≤ q) (hpr : p ≤ r) (h1 : k ≤ p + q) (h2 : k ≤ p + r) :
    ∃ C : Matrix (Fin k) (Fin k) K,
      C.rank ≤ p ∧ (A + C).rank ≤ q ∧ (B + C).rank ≤ r := by
  have hbijA := (linearEquiv_of_rank_eq A hA).2
  have hbijB := (linearEquiv_of_rank_eq B hB).2
  have hbijAB := (linearEquiv_of_rank_eq (A + B) hAB).2
  let eA : V k ≃ₗ[K] V k := LinearEquiv.ofBijective A.mulVecLin hbijA
  let eB : V k ≃ₗ[K] V k := LinearEquiv.ofBijective B.mulVecLin hbijB
  let eAB : V k ≃ₗ[K] V k := LinearEquiv.ofBijective (A + B).mulVecLin hbijAB
  let eT : V k ≃ₗ[K] V k := eB.trans eA.symm
  let eIT : V k ≃ₗ[K] V k := eAB.trans eA.symm
  have heIT : ∀ v : V k, eIT v = v + eT v := by
    intro v
    apply eA.injective
    have h1' : eA (eIT v) = (A + B).mulVecLin v := by
      change eA (eA.symm (eAB v)) = _
      rw [eA.apply_symm_apply]
      rfl
    have h2' : eA (v + eT v) = A.mulVecLin v + B.mulVecLin v := by
      rw [map_add]
      have : eA (eT v) = B.mulVecLin v := by
        change eA (eA.symm (eB v)) = _
        rw [eA.apply_symm_apply]
        rfl
      rw [this]
      rfl
    rw [h1', h2', mat_add_mulVecLin]
  let d := min p (k / 2)
  have hd_le : 2 * d ≤ k := by omega
  rcases exists_disjoint_subspace eT eIT heIT d hd_le with ⟨U, hU_dim, hU_disj⟩
  let S1 : Submodule K (V k) := U.map eT.toLinearMap
  let S2 : Submodule K (V k) := U.map eIT.toLinearMap
  have hS1_dim : Module.finrank K ↥S1 = d := by
    rw [finrank_map_equiv, hU_dim]
  have hS12_disj : S1 ⊓ S2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    rcases Submodule.mem_map.1 hx1 with ⟨u1, hu1, rfl⟩
    rcases Submodule.mem_map.1 hx2 with ⟨u2, hu2, hu2eq⟩
    have heq : eT u1 = u2 + eT u2 := by
      have : eIT u2 = eT u1 := hu2eq
      rw [← this, heIT]
    have hu2_eq : u2 = eT (u1 + u2) := by
      rw [map_add]
      have h' := congrArg (fun z : V k => z + eT u2) heq
      rw [add_assoc, zmod2_vec_add_self, add_zero] at h'
      exact h'.symm
    have hu2_in : u2 ∈ U ⊓ S1 := ⟨hu2, ⟨u1 + u2, U.add_mem hu1 hu2, hu2_eq.symm⟩⟩
    rw [hU_disj] at hu2_in
    have hu20 : u2 = 0 := hu2_in
    rw [← hu2eq, hu20, map_zero]
  rcases Submodule.exists_isCompl (S1 ⊔ S2) with ⟨R, hR⟩
  let Kker : Submodule K (V k) := S2 ⊔ R
  have hcompl : IsCompl S1 Kker := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      rcases hx with ⟨hx1, hxK⟩
      rcases Submodule.mem_sup.1 hxK with ⟨s2, hs2, r0, hr0, hxeq⟩
      have hr0_in : r0 ∈ (S1 ⊔ S2) ⊓ R := by
        refine ⟨?_, hr0⟩
        have hr_eq : r0 = x + s2 := by
          have h' := congrArg (fun z : V k => z + s2) hxeq
          rw [add_comm s2 r0, add_assoc, zmod2_vec_add_self, add_zero] at h'
          exact h'
        rw [hr_eq]
        exact Submodule.add_mem_sup hx1 hs2
      rw [hR.inf_eq_bot] at hr0_in
      have hr00 : r0 = 0 := hr0_in
      rw [hr00, add_zero] at hxeq
      have hx12 : x ∈ S1 ⊓ S2 := ⟨hx1, hxeq ▸ hs2⟩
      rw [hS12_disj] at hx12
      exact hx12
    · rw [codisjoint_iff]
      change S1 ⊔ (S2 ⊔ R) = ⊤
      rw [← sup_assoc]
      exact hR.sup_eq_top
  let Dlin : V k →ₗ[K] V k := S1.subtype.comp (Submodule.projectionOnto S1 Kker hcompl)
  have hD_on_S1 : ∀ x ∈ S1, Dlin x = x := by
    intro x hx
    change (Submodule.projectionOnto S1 Kker hcompl x : V k) = x
    have := Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩
    exact congrArg Subtype.val this
  have hD_on_S2 : ∀ x ∈ S2, Dlin x = 0 := by
    intro x hx
    change (Submodule.projectionOnto S1 Kker hcompl x : V k) = 0
    have hxK : x ∈ Kker := Submodule.mem_sup_left hx
    have := Submodule.projectionOnto_apply_right hcompl ⟨x, hxK⟩
    exact congrArg Subtype.val this
  let Clin : V k →ₗ[K] V k := eA.toLinearMap.comp Dlin
  let C : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix' Clin
  have hC_lin : C.mulVecLin = Clin := Matrix.toLin'_toMatrix' Clin
  have hfin_V : Module.finrank K (V k) = k := by
    simp [V]
  have hrank_comp_eA : ∀ f : V k →ₗ[K] V k,
      Module.finrank K ↥(LinearMap.range (eA.toLinearMap.comp f)) =
        Module.finrank K ↥(LinearMap.range f) := by
    intro f
    rw [LinearMap.range_comp]
    exact finrank_map_equiv eA (LinearMap.range f)
  have hC_rank : C.rank ≤ p := by
    unfold Matrix.rank
    rw [hC_lin]
    change Module.finrank K ↥(LinearMap.range (eA.toLinearMap.comp Dlin)) ≤ p
    rw [hrank_comp_eA]
    have hsub : LinearMap.range Dlin ≤ S1 := by
      rintro _ ⟨v, rfl⟩
      exact (Submodule.projectionOnto S1 Kker hcompl v).2
    have hle := Submodule.finrank_mono hsub
    rw [hS1_dim] at hle
    omega
  have hAC_rank : (A + C).rank ≤ q := by
    unfold Matrix.rank
    have hlin : (A + C).mulVecLin = eA.toLinearMap.comp (LinearMap.id + Dlin) := by
      refine LinearMap.ext fun v => ?_
      rw [mat_add_mulVecLin, hC_lin]
      change eA v + eA (Dlin v) = eA (v + Dlin v)
      rw [map_add]
    rw [hlin, hrank_comp_eA]
    have hker_sub : S1 ≤ LinearMap.ker (LinearMap.id + Dlin) := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, hD_on_S1 x hx]
      exact zmod2_vec_add_self x
    have hker_ge : d ≤ Module.finrank K ↥(LinearMap.ker (LinearMap.id + Dlin)) := by
      rw [← hS1_dim]
      exact Submodule.finrank_mono hker_sub
    have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.id + Dlin)
    rw [hfin_V] at hrk
    omega
  have hBC_rank : (B + C).rank ≤ r := by
    unfold Matrix.rank
    have hlin : (B + C).mulVecLin = eA.toLinearMap.comp (eT.toLinearMap + Dlin) := by
      refine LinearMap.ext fun v => ?_
      rw [mat_add_mulVecLin, hC_lin]
      have hBeT : B.mulVecLin v = eA (eT v) := by
        change eB v = eA (eA.symm (eB v))
        rw [eA.apply_symm_apply]
      rw [hBeT]
      change eA (eT v) + eA (Dlin v) = eA (eT v + Dlin v)
      rw [map_add]
    rw [hlin, hrank_comp_eA]
    have hker_sub : U ≤ LinearMap.ker (eT.toLinearMap + Dlin) := by
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.add_apply]
      have hIT_mem : u + eT u ∈ S2 := by
        rw [← heIT u]
        exact ⟨u, hu, rfl⟩
      have h0 : Dlin (u + eT u) = 0 := hD_on_S2 _ hIT_mem
      have hTu : Dlin (eT u) = eT u := hD_on_S1 _ ⟨u, hu, rfl⟩
      rw [map_add, hTu] at h0
      have hDu : Dlin u = eT u := by
        have h' := congrArg (fun z : V k => z + eT u) h0
        rw [add_assoc, zmod2_vec_add_self, add_zero, zero_add] at h'
        exact h'
      change eT u + Dlin u = 0
      rw [hDu]
      exact zmod2_vec_add_self _
    have hker_ge : d ≤ Module.finrank K ↥(LinearMap.ker (eT.toLinearMap + Dlin)) := by
      rw [← hU_dim]
      exact Submodule.finrank_mono hker_sub
    have hrk := LinearMap.finrank_range_add_finrank_ker (eT.toLinearMap + Dlin)
    rw [hfin_V] at hrk
    omega
  exact ⟨C, hC_rank, hAC_rank, hBC_rank⟩

theorem solve :
∀ (k p q r : ℕ) (A B : Matrix (Fin k) (Fin k) (ZMod 2)),
  A.rank = k → B.rank = k → (A+B).rank = k →
  ((∃ C : Matrix (Fin k) (Fin k) (ZMod 2),
    C.rank ≤ p ∧ (A+C).rank ≤ q ∧ (B+C).rank ≤ r) ↔
    (k ≤ p+q ∧ k ≤ p+r ∧ k ≤ q+r)) := by
  intro k p q r A B hA hB hAB
  constructor
  · rintro ⟨C, hCp, hACq, hBCr⟩
    have h1 : k ≤ p + q := by
      have heq : C + (A + C) = A := by
        calc
          C + (A + C) = A + (C + C) := by abel
          _ = A + 0 := by rw [PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self]
          _ = A := add_zero A
      have hle := PEqualNP.Outside.L_meta_33629_aux.ThreeBall.rank_add_le C (A + C)
      rw [heq, hA] at hle
      omega
    have h2 : k ≤ p + r := by
      have heq : C + (B + C) = B := by
        calc
          C + (B + C) = B + (C + C) := by abel
          _ = B + 0 := by rw [PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self]
          _ = B := add_zero B
      have hle := PEqualNP.Outside.L_meta_33629_aux.ThreeBall.rank_add_le C (B + C)
      rw [heq, hB] at hle
      omega
    have h3 : k ≤ q + r := by
      have heq : (A + C) + (B + C) = A + B := by
        calc
          (A + C) + (B + C) = (A + B) + (C + C) := by abel
          _ = (A + B) + 0 := by rw [PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self]
          _ = A + B := add_zero _
      have hle := PEqualNP.Outside.L_meta_33629_aux.ThreeBall.rank_add_le (A + C) (B + C)
      rw [heq, hAB] at hle
      omega
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hp : p ≤ q ∧ p ≤ r
    · exact PEqualNP.Outside.L_meta_33629_aux.ThreeBall.exists_witness_min_p A B hA hB hAB hp.1 hp.2 h1 h2
    · by_cases hq : q ≤ p ∧ q ≤ r
      · have hAAB : A + (A + B) = B := by
          rw [← add_assoc, PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self, zero_add]
        rcases PEqualNP.Outside.L_meta_33629_aux.ThreeBall.exists_witness_min_p A (A + B) hA hAB
          (by rw [hAAB]; exact hB) hq.1 hq.2 (by omega) h3 with ⟨C', hC'q, hAC'p, hABC'r⟩
        refine ⟨A + C', hAC'p, ?_, ?_⟩
        · rw [← add_assoc, PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self, zero_add]
          exact hC'q
        · have heq : B + (A + C') = (A + B) + C' := by abel
          rw [heq]
          exact hABC'r
      · have hr : r ≤ p ∧ r ≤ q := by omega
        have hBAB : B + (A + B) = A := by
          calc
            B + (A + B) = A + (B + B) := by abel
            _ = A + 0 := by rw [PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self]
            _ = A := add_zero A
        rcases PEqualNP.Outside.L_meta_33629_aux.ThreeBall.exists_witness_min_p B (A + B) hB hAB
          (by rw [hBAB]; exact hA) hr.1 hr.2 (by omega) (by omega) with ⟨C', hC'r, hBC'p, hABC'q⟩
        refine ⟨B + C', hBC'p, ?_, ?_⟩
        · have heq : A + (B + C') = (A + B) + C' := by abel
          rw [heq]
          exact hABC'q
        · rw [← add_assoc, PEqualNP.Outside.L_meta_33629_aux.ThreeBall.zmod2_mat_add_self, zero_add]
          exact hC'r

end PEqualNP.Outside.L_meta_33629_aux.ThreeBall

namespace PEqualNP.Outside.L_meta_33629_aux
open Finset
open scoped BigOperators Classical
noncomputable section
abbrev F := ZMod 2
abbrev Profile (l : Nat) := Fin l → Fin 2 → F
variable {l : Nat}

def projection (Q : Submodule F (Profile l)) (i : Fin l) : Q →ₗ[F] (Fin 2 → F) where
  toFun z := z.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dim (Q : Submodule F (Profile l)) (i : Fin l) :=
  Module.finrank F (Submodule.span F {v : Fin 2 → F | ∃ z ∈ Q, z i = v})

lemma span_projection (Q : Submodule F (Profile l)) (i : Fin l) :
    Submodule.span F {v : Fin 2 → F | ∃ z ∈ Q, z i = v} = LinearMap.range (projection Q i) := by
  have h : {v : Fin 2 → F | ∃ z ∈ Q, z i = v} = (LinearMap.range (projection Q i) : Set (Fin 2 → F)) := by
    ext v
    exact ⟨fun ⟨z,hz,he⟩ => ⟨⟨z,hz⟩,he⟩,fun ⟨z,he⟩ => ⟨z.val,z.property,he⟩⟩
  rw [h,Submodule.span_eq]

def freq (s : Nat) := if s = 0 then 0 else if s = 1 then 2 else 3

lemma active_count (Q : Submodule F (Profile l)) (i : Fin l) :
    4 * (univ.filter (fun z : Q => z.val i ≠ 0)).card = freq (dim Q i) * Fintype.card Q := by
  classical
  let f := projection Q i
  let k := (univ.filter (fun z : Q => z.val i = 0)).card
  have hk : k = Fintype.card (LinearMap.ker f) := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext z
    simp [f,projection,LinearMap.mem_ker]
  have ht := LinearMap.finrank_range_add_finrank_ker f
  have hdim : dim Q i = Module.finrank F (LinearMap.range f) := by rw [dim,span_projection]
  have hsize : Fintype.card Q = 2 ^ (dim Q i) * k := by
    rw [hk,Module.card_eq_pow_finrank (K := F),Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker f),hdim,← ht]
    simp only [F,ZMod.card,pow_add]
  have hlim : dim Q i ≤ 2 := by
    rw [hdim]
    simpa [Module.finrank_pi] using (LinearMap.range f).finrank_le
  have hcount := card_filter_add_card_filter_not (s := univ) (p := fun z : Q => z.val i = 0)
  rw [card_univ] at hcount
  change k + _ = _ at hcount
  let hits := (univ.filter (fun z : Q => z.val i ≠ 0)).card
  have hc : k + hits = Fintype.card Q := by
    rw [← hcount]
  change 4 * hits = _
  clear hcount hk ht hdim
  generalize h : dim Q i = s at *
  interval_cases s <;> norm_num [freq] at hsize ⊢ <;> omega

lemma total_active (Q : Submodule F (Profile l)) (d : Fin l → Nat) :
    4 * (∑ z : Q, ∑ i : Fin l, if z.val i ≠ 0 then d i else 0) =
    Fintype.card Q * ∑ i, (if dim Q i = 0 then 0 else if dim Q i = 1 then 2*d i else 3*d i) := by
  classical
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const,smul_eq_mul]
  have hc := active_count Q i
  calc
    4 * (_ * d i) = (4 * _) * d i := (Nat.mul_assoc _ _ _).symm
    _ = (freq (dim Q i) * Fintype.card Q) * d i := by rw [hc]
    _ = _ := by unfold freq; split_ifs <;> ring

lemma block_rank (d : Nat) (U V : Matrix (Fin (2*d)) (Fin (2*d)) F)
    (h : U.rank = 2*d ∧ V.rank = 2*d ∧ (U+V).rank = 2*d)
    (p : Fin 2 → F) :
    (p 0 • U + p 1 • V).rank = if p = 0 then 0 else 2*d := by
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  have hz : p = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨ha,hb⟩; funext i; fin_cases i <;> assumption
  rcases binary (p 0) with h₀ | h₀ <;> rcases binary (p 1) with h₁ | h₁ <;>
    simp [hz,h₀,h₁,h.1,h.2.1,h.2.2]
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {l : Nat} {n : Fin l → Nat}
abbrev K := ZMod 2
abbrev Block (n : Fin l → Nat) := (i : Fin l) → Matrix (Fin (n i)) (Fin (n i)) K

lemma block_apply (M : Block n) (x : (Σ i, Fin (n i)) → K) (i : Fin l) (j : Fin (n i)) :
    (blockDiagonal' M).mulVecLin x ⟨i,j⟩ = (M i).mulVecLin (fun a => x ⟨i,a⟩) j := by
  simp only [mulVecLin_apply,mulVec,dotProduct,← univ_sigma_univ,sum_sigma]
  rw [sum_eq_single i]
  · simp [blockDiagonal'_apply_eq]
  · intro b _ hb
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
  · simp

lemma block_rank_sum (M : Block n) : (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  let g := (blockDiagonal' M).mulVecLin
  let r := fun i => (M i).mulVecLin.range
  let t : LinearMap.range g →ₗ[K] ((i : Fin l) → r i) := {
    toFun := fun y i => ⟨fun j => y.val ⟨i,j⟩,by
      obtain ⟨x,hx⟩ := y.property
      exact ⟨fun a => x ⟨i,a⟩,funext (fun j => (block_apply M x i j).symm.trans (congrFun hx ⟨i,j⟩))⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ht : Function.Bijective t := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext ⟨i,j⟩
      exact congrFun (congrArg Subtype.val (congrFun h i)) j
    · intro z
      have hz (i : Fin l) : ∃ x, (M i).mulVecLin x = (z i).val := (z i).property
      choose x hx using hz
      let X : (Σ i, Fin (n i)) → K := fun ij => x ij.1 ij.2
      refine ⟨⟨g X,⟨_,rfl⟩⟩,?_⟩
      funext i
      apply Subtype.ext
      funext j
      exact (block_apply M X i j).trans (congrFun (hx i) j)
  exact (LinearEquiv.ofBijective t ht).finrank_eq.trans (Module.finrank_pi_fintype K)

lemma reflected_lower {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I K) (C : Matrix I J K) :
    2 * C.rank ≤ (fromBlocks A C C.transpose 0).rank := by
  classical
  let X := fromBlocks A C C.transpose (0 : Matrix J J K)
  let L := LinearMap.range X.mulVecLin
  let R := LinearMap.range C.transpose.mulVecLin
  let U := LinearMap.range C.mulVecLin
  have hX (x : I ⊕ J → K) :
      X.mulVecLin x = Sum.elim (A *ᵥ (x ∘ Sum.inl) + C *ᵥ (x ∘ Sum.inr))
        (C.transpose *ᵥ (x ∘ Sum.inl)) := by
    simp [X, Matrix.mulVecLin_apply, fromBlocks_mulVec]
  let p : L →ₗ[K] (J → K) :=
    (LinearMap.funLeft K K Sum.inr).domRestrict L
  let φ : L →ₗ[K] R := p.codRestrict R (by
    rintro ⟨y, ⟨x, rfl⟩⟩
    refine ⟨x ∘ Sum.inl, ?_⟩
    funext j
    change (C.transpose *ᵥ (x ∘ Sum.inl)) j = X.mulVecLin x (Sum.inr j)
    rw [hX] <;> rfl)
  have hφ : Function.Surjective φ := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    let z : I ⊕ J → K := Sum.elim x 0
    refine ⟨⟨X.mulVecLin z, LinearMap.mem_range_self _ z⟩, ?_⟩
    apply Subtype.ext
    funext j
    change X.mulVecLin z (Sum.inr j) = (C.transpose *ᵥ x) j
    rw [hX] <;> rfl
  let e : (I → K) →ₗ[K] (I ⊕ J → K) :=
    { toFun := fun x => Sum.elim x 0
      map_add' := fun x y => by
        funext j
        cases j <;> simp
      map_smul' := fun s x => by
        funext j
        cases j <;> simp }
  let e' : U →ₗ[K] L := (e.domRestrict U).codRestrict L (by
    rintro ⟨y, ⟨x, rfl⟩⟩
    let z : I ⊕ J → K := Sum.elim 0 x
    refine ⟨z, ?_⟩
    change X.mulVecLin z = Sum.elim (C *ᵥ x) 0
    rw [hX]
    have hz : z ∘ Sum.inl = 0 := rfl
    have hz' : z ∘ Sum.inr = x := rfl
    simp [hz, hz'])
  let ι : U →ₗ[K] LinearMap.ker φ := e'.codRestrict _ (by
    intro u
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rfl)
  have hι : Function.Injective ι := by
    intro u v h
    apply Subtype.ext
    funext j
    exact congrArg (fun y : LinearMap.ker φ => y.1.1 (Sum.inl j)) h
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top] at hrn
  change C.transpose.rank + Module.finrank K (LinearMap.ker φ) = X.rank at hrn
  rw [rank_transpose] at hrn
  have hl := LinearMap.finrank_le_finrank_of_injective hι
  change C.rank ≤ Module.finrank K (LinearMap.ker φ) at hl
  change 2 * C.rank ≤ X.rank
  omega
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {l : Nat}

def profileCost (Q : Submodule F (Profile l)) (d : Fin l → Nat) :=
  ∑ i, if dim Q i = 0 then 0 else if dim Q i = 1 then 2*d i else 3*d i

def pencil {d : Fin l → Nat} (U V : Block (fun i => 2*d i)) (z : Profile l) :=
  blockDiagonal' (fun i => z i 0 • U i + z i 1 • V i)

theorem expected_rank (Q : Submodule F (Profile l)) (d : Fin l → Nat)
    (U V : Block (fun i => 2*d i)) (h : ∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧ (U i + V i).rank = 2*d i)
    (A : Q → Matrix (Σ i, Fin (2*d i)) (Σ i, Fin (2*d i)) F) :
    Fintype.card Q * profileCost Q d ≤ ∑ z : Q,
      (fromBlocks (A z) (pencil U V z.val) (pencil U V z.val).transpose 0).rank := by
  rw [profileCost,← total_active Q d,mul_sum]
  apply sum_le_sum
  intro z _
  apply le_trans _ (reflected_lower (A z) (pencil U V z.val))
  rw [pencil,block_rank_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [block_rank _ _ _ (h i)]
  by_cases hz : z.val i = 0 <;> simp [hz] <;> omega

lemma linear_frequency {D : Type} [Fintype D] [AddCommGroup D] [Module F D] (a : D →ₗ[F] F) :
    2 * (univ.filter (fun z => a z ≠ 0)).card ≤ Fintype.card D := by
  classical
  by_cases h : ∃ y, a y ≠ 0
  · obtain ⟨y,hy⟩ := h
    have bit : ∀ t : F, t ≠ 0 → t = 1 := by decide
    let on := univ.filter (fun z => a z ≠ 0)
    let off := univ.filter (fun z => a z = 0)
    have sub : on.image (fun x => x+y) ⊆ off := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hx' := bit _ (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,hx',bit _ hy]; decide⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ (fun _ _ he => add_right_cancel he)] at hc
    have ht : off.card + on.card = Fintype.card D := by
      simpa only [card_univ] using card_filter_add_card_filter_not (s := univ) (p := fun z => a z = 0)
    change 2 * on.card ≤ _
    omega
  · push_neg at h
    simp [h]

theorem residual_cost (Q : Submodule F (Profile l)) (d : Fin l → Nat)
    (U V : Block (fun i => 2*d i)) (h : ∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧ (U i + V i).rank = 2*d i)
    (A : Q → Matrix (Σ i, Fin (2*d i)) (Σ i, Fin (2*d i)) F)
    (b : Nat) (α : Fin b → Q →ₗ[F] F)
    (hb : ∀ z : Q, (fromBlocks (A z) (pencil U V z.val) (pencil U V z.val).transpose 0).rank ≤
       2 * (univ.filter (fun j => α j z ≠ 0)).card) :
    profileCost Q d ≤ b := by
  classical
  have hl := expected_rank Q d U V h A
  have hr := sum_le_sum (s := univ) (fun z _ => hb z)
  have hu : (∑ z : Q, 2 * (univ.filter (fun j => α j z ≠ 0)).card) ≤ Fintype.card Q * b := by
    calc
      _ = ∑ j : Fin b, 2 * (univ.filter (fun z => α j z ≠ 0)).card := by
        simp only [← mul_sum,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ : Fin b, Fintype.card Q := sum_le_sum (fun j _ => linear_frequency (α j))
      _ = _ := by simp [Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left (hl.trans (hr.trans hu)) Fintype.card_pos
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Finset Submodule Module
open scoped BigOperators Classical
noncomputable section

lemma shorten {F E P : Type} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup P] [Module F P] {t : Nat} (H : Fin t → E) (S : Submodule F E) (Y : P →ₗ[F] E)
    (hS : S ≤ span F (Set.range H)) (hY : ∀ z, Y z ∈ span F (Set.range H)) :
    ∃ b : Nat, finrank F S + b ≤ t ∧ ∃ (idx : Fin b → Fin t) (a : Fin b → P →ₗ[F] F),
      ∀ z, (∑ i, a i z • H (idx i)) - Y z ∈ S := by
  classical
  let B := span F (Set.range H)
  let q := S.mkQ
  let p := q.comp B.subtype
  let G := fun i => q (H i)
  let T := span F (Set.range G)
  have hT : LinearMap.range p = T := by
    rw [LinearMap.range_comp,range_subtype,Submodule.map_span,← Set.range_comp]
    rfl
  have hk : LinearMap.ker p = S.comap B.subtype := by
    rw [LinearMap.ker_comp]; simp [q]
  have hd := LinearMap.finrank_range_add_finrank_ker p
  rw [hT,hk,(Submodule.comapSubtypeEquivOfLe hS).finrank_eq] at hd
  have hb : finrank F B ≤ t := by
    have h := finrank_range_le_card (R := F) H
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨v,hv,hspan,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range G)
  choose idx hidx using hv
  let hY' : ∀ z, q (Y z) ∈ span F (Set.range v) := by
    intro z
    rw [hspan]
    change q (Y z) ∈ T
    rw [← hT]
    exact ⟨⟨_,hY z⟩,rfl⟩
  let f := (q.comp Y).codRestrict _ hY'
  let basis := Basis.span hi
  let a := fun i => (basis.coord i).comp f
  refine ⟨finrank F T,by omega,idx,a,?_⟩
  intro z
  have hh := congrArg Subtype.val (basis.sum_repr (f z))
  have he : (∑ i, a i z • v i) = q (Y z) := by
    change _ = (f z).val
    simpa only [Submodule.coe_sum,Submodule.coe_smul,basis,Basis.span_apply,a,Basis.coord_apply,LinearMap.comp_apply] using hh
  have hq : q ((∑ i, a i z • H (idx i)) - Y z) = 0 := by
    rw [map_sub,map_sum,sub_eq_zero,← he]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    exact congrArg (fun w => a i z • w) (hidx i)
  exact (Submodule.Quotient.mk_eq_zero S).mp hq
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Submodule Finset
open scoped BigOperators Classical
noncomputable section
variable {l : Nat}
abbrev Sq (I : Type) := Matrix I I F

def topMap (I : Type) : Sq I →ₗ[F] Sq (I ⊕ I) where
  toFun A := fromBlocks A 0 0 0
  map_add' A B := by simp [fromBlocks_add]
  map_smul' a A := by simp [fromBlocks_smul]

def reflMap (I : Type) : Sq I →ₗ[F] Sq (I ⊕ I) where
  toFun C := fromBlocks 0 C C.transpose 0
  map_add' A B := by simp [fromBlocks_add]
  map_smul' a A := by simp [fromBlocks_smul]

def pencilMap {d : Fin l → Nat} (U V : Block (fun i => 2*d i)) :
    Profile l →ₗ[F] Sq (Σ i, Fin (2*d i)) where
  toFun := pencil U V
  map_add' a b := by
    unfold pencil; rw [← blockDiagonal'_add]; congr 1; funext i
    simp only [Pi.add_apply,add_smul]; abel
  map_smul' c a := by
    unfold pencil; rw [← blockDiagonal'_smul]; congr 1; funext i
    simp only [Pi.smul_apply,smul_add,smul_smul,RingHom.id_apply,smul_eq_mul]

lemma rank_subadd {I : Type} [Fintype I] (A B : Sq I) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_weight {I J : Type} [Fintype I] [Fintype J] (H : J → Sq I) (hH : ∀ j, (H j).rank ≤ 2) (p : J → F) :
    (∑ j, p j • H j).rank ≤ 2 * (univ.filter (fun j => p j ≠ 0)).card := by
  classical
  have general (T : Finset J) : (∑ j ∈ T, p j • H j).rank ≤ 2 * (T.filter (fun j => p j ≠ 0)).card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [sum_insert hj]
      rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (p j) with h | h
      · simpa [h,filter_insert] using ih
      · have ht := rank_subadd (H j) (∑ i ∈ T, p i • H i)
        have hn : j ∉ T.filter (fun i => p i ≠ 0) := fun q => hj (mem_filter.mp q).1
        rw [h,one_smul,filter_insert,if_pos (by rw [h]; decide),card_insert_of_notMem hn]
        have := hH j
        omega
  exact general univ

theorem bank_lower (d : Fin l → Nat) (U V : Block (fun i => 2*d i))
    (h : ∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧ (U i + V i).rank = 2*d i)
    (Q : Submodule F (Profile l)) (S : Submodule F (Sq (Σ i, Fin (2*d i))))
    (t : Nat) (H : Fin t → Sq ((Σ i, Fin (2*d i)) ⊕ (Σ i, Fin (2*d i)))) (hr : ∀ j, (H j).rank ≤ 2)
    (hs : ∀ A ∈ S, ∀ z ∈ Q, fromBlocks A (pencil U V z) (pencil U V z).transpose 0 ∈ span F (Set.range H)) :
    finrank F S + profileCost Q d ≤ t := by
  classical
  let I := Σ i, Fin (2*d i)
  let T := S.map (topMap I)
  let Y := ((reflMap I).comp (pencilMap U V)).comp Q.subtype
  have hp : pencil U V 0 = 0 := (pencilMap U V).map_zero
  have hT : T ≤ span F (Set.range H) := by
    rintro _ ⟨A,hA,rfl⟩
    simpa only [hp,transpose_zero,topMap,LinearMap.coe_mk,AddHom.coe_mk] using hs A hA 0 Q.zero_mem
  have hY (z : Q) : Y z ∈ span F (Set.range H) := hs 0 S.zero_mem z.val z.property
  obtain ⟨b,hb,idx,a,ha⟩ := shorten H T Y hT hY
  have hchoose (z : Q) : ∃ A : Sq I, (∑ i, a i z • H (idx i)) =
      fromBlocks A (pencil U V z.val) (pencil U V z.val).transpose 0 := by
    obtain ⟨A,_,hA⟩ := ha z
    refine ⟨A,?_⟩
    rw [← sub_add_cancel (∑ i, a i z • H (idx i)) (Y z),← hA]
    change fromBlocks A 0 0 0 + fromBlocks 0 _ _ 0 = _
    simp [fromBlocks_add,pencilMap]
  choose A hA using hchoose
  have hres := residual_cost Q d U V h A b a (fun z => by
    rw [← hA z]; exact rank_weight _ (fun j => hr (idx j)) _)
  have hinj : Function.Injective (topMap I) := fun a b he => (fromBlocks_inj.mp he).1
  have hd := (S.equivMapOfInjective _ hinj).finrank_eq
  change finrank F S = finrank F T at hd
  rw [hd]
  exact (Nat.add_le_add_left hres _).trans hb
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Finset Submodule
open scoped BigOperators Classical
noncomputable section

lemma rank_one_decomp {I : Type} [Fintype I] [DecidableEq I] (B : Sq I) :
    ∃ (a : Fin B.rank → I → ZMod 2) (b : Fin B.rank → I → ZMod 2),
      B = ∑ k : Fin B.rank, Matrix.vecMulVec (a k) (b k) := by
  let bas := Module.finBasis (ZMod 2) (LinearMap.range B.mulVecLin)
  let a : Fin B.rank → I → ZMod 2 := fun k => (bas k).1
  let b : Fin B.rank → I → ZMod 2 := fun k j =>
    bas.repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  refine ⟨a, b, ?_⟩
  ext i j
  have hcol : B.mulVecLin (Pi.single j 1) = ∑ k : Fin B.rank, (b k j) • (a k) := by
    have h1 := bas.sum_repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  have hi := congrFun hcol i
  have hlhs : B.mulVecLin (Pi.single j 1) i = B i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hi
  rw [hi, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

def pairs {E : Type} [Add E] : List E → List E
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x+y) :: pairs xs

lemma pairs_length {E : Type} [Add E] : ∀ xs : List E, (pairs xs).length = (xs.length+1)/2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | x :: y :: xs => by simp only [pairs,List.length_cons,pairs_length xs]; omega

lemma pairs_sum {E : Type} [AddMonoid E] : ∀ xs : List E, (pairs xs).sum = xs.sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by simp [pairs,pairs_sum xs,add_assoc]

lemma pairs_rank {I : Type} [Fintype I] : ∀ (xs : List (Sq I)), (∀ x ∈ xs, x.rank ≤ 1) →
      ∀ x ∈ pairs xs, x.rank ≤ 2
  | [], _, x, h => by simp [pairs] at h
  | [x], h, y, hy => by
    have e : y = x := by simpa [pairs] using hy
    exact e.symm ▸ (h x (by simp)).trans (by decide)
  | x::y::xs,h,z,hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · have hx := h x (by simp); have hy := h y (by simp)
      exact (rank_subadd x y).trans (by omega)
    · exact pairs_rank xs (fun w hw => h w (by simp [hw])) z hz

lemma compress {I : Type} [Fintype I] (B : Sq I) :
    ∃ T : Finset (Sq I), T.card ≤ (B.rank+1)/2 ∧ B ∈ span F (T : Set (Sq I)) ∧ ∀ M ∈ T, M.rank ≤ 2 := by
  classical
  obtain ⟨a,b,hab⟩ := rank_one_decomp B
  let xs := List.ofFn (fun k => vecMulVec (a k) (b k))
  have hs : xs.sum = B := by simpa [xs,List.sum_ofFn] using hab.symm
  have hr : ∀ x ∈ xs, x.rank ≤ 1 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact rank_vecMulVec_le _ _
  let ys := pairs xs
  refine ⟨ys.toFinset,?_,?_,?_⟩
  · apply le_trans (List.toFinset_card_le _)
    simp [ys,pairs_length,xs]
  · rw [← hs,← pairs_sum]
    exact (span F (ys.toFinset : Set (Sq I))).toAddSubmonoid.list_sum_mem (fun x hx => subset_span (by simpa [ys] using hx))
  · exact fun x hx => pairs_rank xs hr x (List.mem_toFinset.mp hx)

lemma compress_bank {I J : Type} [Fintype I] [Fintype J] (B : J → Sq I) :
    ∃ T : Finset (Sq I), T.card ≤ ∑ j, ((B j).rank+1)/2 ∧ (∀ j, B j ∈ span F (T : Set (Sq I))) ∧
      ∀ M ∈ T, M.rank ≤ 2 := by
  choose S hcard hmem hrank using fun j => compress (B j)
  let T := univ.biUnion S
  refine ⟨T,(card_biUnion_le.trans (sum_le_sum (fun j _ => hcard j))),?_,?_⟩
  · exact fun j => span_mono (fun x hx => mem_biUnion.mpr ⟨j,mem_univ _,hx⟩) (hmem j)
  · intro M hm; obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm; exact hrank j M hj
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Submodule Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open scoped BigOperators Classical
noncomputable section
def nl (g : Gate) := (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false,false]) (g.op.eval [false,true])) (xor (g.op.eval [true,false]) (g.op.eval [true,true]))
def dep (n : Nat) (C : Circuit) := C.gates.foldl (fun (ds : List Nat) g =>
  ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nl g).toNat]) (List.replicate n 0)
def fit {J : Type} {n : Nat} (G : J → Fin n → Fin n → Bool) (t : Nat) :=
  ∃ (C : Circuit) (tap : J → Nat), ReadsBack (n+n) C ∧ (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nl ≤ t ∧
  ∀ j, (dep (n+n) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates,tap j⟩

def pad {I : Type} [Fintype I] (A : Sq I) (x y : Fin (Fintype.card I + 1)) : Bool :=
  Fin.cases false (fun i => Fin.cases false (fun j =>
    decide (A ((Fintype.equivFin I).symm i) ((Fintype.equivFin I).symm j) ≠ 0)) y) x

def anchor {n : Nat} (G : Fin (n+1) → Fin (n+1) → Bool) : Sq (Fin (n+1)) := fun i j =>
  (if G i j then 1 else 0) + (if G i 0 then 1 else 0) + (if G 0 j then 1 else 0) + (if G 0 0 then 1 else 0)

def down {I : Type} [Fintype I] : Sq (Fin (Fintype.card I + 1)) →ₗ[F] Sq I where
  toFun B := B.submatrix (Fin.succ ∘ Fintype.equivFin I) (Fin.succ ∘ Fintype.equivFin I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma down_anchor {I : Type} [Fintype I] (A : Sq I) : down (anchor (pad A)) = A := by
  ext i j
  change (anchor (pad A)) ((Fintype.equivFin I i).succ) ((Fintype.equivFin I j).succ) = A i j
  simp [anchor,pad]
  rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (A i j) with h | h <;> simp [h]

lemma circuit_bank_lower {I J : Type} [Fintype I] [Fintype J] (X : J → Sq I) (t : Nat)
    (ht : fit (fun j => pad (X j)) t) :
    ∃ T : Finset (Sq I), T.card ≤ t ∧ (∀ j, X j ∈ span F (T : Set (Sq I))) ∧ ∀ M ∈ T, M.rank ≤ 2 := by
  classical
  let e := Fintype.equivFin J
  let G := fun j => pad (X (e.symm j))
  let n := Fintype.card I + 1
  have hfit : fit G t := by
    obtain ⟨C,w,h₁,h₂,h₃,h₄⟩ := ht
    exact ⟨C,w ∘ e.symm,h₁,h₂,h₃,fun j => h₄ _⟩
  obtain ⟨B,hB,hc⟩ := (PEqualNP.Outside.L_meta_33629_aux.Circ.main_aux n n _ G 0 0 t).1 hfit
  obtain ⟨K,hK,hmem,hr⟩ := compress_bank B
  let T := K.image (down (I := I))
  refine ⟨T,(card_image_le.trans (hK.trans hc)),?_,?_⟩
  · intro j
    have h0 : anchor (G (e j)) ∈ span F (K : Set (Sq (Fin n))) := by
      change (fun a b => _) ∈ _
      rw [show anchor (G (e j)) = _ from hB (e j)]
      exact Submodule.sum_mem _ (fun k _ => smul_mem _ _ (hmem k))
    have hh := Submodule.mem_map_of_mem (f := down (I := I)) h0
    rw [Submodule.map_span] at hh
    have he : G (e j) = pad (X j) := by simp [G]
    rw [he,down_anchor] at hh
    simpa only [T,coe_image] using hh
  · intro M hM
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hM
    exact (A.rank_submatrix_le _ _).trans (hr A hA)

end
end PEqualNP.Outside.L_meta_33629_aux

open PEqualNP.Outside.L_meta_33629_aux Matrix Module Submodule Finset
open scoped BigOperators Classical

namespace PEqualNP.Outside.L_meta_33629_aux

theorem circuitLower :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let F := ZMod 2
∀ (l : ℕ) (d : Fin l → ℕ),
  let I := Σ i : Fin l, Fin (2 * d i)
  let T := Matrix I I F
  let W := Fin l → Fin 2 → F
  ∀ (U V : (i : Fin l) → Matrix (Fin (2 * d i)) (Fin (2 * d i)) F),
    (∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧
      (U i + V i).rank = 2*d i) →
    ∀ (S : Submodule F T) (Q : Submodule F W),
      S = Submodule.span F {A : T | A ∈ S ∧ A.rank ≤ 2} →
      let dimension := fun i : Fin l =>
        Module.finrank F (Submodule.span F {v : Fin 2 → F | ∃ z ∈ Q, z i = v})
      let cost := Module.finrank F S + ∑ i,
        if dimension i = 0 then 0 else if dimension i = 1 then 2*d i else 3*d i
      let K := fun (z : W) =>
        Matrix.blockDiagonal' (fun i => z i 0 • U i + z i 1 • V i)
      let w := Fintype.card (I ⊕ I)
      let coord := Fintype.equivFin (I ⊕ I)
      let table := fun (A : T) (z : W) (x y : Fin (w+1)) =>
        let X := Matrix.fromBlocks A (K z) (K z).transpose (0 : T)
        Fin.cases false (fun i => Fin.cases false (fun j =>
          decide (X (coord.symm i) (coord.symm j) ≠ 0)) y) x
      ∀ t : ℕ,
        (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : T → W → ℕ),
          PEqualNP.MetaComplexity.NestedCover.ReadsBack ((w+1)+(w+1)) C ∧
          (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
          ∀ A ∈ S, ∀ z ∈ Q,
            (depths ((w+1)+(w+1)) C).getD (tap A z) 0 ≤ 1 ∧
            PEqualNP.Represents.Represents (table A z) ⟨C.gates, tap A z⟩) → cost ≤ t := by
  classical
  intro nonlinear depths F' l d I T W U V h S Q hS dimension cost K' w coord table t hc
  let X := fun j : S × Q => fromBlocks j.1.val (pencil U V j.2.val) (pencil U V j.2.val).transpose 0
  have ht : fit (fun j => pad (X j)) t := by
    obtain ⟨C,tap,hb,hg,hc,ha⟩ := hc
    refine ⟨C,fun j => tap j.1 j.2,hb,hg,hc,fun j => ?_⟩
    exact ha j.1 j.1.property j.2 j.2.property
  obtain ⟨D,hd,hM,hr⟩ := circuit_bank_lower X t ht
  let e := D.equivFin
  let H : Fin D.card → Sq (I ⊕ I) := fun j => (e.symm j).val
  have he : Set.range H = (D : Set (Sq (I ⊕ I))) := by
    ext x
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (e.symm j).property,fun hx => ⟨e ⟨x,hx⟩,by simp [H]⟩⟩
  have hb := bank_lower d U V h Q S D.card H (fun j => hr _ (e.symm j).property) (by
    intro A hA z hz
    rw [he]
    exact hM (⟨A,hA⟩,⟨z,hz⟩))
  exact hb.trans hd

end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Submodule Finset
open scoped BigOperators Classical
noncomputable section

lemma rank_top {I : Type} [Fintype I] (A : Sq I) : (topMap I A).rank ≤ A.rank := by
  classical
  let X := (topMap I A).mulVecLin
  have hx (x : I ⊕ I → F) : X x = Sum.elim (A *ᵥ (x ∘ Sum.inl)) 0 := by
    simp [X,topMap,fromBlocks_mulVec]
  let φ : X.range →ₗ[F] A.mulVecLin.range := {
    toFun := fun v => ⟨v.val ∘ Sum.inl,by
      obtain ⟨x,h⟩ := v.property
      exact ⟨x ∘ Sum.inl,funext (fun j => congrFun ((hx x).symm.trans h) (.inl j))⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    intro v u h
    obtain ⟨x,he⟩ := v.property
    obtain ⟨y,he'⟩ := u.property
    apply Subtype.ext
    funext j
    cases j with
    | inl j => exact congrFun (congrArg Subtype.val h) j
    | inr j => exact (congrFun (he.symm.trans (hx x)) (.inr j)).trans (congrFun ((hx y).symm.trans he') (.inr j))
  exact LinearMap.finrank_le_finrank_of_injective hinj

lemma rank_refl {I : Type} [Fintype I] (C : Sq I) : (reflMap I C).rank ≤ 2*C.rank := by
  classical
  let X := (reflMap I C).mulVecLin
  have hx (x : I ⊕ I → F) : X x = Sum.elim (C *ᵥ (x ∘ Sum.inr)) (C.transpose *ᵥ (x ∘ Sum.inl)) := by
    change (fromBlocks (0 : Sq I) C C.transpose (0 : Sq I)) *ᵥ x = _
    simp [fromBlocks_mulVec]
  let φ : X.range →ₗ[F] (C.mulVecLin.range × C.transpose.mulVecLin.range) := {
    toFun := fun v => (⟨v.val ∘ Sum.inl,by
      obtain ⟨x,h⟩ := v.property
      exact ⟨x ∘ Sum.inr,funext (fun j => congrFun ((hx x).symm.trans h) (.inl j))⟩⟩,
      ⟨v.val ∘ Sum.inr,by
      obtain ⟨x,h⟩ := v.property
      exact ⟨x ∘ Sum.inl,funext (fun j => congrFun ((hx x).symm.trans h) (.inr j))⟩⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    intro v u h
    apply Subtype.ext
    funext j
    cases j with
    | inl j => exact congrFun (congrArg (fun x => (x.1 : C.mulVecLin.range).val) h) j
    | inr j => exact congrFun (congrArg (fun x => (x.2 : C.transpose.mulVecLin.range).val) h) j
  have hb := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hb
  change (reflMap I C).rank ≤ C.rank + C.transpose.rank at hb
  simpa only [Matrix.rank_transpose,two_mul] using hb

variable {l : Nat} (n : Fin l → Nat)
def diagMap : Block n →ₗ[F] Sq (Σ i, Fin (n i)) where
  toFun M := blockDiagonal' M
  map_add' := blockDiagonal'_add
  map_smul' := blockDiagonal'_smul

def injectBlock (i : Fin l) : Sq (Fin (n i)) →ₗ[F] Sq (Σ j, Fin (n j)) :=
  (diagMap n).comp (LinearMap.single F (fun j => Sq (Fin (n j))) i)

lemma rank_injectBlock (i : Fin l) (A : Sq (Fin (n i))) : (injectBlock n i A).rank = A.rank := by
  classical
  change (blockDiagonal' (Pi.single (M := fun j => Sq (Fin (n j))) i A)).rank = A.rank
  rw [block_rank_sum,sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

lemma pencil_sum (d : Fin l → Nat) (U V : Block (fun i => 2*d i)) (z : Profile l) :
    pencil U V z = ∑ i, injectBlock (fun j => 2*d j) i (z i 0 • U i + z i 1 • V i) := by
  let n := fun i => 2*d i
  change diagMap n (fun j => z j 0 • U j + z j 1 • V j) = _
  simp only [injectBlock,LinearMap.comp_apply,← map_sum]
  congr 1
  funext i
  rw [Finset.sum_apply,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [LinearMap.single_apply,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Finset Submodule
open scoped BigOperators Classical
noncomputable section

lemma rank_one_cover {I J : Type} [Fintype I] [Fintype J] (M : J → Sq I) :
    ∃ D : Finset (Sq I), D.card ≤ ∑ j, (M j).rank ∧ (∀ j, M j ∈ span F (D : Set (Sq I))) ∧ ∀ A ∈ D, A.rank ≤ 1 := by
  classical
  choose a b h using fun j => rank_one_decomp (M j)
  let U := fun j => univ.image (fun k => vecMulVec (a j k) (b j k))
  let D := univ.biUnion U
  have hs (j) : (U j).card ≤ (M j).rank := by
    simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := univ) (f := fun k => vecMulVec (a j k) (b j k)))
  refine ⟨D,card_biUnion_le.trans (sum_le_sum (fun j _ => hs j)),?_,?_⟩
  · intro j; rw [h j]; apply Submodule.sum_mem
    intro k _
    exact subset_span (mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩)
  · intro A hA
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hA
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact rank_vecMulVec_le _ _

def combine {I : Type} (U V : Sq I) : (Fin 2 → F) →ₗ[F] Sq I where
  toFun p := p 0 • U + p 1 • V
  map_add' a b := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c a := by simp [smul_add,smul_smul]

lemma local_cover {l : Nat} (Q : Submodule F (Profile l)) (i : Fin l) (d : Nat)
   (U V : Sq (Fin (2*d))) (h : U.rank = 2*d ∧ V.rank = 2*d ∧ (U+V).rank = 2*d) :
   ∃ D : Finset (Sq (Fin (2*d))), D.card ≤ (if dim Q i = 0 then 0 else if dim Q i = 1 then 2*d else 3*d) ∧
     (∀ z : Q, combine U V (z.val i) ∈ span F (D : Set (Sq (Fin (2*d))))) ∧ ∀ A ∈ D, A.rank ≤ 1 := by
  classical
  let P := (projection Q i).range
  let c := combine U V
  by_cases hsmall : dim Q i ≤ 1
  · let b := Module.finBasis F P
    let M := fun k => c (b k).val
    obtain ⟨D,hd,hM,hr⟩ := rank_one_cover M
    have hdim : Module.finrank F P = dim Q i := by rw [dim,span_projection]
    refine ⟨D,?_,?_,hr⟩
    · have hb : ∀ k, (M k).rank ≤ 2*d := fun k => by simpa using (M k).rank_le_card_width
      have hh := sum_le_sum (s := univ) (fun k _ => hb k)
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hdim] at hh
      by_cases hz : dim Q i = 0
      · simpa [hz] using hd.trans hh
      · have hz' : dim Q i = 1 := by omega
        simpa [hz'] using hd.trans hh
    · intro z
      let v : P := ⟨z.val i,⟨z,rfl⟩⟩
      have he := congrArg (fun a : P => c a.val) (b.sum_repr v)
      change c v.val ∈ _
      rw [← he]
      simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul]
      exact Submodule.sum_mem _ (fun k _ => smul_mem _ _ (hM k))
  · have h₀ : dim Q i ≠ 0 := by omega
    have h₁ : dim Q i ≠ 1 := by omega
    obtain ⟨C,hC,hU,hV⟩ := (PEqualNP.Outside.L_meta_33629_aux.ThreeBall.solve (2*d) d d d U V h.1 h.2.1 h.2.2).2 (by omega)
    let M : Fin 3 → Sq (Fin (2*d)) := ![C,U+C,V+C]
    obtain ⟨D,hd,hm,hr⟩ := rank_one_cover M
    refine ⟨D,?_,?_,hr⟩
    · simp only [h₀,h₁,ite_false]
      have hs : ∑ j, (M j).rank = C.rank + (U+C).rank + (V+C).rank := by simp [M,Fin.sum_univ_succ,add_assoc]
      rw [hs] at hd
      omega
    · have hc := hm 0; have hu := hm 1; have hv := hm 2
      change C ∈ _ at hc; change U+C ∈ _ at hu; change V+C ∈ _ at hv
      have hu' : U ∈ span F (D : Set _) := by simpa using sub_mem hu hc
      have hv' : V ∈ span F (D : Set _) := by simpa using sub_mem hv hc
      exact fun z => add_mem (smul_mem _ _ hu') (smul_mem _ _ hv')
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Submodule Finset
open scoped BigOperators Classical
noncomputable section
variable {l : Nat}

lemma image_mem_span {E V : Type} [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V] [DecidableEq V]
    (f : E →ₗ[F] V) (D : Finset E) {x : E} (hx : x ∈ span F (D : Set E)) :
    f x ∈ span F ((D.image f : Finset V) : Set V) := by
  simpa only [map_span,coe_image] using (Submodule.mem_map_of_mem (f := f) hx)

set_option maxHeartbeats 1200000 in
theorem bank_upper (d : Fin l → Nat) (U V : Block (fun i => 2*d i))
    (h : ∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧ (U i + V i).rank = 2*d i)
    (Q : Submodule F (Profile l)) (S : Submodule F (Sq (Σ i, Fin (2*d i))))
    (hS : S = span F {A | A ∈ S ∧ A.rank ≤ 2}) :
    ∃ T : Finset (Sq ((Σ i, Fin (2*d i)) ⊕ (Σ i, Fin (2*d i)))),
      T.card ≤ finrank F S + profileCost Q d ∧ (∀ M ∈ T, M.rank ≤ 2) ∧
      ∀ A ∈ S, ∀ z ∈ Q, fromBlocks A (pencil U V z) (pencil U V z).transpose 0 ∈ span F (T : Set _) := by
  classical
  let n := fun i => 2*d i
  let I := Σ i, Fin (n i)
  obtain ⟨E,hE,hEc,hEs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn F {A | A ∈ S ∧ A.rank ≤ 2}
  rw [← hS] at hEc hEs
  choose D hc hspan hr using fun i => local_cover Q i (d i) (U i) (V i) (h i)
  let f := fun i => (reflMap I).comp (injectBlock n i)
  let L := E.image (topMap I)
  let R := univ.biUnion (fun i => (D i).image (f i))
  let T := L ∪ R
  refine ⟨T,?_,?_,?_⟩
  · have hL : L.card ≤ finrank F S := card_image_le.trans hEc.le
    have hR : R.card ≤ profileCost Q d := card_biUnion_le.trans
      (sum_le_sum (fun i _ => card_image_le.trans (hc i)))
    exact (card_union_le L R).trans (Nat.add_le_add hL hR)
  · intro M hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
      exact (rank_top A).trans (hE hA).2
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hi
      have hb := rank_refl (injectBlock n i A)
      rw [rank_injectBlock] at hb
      exact hb.trans (by have := hr i A hA; omega)
  · intro A hA z hz
    have hL : (topMap I) A ∈ span F (T : Set _) := by
      have inc : L ⊆ T := subset_union_left
      have hsmall : topMap I A ∈ span F (L : Set (Sq (I ⊕ I))) := image_mem_span (topMap I) E (hEs.symm ▸ hA)
      exact (Submodule.span_mono (R := F) (Finset.coe_subset.mpr inc)) hsmall
    have hR : (reflMap I) (pencil U V z) ∈ span F (T : Set _) := by
      rw [pencil_sum d U V z,map_sum]
      apply Submodule.sum_mem
      intro i _
      have hi := image_mem_span (f i) (D i) (hspan i ⟨z,hz⟩)
      have inc : (D i).image (f i) ⊆ T := by
        intro M hm
        exact mem_union_right L (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩)
      exact (Submodule.span_mono (R := F) (Finset.coe_subset.mpr inc)) hi
    have he : fromBlocks A (pencil U V z) (pencil U V z).transpose 0 = topMap I A + reflMap I (pencil U V z) := by
      change _ = fromBlocks A 0 0 0 + fromBlocks 0 _ _ 0
      simp [fromBlocks_add]
    rw [he]
    exact add_mem hL hR
end
end PEqualNP.Outside.L_meta_33629_aux

namespace PEqualNP.Outside.L_meta_33629_aux
open Matrix Module Submodule Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open scoped BigOperators Classical
noncomputable section

def rowLift (I : Type) [Fintype I] : Matrix (Fin (Fintype.card I+1)) I F := Matrix.of fun x j =>
  Fin.cases 0 (fun i => if j = (Fintype.equivFin I).symm i then 1 else 0) x

def up {I : Type} [Fintype I] : Sq I →ₗ[F] Sq (Fin (Fintype.card I+1)) where
  toFun M := (rowLift I) * M * (rowLift I).transpose
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' a A := by simp [mul_smul,smul_mul]

lemma up_rank {I : Type} [Fintype I] (A : Sq I) : (up A).rank ≤ A.rank :=
  (rank_mul_le_left ((rowLift I) * A) (rowLift I).transpose).trans (rank_mul_le_right (rowLift I) A)

lemma anchor_up {I : Type} [Fintype I] (A : Sq I) : anchor (pad A) = up A := by
  classical
  ext i j
  change anchor (pad A) i j = ((rowLift I) * A * (rowLift I).transpose) i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  all_goals simp [anchor,pad,Matrix.mul_apply,Matrix.transpose_apply,Function.swap,rowLift,ite_mul,mul_ite]
  exact (show ∀ a : F, (if a = 0 then 0 else 1) = a by decide) _

lemma rank_bounded_sum {I J : Type} [Fintype I] (s : Finset J) (H : J → Sq I) (hr : ∀ i ∈ s, (H i).rank ≤ 2) :
    (∑ i ∈ s, H i).rank ≤ 2*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi]
    have h1 := hr i (mem_insert_self ..)
    have h2 := ih (fun j hj => hr j (mem_insert_of_mem hj))
    exact (rank_subadd _ _).trans (by omega)

lemma circuit_bank_upper {I J : Type} [Fintype I] [Fintype J] (X : J → Sq I) (t : Nat)
    (D : Finset (Sq I)) (hc : D.card ≤ t) (hs : ∀ j, X j ∈ span F (D : Set (Sq I))) (hr : ∀ M ∈ D, M.rank ≤ 2) :
    fit (fun j => pad (X j)) t := by
  classical
  let e := Fintype.equivFin J
  let G := fun j => pad (X (e.symm j))
  let n := Fintype.card I + 1
  let q := Fintype.card J
  have hX (j : Fin q) : ∃ a : D → F, ∑ i, a i • i.val = X (e.symm j) := by
    apply (Submodule.mem_span_range_iff_exists_fun F).1
    rw [show Set.range (fun i : D => i.val) = (D : Set _) from Set.ext (fun x => ⟨fun ⟨i,he⟩ => he ▸ i.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)]
    exact hs _
  choose a ha using hX
  let mask := fun (i : D) (j : Fin q) => a j i
  let fiber := fun (h : Fin q → F) => univ.filter (fun i => mask i = h)
  let B := fun h => ∑ i ∈ fiber h, up i.val
  have hB (j : Fin q) : anchor (G j) = ∑ h : Fin q → F, h j • B h := by
    have he := congrArg (up (I := I)) (ha j)
    rw [map_sum] at he
    simp only [map_smul] at he
    change anchor (pad (X (e.symm j))) = _
    rw [anchor_up,← he]
    symm
    calc
      _ = ∑ h : Fin q → F, ∑ i ∈ fiber h, a j i • up i.val := by
        apply sum_congr rfl; intro h _
        rw [show B h = _ from rfl,Finset.smul_sum]
        apply sum_congr rfl; intro i hi
        have hij := congrFun (mem_filter.mp hi).2 j
        rw [show a j i = h j from hij]
      _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ (mask _)) _
  have hcost (h : Fin q → F) : ((B h).rank+1)/2 ≤ (fiber h).card := by
    have hb := rank_bounded_sum (fiber h) (fun i : D => up i.val) (fun i _ => (up_rank i.val).trans (hr _ i.property))
    change (B h).rank ≤ _ at hb
    omega
  have hsum : ∑ h : Fin q → F, (fiber h).card = D.card := by
    have he := card_eq_sum_card_fiberwise (s := (univ : Finset D)) (t := (univ : Finset (Fin q → F))) (f := mask) (fun _ _ => mem_univ _)
    simpa only [card_univ,Fintype.card_coe] using he.symm
  have hfit : fit G t := (PEqualNP.Outside.L_meta_33629_aux.Circ.main_aux n n q G 0 0 t).2
    ⟨B,hB,(sum_le_sum (fun h _ => hcost h)).trans (hsum.le.trans hc)⟩
  obtain ⟨C,w,h₁,h₂,h₃,h₄⟩ := hfit
  exact ⟨C,w ∘ e,h₁,h₂,h₃,fun j => by simpa [G] using h₄ (e j)⟩
end
end PEqualNP.Outside.L_meta_33629_aux

open PEqualNP.Outside.L_meta_33629_aux Matrix Module Submodule Finset
open scoped BigOperators Classical

theorem PEqualNP.Outside.L_meta_33629 :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let F := ZMod 2
∀ (l : ℕ) (d : Fin l → ℕ),
  let I := Σ i : Fin l, Fin (2 * d i)
  let T := Matrix I I F
  let W := Fin l → Fin 2 → F
  ∀ (U V : (i : Fin l) → Matrix (Fin (2 * d i)) (Fin (2 * d i)) F),
    (∀ i, (U i).rank = 2*d i ∧ (V i).rank = 2*d i ∧
      (U i + V i).rank = 2*d i) →
    ∀ (S : Submodule F T) (Q : Submodule F W),
      S = Submodule.span F {A : T | A ∈ S ∧ A.rank ≤ 2} →
      let dimension := fun i : Fin l =>
        Module.finrank F (Submodule.span F {v : Fin 2 → F | ∃ z ∈ Q, z i = v})
      let cost := Module.finrank F S + ∑ i,
        if dimension i = 0 then 0 else if dimension i = 1 then 2*d i else 3*d i
      let K := fun (z : W) =>
        Matrix.blockDiagonal' (fun i => z i 0 • U i + z i 1 • V i)
      let w := Fintype.card (I ⊕ I)
      let coord := Fintype.equivFin (I ⊕ I)
      let table := fun (A : T) (z : W) (x y : Fin (w+1)) =>
        let X := Matrix.fromBlocks A (K z) (K z).transpose (0 : T)
        Fin.cases false (fun i => Fin.cases false (fun j =>
          decide (X (coord.symm i) (coord.symm j) ≠ 0)) y) x
      ∀ t : ℕ,
        (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : T → W → ℕ),
          PEqualNP.MetaComplexity.NestedCover.ReadsBack ((w+1)+(w+1)) C ∧
          (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
          ∀ A ∈ S, ∀ z ∈ Q,
            (depths ((w+1)+(w+1)) C).getD (tap A z) 0 ≤ 1 ∧
            PEqualNP.Represents.Represents (table A z) ⟨C.gates, tap A z⟩) ↔ cost ≤ t := by
  classical
  intro nonlinear depths F' l d I T W U V h S Q hS dimension cost K' w coord table t
  constructor
  · exact circuitLower l d U V h S Q hS t
  · intro hcost
    let X := fun j : S × Q => fromBlocks j.1.val (pencil U V j.2.val) (pencil U V j.2.val).transpose 0
    obtain ⟨D,hd,hr,hs⟩ := bank_upper d U V h Q S hS
    have ht := circuit_bank_upper X t D (hd.trans hcost) (fun j => hs _ j.1.property _ j.2.property) hr
    obtain ⟨C,out,hb,hg,hc,ha⟩ := ht
    let tap := fun (A : T) (z : W) => if h : A ∈ S ∧ z ∈ Q then out (⟨A,h.1⟩,⟨z,h.2⟩) else 0
    refine ⟨C,tap,hb,hg,hc,?_⟩
    intro A hA z hz
    have he : tap A z = out (⟨A,hA⟩,⟨z,hz⟩) := by simp [tap,hA,hz]
    rw [he]
    exact ha (⟨A,hA⟩,⟨z,hz⟩)
