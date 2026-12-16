import VRComplete
import VRCJT

/-! The octahedral cone as an explicit counterexample to both proposed criteria. -/

namespace VR
open Matrix Finset Module Topology

private theorem complex_closed (a b : Finset (Fin 11)) (ha : a.card ≤ 7 ∧ Allowed a)
    (hb : b ⊆ a) : b.card ≤ 7 ∧ Allowed b := by
  obtain ⟨hc, h56, h78, h9⟩ := ha
  exact ⟨(card_le_card hb).trans hc, fun e => h56 ⟨hb e.1, hb e.2⟩,
    fun e => h78 ⟨hb e.1, hb e.2⟩, fun e => h9 ⟨hb e.1, hb e.2⟩⟩

theorem hall_nearby (p : HallSpace)
    (hp : AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2))
    (N : Set HallSpace) (hN : N ∈ 𝓝 p) :
    ∃ q ∈ N, (∀ i, vol q (faces i) / (Nat.factorial 6 : ℝ)^2 =
      vol p (faces i) / (Nat.factorial 6 : ℝ)^2) ∧
      ¬∃ (R : Matrix (Fin 8) (Fin 8) ℝ) (b : Fin 8 → ℝ),
        R * Rᵀ = 1 ∧ ∀ v, q v = p v ᵥ* R + b := by
  have hg := (vol_pos_of_algebraicIndependent hp apices_injective (by decide)).ne'
  obtain ⟨q, hq, hv, i, j, hne⟩ := nearby (r := 4) (k := 6) (by decide) (by decide)
    p apices hg N hN
  exact ⟨q, hq, fun a => congrArg (· / (Nat.factorial 6 : ℝ)^2)
    (hv (faces a) (faces_apex a)), not_congruent p q _ _ hne⟩

/-- Exact Jacobian ranks and the two Hall conditions. The maximum uses injections
from `Fin m` on both sides and requires full ordinary rank of the chosen edges.
All seven-element sets are represented once by their increasing enumerations. -/
theorem lnpr_conjectures_4_1_and_4_2 :
    let X := {s : Finset (Fin 11) | s.card ≤ 7 ∧ ¬(5 ∈ s ∧ 6 ∈ s) ∧
      ¬(7 ∈ s ∧ 8 ∈ s) ∧ ¬(9 ∈ s ∧ 10 ∈ s)}
    let P := Fin 11 → Fin 8 → ℝ
    let D := fun (p : P) (f : Fin 7 → Fin 11) =>
      Matrix.of fun (i : Fin 6) (t : Fin 8) => p (f i.succ) t - p (f 0) t
    let v := fun (q : P) (f : Fin 7 → Fin 11) =>
      (D q f * (D q f)ᵀ).det / (Nat.factorial 6 : ℝ)^2
    let rV := fun (I : Type) (F : I → Fin 7 → Fin 11) (p : P) =>
      finrank ℝ (LinearMap.range (fderiv ℝ (fun q : P => fun i => v q (F i)) p).toLinearMap)
    let rE := fun (I : Type) (E : I → Fin 2 → Fin 11) (p : P) =>
      finrank ℝ (LinearMap.range (fderiv ℝ (fun q : P =>
        fun i => (∑ t, (q (E i 0) t - q (E i 1) t)^2) / 2) p).toLinearMap)
    (∀ a ∈ X, ∀ b ⊆ a, b ∈ X) ∧ (∀ i, {i} ∈ X) ∧ 8 * 11 - Nat.choose 9 2 = 52 ∧
    ∃ (F : Fin 52 → Fin 7 → Fin 11) (E : Fin 52 → Fin 2 → Fin 11),
      (∀ i, StrictMono (F i)) ∧ (∀ i, StrictMono (E i)) ∧
      Function.Injective (fun i => univ.image (F i)) ∧
      Function.Injective (fun i => univ.image (E i)) ∧
      (∀ s, (∃ i, univ.image (F i) = s) ↔ s.card = 7 ∧ s ∈ X) ∧
      (∀ s, (∃ i, univ.image (E i) = s) ↔ s.card = 2 ∧ s ∈ X) ∧
      (∃ σ : Equiv.Perm (Fin 52), ∀ i, univ.image (E (σ i)) ⊆ univ.image (F i)) ∧
      (∀ p, rE (Fin 52) E p ≤ 52 ∧ rV (Fin 52) F p ≤ 47) ∧
      (let U := {p | rE (Fin 52) E p = 52 ∧ rV (Fin 52) F p = 47}
       IsOpen U ∧ Dense U) ∧
      (∃ p : P, AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2)) ∧
      ∀ p : P, AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2) →
        rE (Fin 52) E p = 52 ∧ rV (Fin 52) F p = 47 ∧
        rV {f : Fin 7 → Fin 11 // StrictMono f} Subtype.val p = 52 ∧
        IsGreatest {m : ℕ | ∃ a b : Fin m ↪ Fin 52,
          (∀ i, univ.image (E (b i)) ⊆ univ.image (F (a i))) ∧
          rE (Fin m) (fun i => E (b i)) p = m} 52 ∧
        (∀ S : Finset (Fin 52),
          let J := {j : Fin 52 // ∃ a ∈ S, univ.image (E j) ⊆ univ.image (F a)}
          S.card ≤ rE J (fun i => E i.val) p) ∧
        ∀ N ∈ 𝓝 p, ∃ q ∈ N, (∀ i, v q (F i) = v p (F i)) ∧
          ¬∃ (R : Matrix (Fin 8) (Fin 8) ℝ) (b : Fin 8 → ℝ),
            R * Rᵀ = 1 ∧ ∀ w, q w = p w ᵥ* R + b := by
  intro X P D v rV rE
  refine ⟨fun a ha b hb => complex_closed a b ha hb, ?_, by decide, faces, edges,
    faces_strictMono, edges_strictMono, faceSet_injective, edgeSet_injective,
    ?_, ?_, ⟨perm, perm_spec⟩, upper_bounds, maximal_open_dense,
    exists_algebraicIndependent (Fin 11) 8, ?_⟩
  · change ∀ i : Fin 11, ({i} : Finset _).card ≤ 7 ∧ Allowed {i}
    decide +kernel
  · intro s
    exact (exists_face_iff s).trans (and_congr_right fun h =>
      ⟨fun a => ⟨h.le, a⟩, fun a => a.2⟩)
  · intro s
    exact (exists_edge_iff s).trans (and_congr_right fun h =>
      ⟨fun a => ⟨h.le.trans (by decide), a⟩, fun a => a.2⟩)
  · intro p hp
    have hm := generic_maximal p hp
    have he := (ordinary_eq (Fin 52) edges p).symm.trans hm.1
    exact ⟨hm.1, hm.2, complete_rank p hp, matched_rank p hm, hall_subset p he,
      hall_nearby p hp⟩

end VR
