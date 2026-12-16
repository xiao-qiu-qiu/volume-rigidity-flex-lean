import VRApex
import VRSphere
import VRAlg
import Mathlib.Data.Finset.Sum

/-! Non-rigidity in every neighborhood, with a triangulated sphere of the required size. -/

noncomputable section
namespace VR
open Matrix Finset Topology

variable {V : Type} {d : ℕ}

theorem not_congruent (p q : V → Fin d → ℝ) (i j : V) (h : sq q i j ≠ sq p i j) :
    ¬∃ (R : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ),
      R * Rᵀ = 1 ∧ ∀ v, q v = p v ᵥ* R + b := by
  rintro ⟨R, b, hR, he⟩
  have hsq (a : V → Fin d → ℝ) : sq a i j = (a i - a j) ⬝ᵥ (a i - a j) := by
    simp only [sq, dotProduct, Pi.sub_apply, pow_two]
  apply h
  rw [hsq, hsq, he, he, add_sub_add_right_eq_sub, ← sub_vecMul,
    ← dotProduct_mulVec, mulVec_vecMul, hR, one_mulVec]

private theorem base_count {a b : ℕ} (s : Finset (Fin a ⊕ Fin b)) :
    (s \ univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card = s.toLeft.card := by
  have h : s \ univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b) =
      s.toLeft.disjSum (∅ : Finset (Fin b)) := by
    ext v
    cases v <;> simp
  rw [h, card_disjSum, card_empty, add_zero]

/-- The quantified counterexample to CJT Conjecture 22. The base projection
of a cone face is `toLeft`; the second summand is the full apex simplex. -/
theorem cjt_conjecture_22 (d : ℕ) (hd : 7 ≤ d) :
    let n := (d+1)/2 + 2
    let V := Fin n ⊕ Fin (d-3)
    let D := fun (p : V → Fin d → ℝ) (f : Fin (d-2+1) → V) =>
      Matrix.of fun (i : Fin (d-2)) (t : Fin d) => p (f i.succ) t - p (f 0) t
    ∃ S : Set (Finset (Fin n)),
      (∀ a ∈ S, a.card ≤ 3) ∧ (∀ a ∈ S, ∀ b ⊆ a, b ∈ S) ∧ (∀ i, {i} ∈ S) ∧
      Nonempty (({x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
        ∃ a ∈ S, ∀ i, i ∉ a → x i = 0} : Set (Fin n → ℝ)) ≃ₜ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∃ p : V → Fin d → ℝ, AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2)) ∧
      ∀ p : V → Fin d → ℝ, AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2) →
        ∀ N ∈ 𝓝 p, ∃ q ∈ N,
          (∀ f : Fin (d-2+1) → V, Function.Injective f → (univ.image f).toLeft ∈ S →
            Real.sqrt (D q f * (D q f)ᵀ).det / (Nat.factorial (d-2) : ℝ) =
            Real.sqrt (D p f * (D p f)ᵀ).det / (Nat.factorial (d-2) : ℝ)) ∧
          ¬∃ (R : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ),
            R * Rᵀ = 1 ∧ ∀ v, q v = p v ᵥ* R + b := by
  rw [show d-3 = d-4+1 by omega]
  intro n W D
  obtain ⟨S, hs, hsub, hv, ht⟩ := sphere_exists n (by unfold n; omega)
  refine ⟨S, hs, hsub, hv, ht, exists_algebraicIndependent W d, ?_⟩
  intro p hp N hN
  let z : Fin (d-4+1) → W := Sum.inr
  have hz : Function.Injective z := Sum.inr_injective
  have hg := (vol_pos_of_algebraicIndependent hp hz (show d-4 ≤ d by omega)).ne'
  obtain ⟨q, hq, hvol, i, j, he⟩ := nearby (by omega) (show 0 < d-2 by omega) p z hg N hN
  refine ⟨q, hq, ?_, not_congruent p q _ _ he⟩
  intro f hf hmem
  have h := cone_face z hz f hf (by omega) ((base_count _).trans_le (hs _ hmem))
  exact congrArg (fun t => Real.sqrt t / (Nat.factorial (d-2) : ℝ)) (hvol f h)

end VR
