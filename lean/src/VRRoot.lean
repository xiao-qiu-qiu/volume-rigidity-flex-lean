import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! Local smooth factorization of symmetric matrices near the identity. -/

namespace VR

open Filter Matrix Topology
open scoped ContDiff Matrix.Norms.Elementwise

/-- A smooth choice of factors on a neighborhood of the identity. -/
theorem local_root_eventually (d : ℕ) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ, R 1 = 1 ∧
      ∀ᶠ M in 𝓝 (1 : Matrix (Fin d) (Fin d) ℝ),
        ContDiffAt ℝ ∞ R M ∧ (Mᵀ = M → R M * (R M)ᵀ = M) := by
  let A := Matrix (Fin d) (Fin d) ℝ
  let square : A → A := fun X => X * X
  have h1 : square 1 = 1 := one_mul _
  -- Finite dimensionality makes multiplication continuous for the entrywise norm.
  let mul := (LinearMap.mul ℝ A).toContinuousBilinearMap
  have hs : ContDiffAt ℝ ω square 1 :=
    (mul.contDiff.clm_apply contDiff_id).contDiffAt
  let double : A ≃L[ℝ] A := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hd : HasFDerivAt square (double : A →L[ℝ] A) 1 := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) (1 : A)
    convert! mul.hasFDerivAt_of_bilinear hi hi using 1
    apply ContinuousLinearMap.ext
    intro X
    change (2 : ℝ) • X = 1 * X + X * 1
    rw [two_smul, one_mul, mul_one]
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let R := hs.localInverse hd hn
  have hR1 : R 1 = 1 := by
    simpa only [h1] using hs.localInverse_apply_image hd hn
  have hR : ContDiffAt ℝ ω R 1 := h1 ▸ hs.to_localInverse hd hn
  have hstrict := hs.hasStrictFDerivAt hd hn
  have hright : ∀ᶠ M in 𝓝 (1 : A), R M * R M = M := by
    rw [← h1]
    exact hstrict.eventually_right_inverse
  have hleft : ∀ᶠ X in 𝓝 (1 : A), R (X * X) = X := hstrict.eventually_left_inverse
  -- The transpose stays in the neighborhood where squaring has a left inverse.
  have ht : Continuous (fun X : A => Xᵀ) := continuous_id.matrix_transpose
  have hRt : Tendsto (fun M => (R M)ᵀ) (𝓝 (1 : A)) (𝓝 1) :=
    (ht.tendsto' (R 1) 1 (by simp [hR1])).comp hR.continuousAt
  refine ⟨R, hR1, ?_⟩
  refine ((hR.eventually (by simp)).and (hright.and (hRt.eventually hleft))).mono ?_
  rintro M ⟨hdiff, hsq, hinv⟩
  refine ⟨hdiff.of_le le_top, fun hsym => ?_⟩
  rw [← transpose_mul, hsq, hsym] at hinv
  rw [← hinv, hsq]

end VR
