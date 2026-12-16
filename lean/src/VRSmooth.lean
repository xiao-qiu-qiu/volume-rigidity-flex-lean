import VRBasic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Smoothness of the matrix operations used by the two metric charts. -/

noncomputable section
namespace VR
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

variable {a b n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

theorem smooth_matrix {F : E → Matrix (Fin a) (Fin b) ℝ} :
    ContDiffAt ℝ ∞ F x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => F y i j) x := by
  change ContDiffAt ℝ ∞ (fun y i j => F y i j) x ↔ _
  simp only [contDiffAt_pi]

theorem smooth_det {F : E → Matrix (Fin n) (Fin n) ℝ}
    (h : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ (fun y => (F y).det) x := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => smooth_matrix.mp h (σ i) i

theorem smooth_inverse {F : E → Matrix (Fin n) (Fin n) ℝ}
    (h : ContDiffAt ℝ ∞ F x) (hu : (F x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (F y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have ha : ContDiffAt ℝ ∞ (fun y => (F y).adjugate) x := by
    apply smooth_matrix.mpr
    intro i j
    simp only [adjugate_apply]
    apply smooth_det
    apply smooth_matrix.mpr
    intro u v
    by_cases e : u = j
    · subst u
      simp only [updateRow_self]
      exact contDiffAt_const
    · simp only [updateRow_ne e]
      exact smooth_matrix.mp h u v
  exact ((smooth_det h).inv hu).smul ha

end VR
