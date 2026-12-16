import VRParameter
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-! Dual perturbation and exact recovery from the labelled apex Gram matrix. -/

noncomputable section
namespace VR
open Matrix

variable {V : Type} {r d k : ℕ}

def move (p : V → Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) : V → Fin d → ℝ :=
  fun v => p v ᵥ* R

@[simp] theorem move_one (p : V → Fin d → ℝ) : move p 1 = p :=
  funext fun i => vecMul_one (p i)

theorem move_diff (p : V → Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin (k+1) → V) : diff (move p R) f = diff p f * R := by
  ext i j
  simp [diff, move, Matrix.mul_apply, vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]

def gram (p : V → Fin d → ℝ) (z : Fin (r+1) → V) := diff p z * (diff p z)ᵀ

theorem move_gram (p : V → Fin d → ℝ) (R Q : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (hR : R * Rᵀ = c • Q⁻¹) (f : Fin (k+1) → V) :
    gram (move p R) f = c • (diff p f * Q⁻¹ * (diff p f)ᵀ) := by
  unfold gram
  rw [move_diff, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (diff p f), hR,
    Matrix.mul_smul, Matrix.smul_mul]

def dual (D : Matrix (Fin r) (Fin d) ℝ) (T : Matrix (Fin r) (Fin r) ℝ) :=
  1 + Dᵀ * T * D

theorem move_vol (hr : 3 ≤ r) (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (x : Params r) (R : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (hu : IsUnit (dual (diff p z) (block hr x)).det)
    (hc : c^k = (dual (diff p z) (block hr x)).det)
    (hR : R * Rᵀ = c • (dual (diff p z) (block hr x))⁻¹)
    (f : Fin (k+1) → V) (hf : ∃ l, ∀ i, i ≠ l → ∃ j, f j = z i) :
    vol (move p R) f = vol p f := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨hs, hd, hz⟩ := perturb_properties hr x
  change (gram (move p R) f).det = _
  rw [move_gram p _ _ c hR, det_smul, Fintype.card_fin, hc]
  exact shear_det (diff p f) _ hu (cone_shear p z f l hl _ hs hd hz)

theorem dual_gram (D : Matrix (Fin r) (Fin d) ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (hG : IsUnit (D * Dᵀ).det) (hQ : IsUnit (dual D T).det) (c : ℝ) (hc : c ≠ 0) :
    (c • (D * (dual D T)⁻¹ * Dᵀ))⁻¹ = c⁻¹ • ((D * Dᵀ)⁻¹ + T) := by
  have e : ((D * Dᵀ)⁻¹ + T) * D = (D * Dᵀ)⁻¹ * D * dual D T := by
    rw [dual, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ D Dᵀ, nonsing_inv_mul _ hG, Matrix.one_mul, Matrix.add_mul]
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, mul_nonsing_inv_cancel_right _ _ hQ, Matrix.mul_assoc,
    nonsing_inv_mul _ hG]

/-- The diagonal entry fixes the scalar normalization of the inverse metric. -/
def readback (G : Matrix (Fin r) (Fin r) ℝ) (i : Fin r)
    (M : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (G⁻¹ i i / M⁻¹ i i) • M⁻¹ - G⁻¹

theorem diagonal_ne (D : Matrix (Fin r) (Fin d) ℝ) (h : (D * Dᵀ).det ≠ 0)
    (i : Fin r) : (D * Dᵀ)⁻¹ i i ≠ 0 := by
  have hs : (D * Dᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose D
  exact ((hs.posDef_iff_det_ne_zero.mpr h).inv.diag_pos (i := i)).ne'

theorem move_readback (hr : 3 ≤ r) (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (hg : (gram p z).det ≠ 0) (a : Fin r)
    (x : Params r) (R : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (hc : c ≠ 0)
    (hu : IsUnit (dual (diff p z) (block hr x)).det)
    (hR : R * Rᵀ = c • (dual (diff p z) (block hr x))⁻¹) :
    readback (gram p z) a (gram (move p R) z) = block hr x := by
  have hn : (gram p z)⁻¹ a a ≠ 0 := diagonal_ne _ hg a
  have hd : block hr x a a = 0 := (perturb_properties hr x).2.1 a.succ
  have h : (gram (move p R) z)⁻¹ = c⁻¹ • ((gram p z)⁻¹ + block hr x) := by
    rw [move_gram p _ _ c hR]
    exact dual_gram _ _ (isUnit_iff_ne_zero.mpr hg) hu c hc
  unfold readback
  rw [h]
  have he : (gram p z)⁻¹ a a / (c⁻¹ • ((gram p z)⁻¹ + block hr x)) a a = c := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, hd, add_zero]
    field_simp
  rw [he, smul_inv_smul₀ hc, add_sub_cancel_left]

theorem gram_polar (p : V → Fin d → ℝ) (z : Fin (r+1) → V) (i j : Fin r) :
    gram p z i j =
      (sq p (z i.succ) (z 0) + sq p (z j.succ) (z 0) - sq p (z i.succ) (z j.succ)) / 2 := by
  simp only [gram, Matrix.mul_apply, transpose_apply, diff, of_apply, sq,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

end VR
