import VRBasic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! A bordered determinant for all cone faces, including singular simplices. -/

noncomputable section
namespace VR
open Matrix

variable {d k r : ℕ}

private theorem border (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (C : Matrix (Fin k) (Fin d) ℝ) :
    (fromBlocks (1 + B * A + Aᵀ * C) Aᵀ (-A) (0 : Matrix (Fin k) (Fin k) ℝ)).det =
      (A * Aᵀ).det := by
  have h :
      fromBlocks (1 + B * A + Aᵀ * C) Aᵀ (-A) (0 : Matrix (Fin k) (Fin k) ℝ) =
      fromBlocks 1 (-B) 0 1 * fromBlocks 1 Aᵀ (-A) 0 * fromBlocks 1 0 C 1 := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_fromBlocks_one₁₁]
  simp

theorem shear_det (A : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hu : IsUnit Q.det)
    (hs : ∃ B C, Q = 1 + B * A + Aᵀ * C) :
    Q.det * (A * Q⁻¹ * Aᵀ).det = (A * Aᵀ).det := by
  obtain ⟨B, C, he⟩ := hs
  have h : (fromBlocks Q Aᵀ (-A) (0 : Matrix (Fin k) (Fin k) ℝ)).det =
      (A * Aᵀ).det := by rw [he, border]
  let _ := invertibleOfIsUnitDet Q hu
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul, zero_sub,
    neg_neg] at h
  exact h

def shift {V : Type} (p : V → Fin d → ℝ) (z : Fin (r+1) → V) (b : V) :
    Matrix (Fin (r+1)) (Fin d) ℝ :=
  .of fun i t => p (z i) t - p b t

def tailMat (H : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  H.submatrix Fin.succ Fin.succ

variable {V : Type}

theorem shift_invariant (p : V → Fin d → ℝ) (z : Fin (r+1) → V) (b : V)
    (H : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hs : Hᵀ = H) (hz : ∀ i, ∑ j, H i j = 0) :
    (shift p z b)ᵀ * H * shift p z b =
      (diff p z)ᵀ * tailMat H * diff p z := by
  let P := shift p z (z 0)
  let T := Matrix.replicateRow (Fin (r+1)) (p (z 0) - p b)
  have he : shift p z b = P + T := by
    ext i j
    simp [P, T, shift]
  have ht : H * T = 0 := by
    ext i j
    simp [T, Matrix.mul_apply, ← Finset.sum_mul, hz]
  have hu : Tᵀ * H = 0 := by
    simpa [hs] using congrArg Matrix.transpose ht
  rw [he, transpose_add, Matrix.add_mul, hu, add_zero, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.mul_assoc, ht, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, P, shift, diff, tailMat, Function.swap]

private theorem select_row (p : V → Fin d → ℝ) (f : Fin (k+1) → V)
    (a : Fin (k+1)) :
    ∃ u : Fin k → ℝ, ∀ t, (∑ j, u j * diff p f j t) = p (f a) t - p (f 0) t := by
  cases a using Fin.cases with
  | zero => exact ⟨0, by simp⟩
  | succ i =>
    refine ⟨fun j => if i = j then 1 else 0, ?_⟩
    simp [ite_mul, diff]

private theorem split_rows (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (f : Fin (k+1) → V) (l : Fin (r+1))
    (hf : ∀ i, i ≠ l → ∃ j, f j = z i) :
    ∃ (L : Matrix (Fin (r+1)) (Fin k) ℝ) (E : Matrix (Fin (r+1)) (Fin d) ℝ),
      shift p z (f 0) = L * diff p f + E ∧ ∀ i, i ≠ l → ∀ j, E i j = 0 := by
  have h (i : Fin (r+1)) :
      ∃ u : Fin k → ℝ, i ≠ l → ∀ t, (∑ j, u j * diff p f j t) = shift p z (f 0) i t := by
    by_cases hi : i = l
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨j, hj⟩ := hf i hi
    obtain ⟨u, hu⟩ := select_row p f j
    exact ⟨u, fun _ t => by rw [hu, hj]; rfl⟩
  choose u hu using h
  refine ⟨.of u, shift p z (f 0) - Matrix.of u * diff p f, by abel, ?_⟩
  intro i hi j
  simp [Matrix.mul_apply, hu i hi]

theorem cone_shear (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (f : Fin (k+1) → V) (l : Fin (r+1))
    (hf : ∀ i, i ≠ l → ∃ j, f j = z i)
    (H : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hs : Hᵀ = H) (hd : ∀ i, H i i = 0) (hz : ∀ i, ∑ j, H i j = 0) :
    ∃ B C, 1 + (diff p z)ᵀ * tailMat H * diff p z =
      1 + B * diff p f + (diff p f)ᵀ * C := by
  obtain ⟨L, E, he, hl⟩ := split_rows p z f l hf
  have hE : Eᵀ * H * E = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_apply, Finset.sum_eq_single l]
      · simp [hd]
      · intro b _ hb
        simp [hl b hb]
      · simp
    · intro b _ hb
      simp [hl b hb]
    · simp
  rw [← shift_invariant p z (f 0) H hs hz, he]
  refine ⟨Eᵀ * H * L, Lᵀ * H * (L * diff p f + E), ?_⟩
  rw [transpose_add, transpose_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add (Eᵀ * H),
    hE, add_zero]
  simp only [Matrix.mul_assoc]
  abel

end VR
