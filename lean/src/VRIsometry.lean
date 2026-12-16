import VRAlg
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Infinitesimal Euclidean motions in the kernel of the face measurement matrix. -/

noncomputable section
namespace VR

open Matrix Module

variable {V I : Type} {d k : ℕ}

private abbrev StrictPairs (d : ℕ) := {x : Fin d × Fin d // x.1 < x.2}
private abbrev Motion (d : ℕ) := (Fin d → ℝ) × (StrictPairs d → ℝ)

private theorem motion_finrank (d : ℕ) : finrank ℝ (Motion d) = d + d.choose 2 := by
  unfold Motion StrictPairs
  rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The strictly upper triangular entries determine the infinitesimal rotation. -/
private def rotation (d : ℕ) :
    (StrictPairs d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun u := .of fun i j =>
    (if h : i < j then u ⟨(i, j), h⟩ else 0) - (if h : j < i then u ⟨(j, i), h⟩ else 0)
  map_add' u v := by
    ext i j
    simp only [of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp [add_sub_add_comm, add_comm]
  map_smul' c u := by
    ext i j
    simp only [of_apply, Pi.smul_apply, RingHom.id_apply, Matrix.smul_apply]
    split_ifs <;> simp [mul_sub]

private theorem rotation_skew (u : StrictPairs d → ℝ) : (rotation d u)ᵀ = -rotation d u := by
  ext i j
  simp [rotation]

private def velocity (p : V → Fin d → ℝ) : Motion d →ₗ[ℝ] (V × Fin d → ℝ) where
  toFun x y := x.1 y.2 + (Matrix.of p * rotation d x.2) y.1 y.2
  map_add' x y := by
    funext v
    simp [Matrix.mul_add, add_add_add_comm]
  map_smul' c x := by
    funext v
    simp [Matrix.mul_smul, mul_add]

private theorem diff_velocity (p : V → Fin d → ℝ) (x : Motion d) (z : Fin (k + 1) → V) :
    diff (Function.curry (velocity p x)) z = diff p z * rotation d x.2 := by
  ext i j
  simp [diff, Function.curry, velocity, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]

private theorem velocity_injective (p : V → Fin d → ℝ) (z : Fin (d + 1) → V)
    (hz : (diff p z).det ≠ 0) : Function.Injective (velocity p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := diff_velocity p x z
  rw [hx] at h
  have hrot : rotation d x.2 = 0 := by
    rw [← Matrix.nonsing_inv_mul_cancel_left (diff p z) (rotation d x.2)
      (isUnit_iff_ne_zero.mpr hz), ← h]
    have hzero : diff (Function.curry (0 : V × Fin d → ℝ)) z = 0 := by
      ext i j
      simp [diff, Function.curry]
    rw [hzero, Matrix.mul_zero]
  apply Prod.ext
  · funext j
    simpa [velocity, hrot] using congrFun hx (z 0, j)
  · funext y
    obtain ⟨⟨i, j⟩, hij⟩ := y
    change i < j at hij
    simpa [rotation, hij, hij.not_gt] using congrArg (fun M => M i j) hrot

private theorem face_dot_trace [Fintype V] [DecidableEq V]
    (p h : V → Fin d → ℝ) (z : Fin (k + 1) → V) :
    dotProduct (faceRow p z) (Function.uncurry h) =
      (((diff p z * (diff p z)ᵀ).adjugate * diff p z) * (diff h z)ᵀ).trace := by
  simp only [dotProduct, faceRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp [diff, Function.uncurry, sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

/-- Pairing the symmetric `Dᵀ adj(D Dᵀ) D` with a skew matrix gives zero. -/
private theorem trace_rotation (D : Matrix (Fin k) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = -A) :
    (((D * Dᵀ).adjugate * D) * (D * A)ᵀ).trace = 0 := by
  let S := Dᵀ * ((D * Dᵀ).adjugate * D)
  have hS : Sᵀ = S := by
    unfold S
    rw [transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_mul_transpose_self D).adjugate.eq, Matrix.mul_assoc]
  have h := trace_transpose_mul S A
  rw [hS, hA, Matrix.mul_neg, trace_neg] at h
  rw [transpose_mul, trace_mul_cycle', ← Matrix.mul_assoc, hA, Matrix.mul_neg, trace_neg]
  exact neg_eq_zero.mpr (eq_zero_of_neg_eq h)

private theorem velocity_range_le_ker [Fintype V] [DecidableEq V]
    (p : V → Fin d → ℝ) (f : I → Fin (k + 1) → V) :
    LinearMap.range (velocity p) ≤
      LinearMap.ker (Matrix.of fun i => faceRow p (f i)).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  change dotProduct (faceRow p (f i)) (Function.uncurry (Function.curry (velocity p x))) = 0
  rw [face_dot_trace, diff_velocity]
  exact trace_rotation _ _ (rotation_skew _)

private theorem rank_add_motion_le [Fintype V] [DecidableEq V] (p : V → Fin d → ℝ)
    (hp : AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2))
    (z : Fin (d + 1) → V) (hinj : Function.Injective z) (f : I → Fin (k + 1) → V) :
    (Matrix.of fun i => faceRow p (f i)).rank + (d + d.choose 2) ≤ Fintype.card V * d := by
  have hz : (diff p z).det ≠ 0 := by
    have h := (vol_pos_of_algebraicIndependent hp hinj le_rfl).ne'
    rw [det_mul, det_transpose] at h
    exact left_ne_zero_of_mul h
  have hk := Submodule.finrank_mono (velocity_range_le_ker p f)
  rw [LinearMap.finrank_range_of_inj (velocity_injective p z hz), motion_finrank] at hk
  have h := (Matrix.of fun i => faceRow p (f i)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin] at h
  exact (Nat.add_le_add le_rfl hk).trans_eq h

/-- The complete family, and every subfamily, loses at least the 36 rigid motions. -/
theorem complete_upper {I : Type} [Fintype I] (p : Fin 11 → Fin 8 → ℝ)
    (hp : AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2))
    (f : I → Fin 7 → Fin 11) :
    (Matrix.of fun i => faceRow p (f i)).rank ≤ 52 := by
  have h := rank_add_motion_le (k := 6) p hp (Fin.castLE (by decide))
    (Fin.castLE_injective _) f
  rw [Fintype.card_fin, Nat.choose_two_right] at h
  omega

end VR
