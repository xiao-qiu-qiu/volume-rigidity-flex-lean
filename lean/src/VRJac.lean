import VRBasic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Jacobians of the Gram determinant and squared distance measurements. -/

noncomputable section
namespace VR

open Matrix

variable {d k : ℕ}

/- Work with the rows as a Pi type, equipped with its usual sup norm. -/
private def detRows (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ where
  toMultilinearMap := detRowAlternating.toMultilinearMap
  cont := by
    change Continuous fun x : Fin k → Fin k → ℝ => (Matrix.of x).det
    exact (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det

/-- Differentiate one row at a time. Cramer's formula needs no invertibility. -/
private theorem detRows_deriv (A B : Matrix (Fin k) (Fin k) ℝ) :
    (detRows k).linearDeriv A B = (A.adjugate * B).trace := by
  refine ((detRows k).linearDeriv_apply A B).trans ?_
  rw [trace_mul_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (A.updateRow i (B i)).det = (B * A.adjugate) i i
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp only [mulVec, dotProduct, transpose_apply, Matrix.mul_apply, mul_comm]

private theorem detRows_gram (D H : Matrix (Fin k) (Fin d) ℝ) :
    (detRows k).linearDeriv (D * Dᵀ) (D * Hᵀ + H * Dᵀ) =
      2 * (((D * Dᵀ).adjugate * D) * Hᵀ).trace := by
  let A := (D * Dᵀ).adjugate
  have symm : Aᵀ = A := (isSymm_mul_transpose_self D).adjugate.eq
  have swap : (A * (H * Dᵀ)).trace = (A * (D * Hᵀ)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, symm,
      trace_mul_comm]
  rw [detRows_deriv, Matrix.mul_add, trace_add, swap, two_mul, Matrix.mul_assoc]

variable {V : Type} [Fintype V]

private def delta (a b : V) (t : Fin d) : (V → Fin d → ℝ) →L[ℝ] ℝ :=
  let atVertex (v : V) : (V → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := .proj v
  (ContinuousLinearMap.proj t : (Fin d → ℝ) →L[ℝ] ℝ).comp (atVertex a - atVertex b)

/- A single Gram entry, including the diagonal case used by `sq`. -/
private def pairDeriv (p : V → Fin d → ℝ) (a b c e : V) : (V → Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ t, ((p a t - p b t) • delta c e t + (p c t - p e t) • delta a b t)

private theorem hasFDerivAt_pair (p : V → Fin d → ℝ) (a b c e : V) :
    HasFDerivAt (fun q : V → Fin d → ℝ => ∑ t, (q a t - q b t) * (q c t - q e t))
      (pairDeriv p a b c e) p := by
  apply HasFDerivAt.fun_sum
  intro t _
  exact (delta a b t).hasFDerivAt.fun_mul (delta c e t).hasFDerivAt

private def gramDeriv (p : V → Fin d → ℝ) (f : Fin (k+1) → V) :
    (V → Fin d → ℝ) →L[ℝ] (Fin k → Fin k → ℝ) :=
  .pi fun i => .pi fun j => pairDeriv p (f i.succ) (f 0) (f j.succ) (f 0)

omit [Fintype V] in
private theorem gramDeriv_apply (p h : V → Fin d → ℝ) (f : Fin (k+1) → V) :
    Matrix.of (gramDeriv p f h) = diff p f * (diff h f)ᵀ + diff h f * (diff p f)ᵀ := by
  ext i j
  simp only [of_apply, gramDeriv, ContinuousLinearMap.pi_apply, pairDeriv,
    sum_apply, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (diff h f i t)]
  rfl

private theorem hasFDerivAt_vol (p : V → Fin d → ℝ) (f : Fin (k+1) → V) :
    HasFDerivAt (fun q : V → Fin d → ℝ => vol q f)
      (((detRows k).linearDeriv (diff p f * (diff p f)ᵀ)).comp (gramDeriv p f)) p := by
  have gram : HasFDerivAt (fun q : V → Fin d → ℝ => fun i j => (diff q f * (diff q f)ᵀ) i j)
      (gramDeriv p f) p :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j =>
      hasFDerivAt_pair p (f i.succ) (f 0) (f j.succ) (f 0)
  exact ((detRows k).hasFDerivAt _).comp p gram

theorem differentiable_vol (f : Fin (k+1) → V) :
    Differentiable ℝ (fun q : V → Fin d → ℝ => vol q f) :=
  fun p => (hasFDerivAt_vol p f).differentiableAt

theorem differentiable_sq (a b : V) :
    Differentiable ℝ (fun q : V → Fin d → ℝ => sq q a b) := by
  intro p
  simp only [sq, pow_two]
  exact (hasFDerivAt_pair p a b a b).differentiableAt

variable [DecidableEq V]

private theorem incidence_sum (a b : V) (u : Fin d → ℝ) (h : V → Fin d → ℝ) :
    (∑ x : V × Fin d, ((if a = x.1 then (1 : ℝ) else 0) -
      (if b = x.1 then (1 : ℝ) else 0)) * u x.2 * h x.1 x.2) =
      ∑ t, u t * (h a t - h b t) := by
  rw [Fintype.sum_prod_type_right]
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

/-- The actual derivative is twice the row in `VRBasic`, even at singular configurations. -/
theorem fderiv_vol_apply (p h : V → Fin d → ℝ) (f : Fin (k+1) → V) :
    fderiv ℝ (fun q : V → Fin d → ℝ => vol q f) p h =
      2 * dotProduct (faceRow p f) (Function.uncurry h) := by
  rw [(hasFDerivAt_vol p f).fderiv, ContinuousLinearMap.comp_apply]
  change (detRows k).linearDeriv (diff p f * (diff p f)ᵀ) (Matrix.of (gramDeriv p f h)) = _
  rw [gramDeriv_apply, detRows_gram]
  congr 1
  simp only [dotProduct, faceRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply]
  exact (incidence_sum (f i.succ) (f 0) (((diff p f * (diff p f)ᵀ).adjugate * diff p f) i) h).symm

theorem fderiv_sq_apply (p h : V → Fin d → ℝ) (e : Fin 2 → V) :
    fderiv ℝ (fun q : V → Fin d → ℝ => sq q (e 0) (e 1)) p h =
      2 * dotProduct (edgeRow p e) (Function.uncurry h) := by
  simp only [sq, pow_two]
  rw [(hasFDerivAt_pair p (e 0) (e 1) (e 0) (e 1)).fderiv]
  have edge : dotProduct (edgeRow p e) (Function.uncurry h) =
      ∑ t, (p (e 0) t - p (e 1) t) * (h (e 0) t - h (e 1) t) :=
    incidence_sum (e 0) (e 1) (fun t => p (e 0) t - p (e 1) t) h
  rw [edge, two_mul, ← Finset.sum_add_distrib]
  simp only [pairDeriv, sum_apply, add_apply, smul_apply, smul_eq_mul]
  rfl

variable {I : Type}

/- Only the column index is finite. Uncurrying the perturbation identifies the range
of the derivative with that of the matrix scaled by two. -/
omit [DecidableEq V] in
private theorem rank_of_rows (p : V → Fin d → ℝ) (g : I → (V → Fin d → ℝ) → ℝ)
    (rows : I → V × Fin d → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) p)
    (hd : ∀ i h, fderiv ℝ (g i) p h = 2 * dotProduct (rows i) (Function.uncurry h)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun q i => g i q) p).toLinearMap) =
      (Matrix.of rows).rank := by
  let J := fderiv ℝ (fun q i => g i q) p
  let M := (2 : ℝ) • Matrix.of rows
  have apply_J (h : V → Fin d → ℝ) : J h = M.mulVecLin (Function.uncurry h) := by
    funext i
    dsimp only [J, M]
    rw [fderiv_pi hg, ContinuousLinearMap.pi_apply, hd, mulVecLin_apply, smul_mulVec]
    rfl
  have hr : LinearMap.range J.toLinearMap = LinearMap.range M.mulVecLin := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨Function.uncurry h, (apply_J h).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨Function.curry v, apply_J (Function.curry v)⟩
  change Module.finrank ℝ (LinearMap.range J.toLinearMap) = _
  rw [hr]
  exact rank_smul_of_mem_nonZeroDivisors (c := (2 : ℝ)) _
    (mem_nonZeroDivisors_iff_ne_zero.mpr two_ne_zero)

/-- Rank of the volume measurement differential for any indexed family of faces. -/
theorem face_rank (p : V → Fin d → ℝ) (f : I → Fin (k+1) → V) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : V → Fin d → ℝ => fun i => vol q (f i)) p).toLinearMap) =
      (Matrix.of fun i => faceRow p (f i)).rank :=
  rank_of_rows p (fun i q => vol q (f i)) _ (fun i => differentiable_vol (f i) p)
    (fun i h => fderiv_vol_apply p h (f i))

/-- Rank of the squared distance differential for any indexed family of edges. -/
theorem edge_rank (p : V → Fin d → ℝ) (e : I → Fin 2 → V) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : V → Fin d → ℝ => fun i => sq q (e i 0) (e i 1)) p).toLinearMap) =
      (Matrix.of fun i => edgeRow p (e i)).rank :=
  rank_of_rows p (fun i q => sq q (e i 0) (e i 1)) _
    (fun i => differentiable_sq (e i 0) (e i 1) p) (fun i h => fderiv_sq_apply p h (e i))

end VR
