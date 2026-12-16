import VRBasic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Algebraically independent placements and maximal ranks of measurement matrices. -/

noncomputable section
namespace VR

open Matrix MvPolynomial

open Cardinal in
/-- A finite coordinate set embeds into any transcendence basis of the reals. -/
theorem exists_algebraicIndependent (V : Type) [Finite V] (d : ℕ) :
    ∃ p : V → Fin d → ℝ, AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2) := by
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hι : ℵ₀ < #ι := by
    by_contra! h
    let K := Algebra.adjoin ℚ (Set.range b)
    have hK : #K ≤ ℵ₀ := by
      rw [← mk_congr hb.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 h) le_rfl)
    have : Algebra.IsAlgebraic K ℝ := hb.isAlgebraic
    exact (aleph0_lt_mk (α := ℝ)).not_ge <|
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK le_rfl)
  obtain ⟨e⟩ : Nonempty ((V × Fin d) ↪ ι) := mk_le_aleph0.trans hι.le
  exact ⟨fun v j => b (e (v, j)), hb.1.comp e e.injective⟩

section PolynomialMatrices

variable {σ ι κ : Type} [Fintype ι] [Fintype κ]

private theorem gram_det_ne_zero_iff [DecidableEq ι] (A : Matrix ι κ ℝ) :
    (A * Aᵀ).det ≠ 0 ↔ A.rank = Fintype.card ι := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.rank_self_mul_transpose]

private theorem eval_gram_det (x : σ → ℝ) [DecidableEq ι]
    (M : Matrix ι κ (MvPolynomial σ ℚ)) :
    aeval x (M * Mᵀ).det = (M.map (aeval x) * (M.map (aeval x))ᵀ).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]

private theorem rank_le_of_full_row_rank (A C : Matrix ι κ ℝ)
    (h : ∀ (τ : Type) [Fintype τ] (a : τ → ι),
      (A.submatrix a id).rank = Fintype.card τ → (C.submatrix a id).rank = Fintype.card τ) :
    A.rank ≤ C.rank := by
  obtain ⟨τ, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℝ A.row
  let _ := Fintype.ofInjective a ha
  have hfull : (A.submatrix a id).rank = Fintype.card τ := by
    apply LinearIndependent.rank_matrix
    exact hlin
  calc
    A.rank = (A.submatrix a id).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, ← hspan]
      rfl
    _ = (C.submatrix a id).rank := hfull.trans (h τ a hfull).symm
    _ ≤ C.rank := Matrix.rank_submatrix_le _ a id

/-- Select a row basis at `y`. Its Gram determinant is a polynomial nonzero at `y`,
so it is also nonzero at every algebraically independent `x`. -/
theorem rank_map_aeval_le_of_algebraicIndependent {x : σ → ℝ}
    (hx : AlgebraicIndependent ℚ x) (y : σ → ℝ) (M : Matrix ι κ (MvPolynomial σ ℚ)) :
    (M.map (aeval y)).rank ≤ (M.map (aeval x)).rank := by
  classical
  apply rank_le_of_full_row_rank
  intro τ _ a
  rw [Matrix.submatrix_map, Matrix.submatrix_map, ← gram_det_ne_zero_iff,
    ← gram_det_ne_zero_iff, ← eval_gram_det, ← eval_gram_det]
  intro hne h
  exact hne (by rw [hx.eq_zero_of_aeval_eq_zero _ h, map_zero])

end PolynomialMatrices

variable {V : Type} {d r k n : ℕ} {p : V → Fin d → ℝ}

private def diffPoly (d : ℕ) (z : Fin (r + 1) → V) :
    Matrix (Fin r) (Fin d) (MvPolynomial (V × Fin d) ℚ) :=
  .of fun i j => X (z i.succ, j) - X (z 0, j)

private theorem map_diffPoly (p : V → Fin d → ℝ) (z : Fin (r + 1) → V) :
    (diffPoly d z).map (aeval (fun x : V × Fin d => p x.1 x.2)) = diff p z := by
  ext i j
  simp [diffPoly, diff]

/-- Place the labelled vertices at the origin and the first `r` coordinate vectors. -/
private theorem exists_gram_eq_one {z : Fin (r + 1) → V} (hz : Function.Injective z)
    (hr : r ≤ d) : ∃ q : V → Fin d → ℝ, diff q z * (diff q z)ᵀ = 1 := by
  let s : Fin (r + 1) → Fin d → ℝ :=
    Fin.cons 0 (fun i j => if j = Fin.castLE hr i then 1 else 0)
  refine ⟨Function.extend z s 0, ?_⟩
  ext i j
  simp [Matrix.mul_apply, diff, hz.extend_apply, s, Matrix.one_apply, eq_comm]

/-- Every labelled simplex of dimension at most `d` has positive Gram determinant. -/
theorem vol_pos_of_algebraicIndependent
    (hp : AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2))
    {z : Fin (r + 1) → V} (hz : Function.Injective z) (hr : r ≤ d) :
    0 < (diff p z * (diff p z)ᵀ).det := by
  obtain ⟨q, hq⟩ := exists_gram_eq_one hz hr
  have hle := rank_map_aeval_le_of_algebraicIndependent hp
    (fun x : V × Fin d => q x.1 x.2) (diffPoly d z)
  rw [map_diffPoly, map_diffPoly] at hle
  have hfull : (diff q z).rank = Fintype.card (Fin r) := by
    rw [← gram_det_ne_zero_iff, hq, det_one]
    exact one_ne_zero
  have hpsd : (diff p z * (diff p z)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  apply PosDef.det_pos
  rw [hpsd.posDef_iff_det_ne_zero, gram_det_ne_zero_iff]
  exact le_antisymm (rank_le_card_height _) (hfull ▸ hle)

variable [DecidableEq V]

private def facePoly (d : ℕ) (z : Fin (k + 1) → V) (x : V × Fin d) :
    MvPolynomial (V × Fin d) ℚ :=
  ∑ i : Fin k, ((if z i.succ = x.1 then 1 else 0) - (if z 0 = x.1 then 1 else 0)) *
    (((diffPoly d z * (diffPoly d z)ᵀ).adjugate * diffPoly d z) i x.2)

private theorem eval_facePoly (p : V → Fin d → ℝ) (z : Fin (k + 1) → V) (x : V × Fin d) :
    aeval (fun y : V × Fin d => p y.1 y.2) (facePoly d z x) = faceRow p z x := by
  let φ : MvPolynomial (V × Fin d) ℚ →ₐ[ℚ] ℝ := aeval (fun y => p y.1 y.2)
  have hadj : ((diffPoly d z * (diffPoly d z)ᵀ).adjugate * diffPoly d z).map φ =
      (diff p z * (diff p z)ᵀ).adjugate * diff p z := by
    rw [Matrix.map_mul, ← AlgHom.mapMatrix_apply, AlgHom.map_adjugate,
      AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
    simp only [φ, map_diffPoly]
  unfold facePoly faceRow
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_sub, apply_ite φ, apply_ite φ, map_one, map_zero]
  exact congrArg (_ * ·) (congrArg (fun M => M i x.2) hadj)

variable [Fintype V]

/-- The face measurement rank is maximal at every algebraically independent placement. -/
theorem faceRow_rank_le_of_algebraicIndependent
    (hp : AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2))
    (q : V → Fin d → ℝ) (f : Fin n → Fin (k + 1) → V) :
    (Matrix.of fun i => faceRow q (f i)).rank ≤ (Matrix.of fun i => faceRow p (f i)).rank := by
  let M := Matrix.of fun i => facePoly d (f i)
  have heval (a : V → Fin d → ℝ) :
      M.map (aeval (fun x : V × Fin d => a x.1 x.2)) = Matrix.of fun i => faceRow a (f i) := by
    ext i x
    exact eval_facePoly a (f i) x
  rw [← heval, ← heval]
  exact rank_map_aeval_le_of_algebraicIndependent hp _ M

/-- The edge measurement rank is maximal at every algebraically independent placement. -/
theorem edgeRow_rank_le_of_algebraicIndependent
    (hp : AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2))
    (q : V → Fin d → ℝ) (e : Fin n → Fin 2 → V) :
    (Matrix.of fun i => edgeRow q (e i)).rank ≤ (Matrix.of fun i => edgeRow p (e i)).rank := by
  let M : Matrix (Fin n) (V × Fin d) (MvPolynomial (V × Fin d) ℚ) :=
    .of fun i x => ((if e i 0 = x.1 then 1 else 0) - (if e i 1 = x.1 then 1 else 0)) *
      (X (e i 0, x.2) - X (e i 1, x.2))
  have heval (a : V → Fin d → ℝ) :
      M.map (aeval (fun x : V × Fin d => a x.1 x.2)) = Matrix.of fun i => edgeRow a (e i) := by
    ext i x
    simp only [M, Matrix.map_apply, Matrix.of_apply, edgeRow, map_mul, map_sub, aeval_X]
    split_ifs <;> simp
  rw [← heval, ← heval]
  exact rank_map_aeval_le_of_algebraicIndependent hp _ M

end VR
