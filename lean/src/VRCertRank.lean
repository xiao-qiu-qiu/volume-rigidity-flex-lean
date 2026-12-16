import VRBasic
import VRCertCheck
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Turn the integer checks into a real rank lower bound. The same argument
works for edges (one difference vector) and six-dimensional simplices.
-/

noncomputable section
namespace VR.Cert

open Matrix

variable {n k : ℕ}

def realPoint (p : Velocity ℤ) : Velocity ℝ := fun a t => ↑(p a t)

private def liftRow (x : LocalRow k) : Matrix (Fin k) (Fin 8) ℝ :=
  .of fun a t => ↑(x a t)

private theorem lift_coeff (p : Velocity ℤ) (f : Fin (k+1) → Fin 11) (w : Weight k) :
    liftRow (coeff p f w) =
      (Matrix.of fun a b => (w a b : ℝ)) * diff (realPoint p) f := by
  ext a t
  simp only [liftRow, Matrix.of_apply, coeff, sumZ_eq, delta, Matrix.mul_apply, diff,
    realPoint, Int.cast_sum, Int.cast_mul, Int.cast_sub]

private theorem lift_gram {p : Velocity ℤ} {f : Fin (k+1) → Fin 11}
    {x : LocalRow k} {c : ℤ} (h : gramOK p f x c = true) :
    (c : ℝ) ≠ 0 ∧ liftRow x * (diff (realPoint p) f)ᵀ = (c : ℝ) • (1 : Matrix _ _ ℝ) := by
  simp only [gramOK, Bool.and_eq_true, bne_iff_ne, every_iff, beq_iff_eq] at h
  refine ⟨by exact_mod_cast h.1, ?_⟩
  ext a b
  have hab := congrArg (fun z : ℤ => (z : ℝ)) (h.2 a b)
  simpa only [Matrix.mul_apply, liftRow, Matrix.of_apply, Matrix.transpose_apply, diff,
    realPoint, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    sumZ_eq, delta, Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite, Int.cast_zero] using hab

private theorem scaled_adjugate (G W : Matrix (Fin k) (Fin k) ℝ) {c : ℝ}
    (hc : c ≠ 0) (h : W * G = c • (1 : Matrix _ _ ℝ)) :
    ∃ r : ℝ, r ≠ 0 ∧ G.adjugate = r • W := by
  have hg : G.det ≠ 0 := by
    have he := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at he
    exact right_ne_zero_of_mul (he.symm ▸ pow_ne_zero _ hc : W.det * G.det ≠ 0)
  have he : c • G.adjugate = G.det • W := by
    calc
      _ = (W * G) * G.adjugate := by rw [h, Matrix.smul_mul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c⁻¹ * G.det, mul_ne_zero (inv_ne_zero hc) hg, ?_⟩
  rw [← smul_smul, ← he, inv_smul_smul₀ hc]

private theorem row_factor {p : Velocity ℤ} {f : Fin (k+1) → Fin 11}
    {w : Weight k} {c : ℤ} (h : gramOK p f (coeff p f w) c = true) :
    ∃ r : ℝ, r ≠ 0 ∧
      (diff (realPoint p) f * (diff (realPoint p) f)ᵀ).adjugate * diff (realPoint p) f =
        r • liftRow (coeff p f w) := by
  obtain ⟨hc, he⟩ := lift_gram h
  rw [lift_coeff, Matrix.mul_assoc] at he
  obtain ⟨r, hr, hadj⟩ := scaled_adjugate _ _ hc he
  exact ⟨r, hr, by rw [hadj, Matrix.smul_mul, lift_coeff]⟩

private theorem apply_row {p : Velocity ℤ} {f : Fin (k+1) → Fin 11}
    {x : LocalRow k} {r : ℝ}
    (h : (diff (realPoint p) f * (diff (realPoint p) f)ᵀ).adjugate * diff (realPoint p) f =
      r • liftRow x) (v : Velocity ℤ) :
    ∑ u : Fin 11 × Fin 8, faceRow (realPoint p) f u * (v u.1 u.2 : ℝ) =
      r * (response f x v : ℝ) := by
  simp only [faceRow, h, liftRow, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul, response, sumZ_eq, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc]

private def rightMatrix (n : ℕ) (v : Velocity ℕ) : Matrix (Fin 11 × Fin 8) (Fin n) ℝ :=
  .of fun u j => (digit v j u.1 u.2 : ℝ)

private theorem checked_product {p : Velocity ℤ} {f : Fin (k+1) → Fin 11}
    {w : Weight k} {c : ℤ} {v : Velocity ℕ} {d : ℤ} {i : Fin n}
    (hk : k ≤ 6) (hv : wellPacked n v = true) (hd : d ≠ 0) (hd' : |d| ≤ 1024)
    (h : checkRow p f w c v d i = true) :
    ∃ z : ℝ, z ≠ 0 ∧ ∀ j : Fin n,
      ∑ u, faceRow (realPoint p) f u * rightMatrix n v u j = if i = j then z else 0 := by
  simp only [checkRow, Bool.and_eq_true, every_iff, decide_eq_true_eq, beq_iff_eq,
    Int.natCast_pow] at h
  obtain ⟨r, hr, he⟩ := row_factor h.1.1
  have hx (a : Fin k) (t : Fin 8) : |coeff p f w a t| ≤ 128 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.1.2 a t
  have hdiag := response_diagonal hv hk hx hd' i h.2
  refine ⟨r * (d : ℝ), mul_ne_zero hr (by exact_mod_cast hd), fun j => ?_⟩
  simp only [rightMatrix, Matrix.of_apply]
  rw [apply_row he, hdiag]
  split <;> simp

theorem certified_rank (p : Velocity ℤ) (f : Fin 52 → Fin (k+1) → Fin 11)
    (pick : Fin n → Fin 52) (w : Fin n → Weight k) (c : Fin n → ℤ)
    (v : Velocity ℕ) (d : ℤ) (hk : k ≤ 6) (hv : wellPacked n v = true)
    (hd : d ≠ 0) (hd' : |d| ≤ 1024)
    (h : every n (fun i => checkRow p (f (pick i)) (w i) (c i) v d i) = true) :
    n ≤ (Matrix.of fun i => faceRow (realPoint p) (f i)).rank := by
  classical
  let A := Matrix.of fun i => faceRow (realPoint p) (f i)
  choose z hz he using fun i => checked_product hk hv hd hd' (every_iff.mp h i)
  have hprod : A.submatrix pick id * rightMatrix n v = Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact he i j
  have hu : IsUnit (Matrix.diagonal z) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  calc
    n = (Matrix.diagonal z).rank := by rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
    _ = (A.submatrix pick id * rightMatrix n v).rank := by rw [hprod]
    _ ≤ (A.submatrix pick id).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _

theorem edge_is_face (p : Velocity ℝ) (e : Fin 2 → Fin 11) :
    edgeRow p e = faceRow (k := 1) p e := by
  funext u
  rw [faceRow, Fin.sum_univ_one, Matrix.adjugate_fin_one, Matrix.one_mul]
  simp only [edgeRow, diff, Matrix.of_apply, Fin.succ_zero_eq_one]
  rw [← neg_sub (if e 1 = u.1 then (1 : ℝ) else 0), ← neg_sub (p (e 1) u.2), neg_mul_neg]

end VR.Cert
