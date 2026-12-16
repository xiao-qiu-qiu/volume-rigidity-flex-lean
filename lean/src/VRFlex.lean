import VRMetric
import VRRoot
import VRSmooth

/-! Realizing the dual perturbation by a common smooth linear change of coordinates. -/

noncomputable section
namespace VR
open Matrix Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

variable {V : Type} {r d k : ℕ}

def chart (hr : 3 ≤ r) (D : Matrix (Fin r) (Fin d) ℝ) (x : Params r) :=
  dual D (block hr x)

@[simp] theorem chart_zero (hr : 3 ≤ r) (D : Matrix (Fin r) (Fin d) ℝ) :
    chart hr D 0 = 1 := by simp [chart, dual]

theorem chart_symm (hr : 3 ≤ r) (D : Matrix (Fin r) (Fin d) ℝ) (x : Params r) :
    (chart hr D x)ᵀ = chart hr D x := by
  have ht : (block hr x)ᵀ = block hr x := by
    ext i j
    exact congrArg (fun M => M i.succ j.succ) (perturb_properties hr x).1
  simp only [chart, dual, transpose_add, transpose_one, transpose_mul, transpose_transpose, ht,
    Matrix.mul_assoc]

theorem chart_smooth (hr : 3 ≤ r) (D : Matrix (Fin r) (Fin d) ℝ) (x : Params r) :
    ContDiffAt ℝ ∞ (chart hr D) x := by
  have ht : ContDiffAt ℝ ∞ (block hr) x :=
    (block hr).toContinuousLinearMap.contDiff.contDiffAt
  apply smooth_matrix.mpr
  intro i j
  simp only [chart, dual, Matrix.add_apply, Matrix.mul_apply]
  exact contDiffAt_const.add (ContDiffAt.sum fun a _ =>
    (ContDiffAt.sum fun b _ =>
      contDiffAt_const.mul (smooth_matrix.mp ht b a)).mul contDiffAt_const)

def metric (k : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Q.det ^ (k : ℝ)⁻¹) • Q⁻¹

@[simp] theorem metric_one (k : ℕ) : metric k (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [metric]

theorem metric_symmetric (k : ℕ) {Q : Matrix (Fin d) (Fin d) ℝ} (hs : Qᵀ = Q) :
    (metric k Q)ᵀ = metric k Q := by
  rw [metric, transpose_smul, transpose_nonsing_inv, hs]

theorem realization (hr : 3 ≤ r) (D : Matrix (Fin r) (Fin d) ℝ) (k : ℕ) :
    ∃ R : Params r → Matrix (Fin d) (Fin d) ℝ, R 0 = 1 ∧
    ∀ᶠ x in 𝓝 (0 : Params r), ContDiffAt ℝ ∞ R x ∧ 0 < (chart hr D x).det ∧
      R x * (R x)ᵀ = metric k (chart hr D x) := by
  obtain ⟨S, hs, hS⟩ := local_root_eventually d
  let M := fun x => metric k (chart hr D x)
  have h0 : M 0 = 1 := by simp [M]
  have hp : 0 < (chart hr D 0).det := by simp
  have hm (x) (hx : 0 < (chart hr D x).det) : ContDiffAt ℝ ∞ M x :=
    ((smooth_det (chart_smooth hr D x)).rpow_const_of_ne hx.ne').smul
      (smooth_inverse (chart_smooth hr D x) hx.ne')
  have hM : Tendsto M (𝓝 0) (𝓝 1) := h0 ▸ (hm 0 hp).continuousAt
  refine ⟨fun x => S (M x), by simp only [h0, hs], ?_⟩
  filter_upwards [hM.eventually hS,
    (smooth_det (chart_smooth hr D 0)).continuousAt.eventually (lt_mem_nhds hp)]
      with x h hx
  exact ⟨h.1.comp x (hm x hx), hx, h.2 (metric_symmetric k (chart_symm hr D x))⟩

theorem smooth_readback (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (hg : (gram p z).det ≠ 0) (i : Fin r) :
    ContDiffAt ℝ ∞ (readback (gram p z) i) (gram p z) := by
  have hi : ContDiffAt ℝ ∞ (fun M : Matrix (Fin r) (Fin r) ℝ => M⁻¹) (gram p z) :=
    smooth_inverse contDiffAt_id hg
  exact ((contDiffAt_const.div (smooth_matrix.mp hi i i) (diagonal_ne _ hg i)).smul hi).sub
    contDiffAt_const

/-- Recovering a linear injection is also a certificate of infinitesimal independence. -/
theorem flex (hr : 3 ≤ r) (hk : 0 < k) (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (hg : (gram p z).det ≠ 0) :
    ∃ P : Params r → V → Fin d → ℝ, P 0 = p ∧
    ∃ U : Set (Params r), IsOpen U ∧ 0 ∈ U ∧ (∀ x ∈ U,
      (∀ v t, ContDiffAt ℝ ∞ (fun y => P y v t) x) ∧
      (∀ f : Fin (k+1) → V, (∃ l, ∀ i, i ≠ l → ∃ j, f j = z i) → vol (P x) f = vol p f) ∧
      (∀ i : Fin r, readback (gram p z) i (gram (P x) z) = block hr x)) ∧
    ∃ R : Params r → Matrix (Fin d) (Fin d) ℝ,
      R 0 = 1 ∧ ContDiffOn ℝ ∞ R U ∧ ∀ x ∈ U, 0 < (chart hr (diff p z) x).det ∧
        R x * (R x)ᵀ = metric k (chart hr (diff p z) x) ∧ P x = move p (R x) := by
  obtain ⟨R, h0, h⟩ := realization hr (diff p z) k
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp h
  refine ⟨fun y => move p (R y), by simp only [h0, move_one], U, ho, hz, ?_, R, h0,
    fun x hx => (hU hx).1.contDiffWithinAt,
    fun x hx => ⟨(hU hx).2.1, (hU hx).2.2, rfl⟩⟩
  intro x hx
  obtain ⟨hs, hp, hR⟩ := hU hx
  let c := (chart hr (diff p z) x).det ^ (k : ℝ)⁻¹
  have hc : c^k = (chart hr (diff p z) x).det :=
    Real.rpow_inv_natCast_pow hp.le hk.ne'
  have hu := isUnit_iff_ne_zero.mpr hp.ne'
  refine ⟨?_, move_vol hr p z x (R x) c hu hc hR,
    fun i => move_readback hr p z hg i x (R x) c (Real.rpow_pos_of_pos hp _).ne' hu hR⟩
  intro v t
  change ContDiffAt ℝ ∞ (fun y => ∑ j, p v j * R y j t) x
  apply ContDiffAt.sum
  exact fun j _ => contDiffAt_const.mul (smooth_matrix.mp hs j t)

theorem separated (hr : 3 ≤ r) (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    {P : Params r → V → Fin d → ℝ} {x y : Params r} (hne : x ≠ y)
    (hx : ∀ i : Fin r, readback (gram p z) i (gram (P x) z) = block hr x)
    (hy : ∀ i : Fin r, readback (gram p z) i (gram (P y) z) = block hr y) :
    ∃ a b, sq (P x) (z a) (z b) ≠ sq (P y) (z a) (z b) := by
  by_contra! he
  have h : gram (P x) z = gram (P y) z := by
    ext i j
    rw [gram_polar, gram_polar, he, he, he]
  apply hne
  apply block_injective hr
  let i : Fin r := ⟨0, by omega⟩
  rw [← hx i, ← hy i, h]

end VR
