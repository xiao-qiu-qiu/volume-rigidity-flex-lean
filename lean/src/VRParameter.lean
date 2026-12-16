import VRShear
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension of symmetric, hollow strains with zero row sums. -/

noncomputable section
namespace VR
open Matrix

-- The row-sum computation is adapted from bipyramid-resonance/BPDimension.
abbrev Strain (d : ℕ) := Fin d → Fin d → ℝ

def balanced (d : ℕ) : Submodule ℝ (Strain d) where
  carrier := {x | (∀ i j, x i j = x j i) ∧ (∀ i, x i i = 0) ∧ (∀ i, ∑ j, x i j = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hxx, hxs⟩ ⟨hy, hyy, hys⟩
    exact ⟨fun i j => congrArg₂ (· + ·) (hx i j) (hy i j),
      fun i => by simp [hxx, hyy], fun i => by simp [Finset.sum_add_distrib, hxs, hys]⟩
  smul_mem' := by
    rintro c x ⟨hx, hxx, hxs⟩
    exact ⟨fun i j => congrArg (c * ·) (hx i j), fun i => by simp [hxx],
      fun i => by simp [← Finset.mul_sum, hxs]⟩

variable {d : ℕ}

private def hollow (d : ℕ) : Submodule ℝ (Strain d) where
  carrier := {x | (∀ i j, x i j = x j i) ∧ ∀ i, x i i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hxx⟩ ⟨hy, hyy⟩
    exact ⟨fun i j => congrArg₂ (· + ·) (hx i j) (hy i j), fun i => by simp [hxx, hyy]⟩
  smul_mem' := by
    rintro c x ⟨hx, hxx⟩
    exact ⟨fun i j => congrArg (c * ·) (hx i j), fun i => by simp [hxx]⟩

private abbrev Upper (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private def reflectUpper (x : Upper d → ℝ) (i j : Fin d) : ℝ :=
  if h : i < j then x ⟨(i, j), h⟩ else if h : j < i then x ⟨(j, i), h⟩ else 0

private def upperEquiv (d : ℕ) : hollow d ≃ₗ[ℝ] (Upper d → ℝ) where
  toFun x p := x.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨reflectUpper x, by
    constructor
    · intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [reflectUpper, h, h.not_gt]
      · rfl
      · simp [reflectUpper, h, h.not_gt]
    · intro i
      simp [reflectUpper]⟩
  left_inv x := by
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [reflectUpper, h]
    · simp [reflectUpper, x.property.2]
    · simpa [reflectUpper, h, h.not_gt] using x.property.1 j i
  right_inv x := by
    funext p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    simp [reflectUpper, show i < j from hij]

private def rowSums (d : ℕ) : hollow d →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := ∑ j, x.val i j
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum]

-- Subtract the common offset c from each off-diagonal numerator so its row
-- sum is (d - 2) * y i. The indicator removes the diagonal term.
private theorem rowSums_surjective (hd : 4 ≤ d) : Function.Surjective (rowSums d) := by
  intro y
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  let c := (∑ j, y j) / ((d : ℝ) - 1)
  have hc : c * ((d : ℝ) - 1) = ∑ j, y j := div_mul_cancel₀ _ (by linarith)
  let x : Strain d := fun i j =>
    (y i + y j - c - (if i = j then y i + y i - c else 0)) / ((d : ℝ) - 2)
  have hx : x ∈ hollow d := by
    constructor
    · intro i j
      by_cases h : i = j
      · rw [h]
      · simp [x, h, Ne.symm h, add_comm]
    · intro i
      simp [x]
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  change (∑ j, x i j) = y i
  unfold x
  rw [← Finset.sum_div, div_eq_iff (by linarith : (d : ℝ) - 2 ≠ 0)]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [hc]

private def balancedEquivKer (d : ℕ) : balanced d ≃ₗ[ℝ] LinearMap.ker (rowSums d) where
  toFun x := ⟨⟨x.val, x.property.1, x.property.2.1⟩, funext x.property.2.2⟩
  invFun x := ⟨x.val.val, x.val.property.1, x.val.property.2, congrFun x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem balanced_finrank {d : ℕ} (hd : 4 ≤ d) :
    Module.finrank ℝ (balanced d) = d * (d - 3) / 2 := by
  have hcard : Fintype.card (Upper d) = d.choose 2 := by
    unfold Upper
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  have h := (rowSums d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (rowSums_surjective hd), finrank_top,
    ← (balancedEquivKer d).finrank_eq, (upperEquiv d).finrank_eq,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, hcard, Nat.choose_two_right] at h
  have hm : d * (d - 1) = d * (d - 3) + d * 2 := by
    rw [← Nat.mul_add, show d - 3 + 2 = d - 1 by omega]
  omega

variable {r : ℕ}

abbrev Params (r : ℕ) := Fin ((r+1) * (r-2) / 2) → ℝ

def parameter (hr : 3 ≤ r) : Params r ≃ₗ[ℝ] balanced (r+1) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [balanced_finrank (by omega), Module.finrank_pi, Fintype.card_fin,
      show r + 1 - 3 = r - 2 by omega])

def perturb (hr : 3 ≤ r) :
    Params r →ₗ[ℝ] Matrix (Fin (r+1)) (Fin (r+1)) ℝ where
  toFun x := Matrix.of (parameter hr x).val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def block (hr : 3 ≤ r) : Params r →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun x := tailMat (perturb hr x)
  map_add' _ _ := by ext; simp [tailMat]
  map_smul' _ _ := by ext; simp [tailMat]

theorem perturb_properties (hr : 3 ≤ r) (x : Params r) :
    (perturb hr x)ᵀ = perturb hr x ∧ (∀ i, perturb hr x i i = 0) ∧
      ∀ i, ∑ j, perturb hr x i j = 0 :=
  ⟨Matrix.ext fun i j => (parameter hr x).property.1 j i, (parameter hr x).property.2⟩

theorem perturb_range (hr : 3 ≤ r) (H : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) :
    H ∈ LinearMap.range (perturb hr) ↔ Hᵀ = H ∧ (∀ i, H i i = 0) ∧
      ∀ i, ∑ j, H i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact perturb_properties hr x
  · rintro ⟨hs, hd, hz⟩
    let y : balanced (r+1) :=
      ⟨fun i j => H i j, fun i j => congrArg (fun M => M j i) hs, hd, hz⟩
    obtain ⟨x, hx⟩ := (parameter hr).surjective y
    exact ⟨x, congrArg (fun a : balanced (r+1) => Matrix.of a.val) hx⟩

theorem block_injective (hr : 3 ≤ r) : Function.Injective (block hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let H := perturb hr x
  obtain ⟨hs, hd, hz⟩ := perturb_properties hr x
  have h (i j : Fin r) : H i.succ j.succ = 0 :=
    congrArg (fun M => M i j) hx
  have h0 (i : Fin r) : H i.succ 0 = 0 := by
    have e : ∑ j, H i.succ j = 0 := hz i.succ
    simpa [Fin.sum_univ_succ, h] using e
  apply (parameter hr).injective
  rw [map_zero]
  apply Subtype.ext
  funext i j
  change H i j = 0
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact hd 0
  · rename_i j
    exact (congrArg (fun M => M j.succ 0) hs).trans (h0 j)
  · exact h0 _
  · exact h _ _

end VR
