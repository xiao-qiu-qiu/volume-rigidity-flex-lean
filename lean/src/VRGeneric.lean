import VRBasic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Nonvanishing minors of analytic matrix families and the rigidity row coordinates. -/

namespace VR

open Matrix

section Analytic

variable {E I J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- Entrywise analyticity suffices for analyticity of the scalar determinant. -/
theorem analyticOnNhd_det [Fintype I] [DecidableEq I] (M : E → Matrix I I ℝ)
    (h : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) s) :
    AnalyticOnNhd ℝ (fun x => (M x).det) s := by
  simp only [Matrix.det_apply']
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul ?_
  exact Finset.analyticOnNhd_fun_prod _ fun i _ => h (σ i) i

private theorem analyticOnNhd_mul_entry [Fintype J] (A : E → Matrix I J ℝ)
    (B : E → Matrix J K ℝ)
    (ha : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) s)
    (hb : ∀ j k, AnalyticOnNhd ℝ (fun x => B x j k) s) (i : I) (k : K) :
    AnalyticOnNhd ℝ (fun x => (A x * B x) i k) s := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun j _ => (ha i j).mul (hb j k)

private theorem analyticOnNhd_adjugate_entry [Fintype I] [DecidableEq I]
    (A : E → Matrix I I ℝ) (ha : ∀ i j, AnalyticOnNhd ℝ (fun x => A x i j) s) (i j : I) :
    AnalyticOnNhd ℝ (fun x => (A x).adjugate i j) s := by
  simp only [Matrix.adjugate_apply]
  apply analyticOnNhd_det
  intro a b
  by_cases h : a = j
  · simp only [h, updateRow_self]
    exact analyticOnNhd_const
  · simp only [updateRow_ne h]
    exact ha a b

end Analytic

section Rank

variable {I J : Type} [Fintype I] [Fintype J]

private theorem select_rows (A : Matrix I J ℝ) {m : ℕ} (hm : m ≤ A.rank) :
    ∃ r : Fin m → I, (A.submatrix r id).rank = m := by
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ A.row
  let := Fintype.ofInjective a ha
  rw [rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hind] at hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card κ by rwa [Fintype.card_fin])
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent ℝ (A.submatrix (a ∘ e) id).row := hind.comp e e.injective
  exact hrows.rank_matrix.trans (Fintype.card_fin m)

/-- Select independent rows, then independent columns of the resulting matrix. -/
private theorem exists_minor (A : Matrix I J ℝ) {m : ℕ} (hm : m ≤ A.rank) :
    ∃ (r : Fin m → I) (c : Fin m → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := select_rows A hm
  obtain ⟨c, hc⟩ := select_rows (A.submatrix r id)ᵀ (m := m) (by rw [rank_transpose, hr])
  change (A.submatrix r c)ᵀ.rank = m at hc
  rw [rank_transpose] at hc
  refine ⟨r, c, isUnit_iff_ne_zero.mp ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact hc

end Rank

/-- A rank lower bound witnessed at one parameter holds on a dense open set. -/
theorem generic_rank {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (M : E → Matrix I J ℝ)
    (h : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) Set.univ) (m : ℕ)
    (hw : ∃ x, m ≤ (M x).rank) :
    IsOpen {x | m ≤ (M x).rank} ∧ Dense {x | m ≤ (M x).rank} := by
  have local_minor (x : E) (hx : m ≤ (M x).rank) :
      ∃ f : E → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ f x ≠ 0 ∧
        {y | f y ≠ 0} ⊆ {y | m ≤ (M y).rank} := by
    obtain ⟨r, c, hrc⟩ := exists_minor (M x) hx
    refine ⟨fun y => ((M y).submatrix r c).det,
      analyticOnNhd_det _ (fun i j => h (r i) (c j)), hrc, ?_⟩
    intro y hy
    have hle := (M y).rank_submatrix_le r c
    rw [rank_of_det_ne_zero hy, Fintype.card_fin] at hle
    exact hle
  constructor
  · refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨f, hf, hfx, hsub⟩ := local_minor x hx
    exact ⟨_, hsub, isOpen_ne_fun (continuousOn_univ.mp hf.continuousOn) continuous_const, hfx⟩
  · obtain ⟨x, hx⟩ := hw
    obtain ⟨f, hf, hfx, hsub⟩ := local_minor x hx
    refine Dense.mono hsub fun y => mem_closure_iff_frequently.mpr ?_
    intro hz
    have heq : f = fun _ => 0 := hf.eq_of_eventuallyEq analyticOnNhd_const
      (hz.mono fun _ hzero => not_not.mp hzero)
    exact hfx (congrFun heq x)

section Rows

variable {V : Type} [Fintype V] {d k : ℕ}

private theorem analyticOnNhd_coord (v : V) (j : Fin d) :
    AnalyticOnNhd ℝ (fun p : V → Fin d → ℝ => p v j) Set.univ := by
  let outer : (V → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj v
  let inner : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (inner.comp outer).analyticOnNhd _

variable [DecidableEq V]

theorem analyticOnNhd_edgeRow (e : Fin 2 → V) (x : V × Fin d) :
    AnalyticOnNhd ℝ (fun p => edgeRow p e x) Set.univ := by
  unfold edgeRow
  exact analyticOnNhd_const.mul
    ((analyticOnNhd_coord (e 0) x.2).sub (analyticOnNhd_coord (e 1) x.2))

theorem analyticOnNhd_faceRow (f : Fin (k + 1) → V) (x : V × Fin d) :
    AnalyticOnNhd ℝ (fun p => faceRow p f x) Set.univ := by
  let D := fun p : V → Fin d → ℝ => diff p f
  have hd (i : Fin k) (j : Fin d) : AnalyticOnNhd ℝ (fun p => D p i j) Set.univ :=
    (analyticOnNhd_coord (f i.succ) j).sub (analyticOnNhd_coord (f 0) j)
  have hg := analyticOnNhd_mul_entry D (fun p => (D p)ᵀ) hd (fun i j => hd j i)
  have ha := analyticOnNhd_adjugate_entry (fun p => D p * (D p)ᵀ) hg
  unfold faceRow
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul ?_
  exact analyticOnNhd_mul_entry (fun p => (D p * (D p)ᵀ).adjugate) D ha hd i x.2

end Rows

end VR
