import VRFlex
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Arbitrary bases of dimension at most two. We preserve every cone simplex
of the prescribed size that uses at most three base vertices. -/

noncomputable section
namespace VR
open Filter Topology Matrix Finset
open scoped ContDiff Matrix.Norms.Elementwise

variable {V : Type} {r d k : ℕ}

theorem det_ne_of_affine (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (ha : AffineIndependent ℝ (p ∘ z)) : (gram p z).det ≠ 0 := by
  let j : Fin r → {a : Fin (r+1) // a ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hj : Function.Injective j :=
    fun _ _ e => Fin.succ_injective _ (congrArg Subtype.val e)
  have hl : LinearIndependent ℝ (diff p z).row :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mp ha).comp j hj
  rw [gram, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.rank_self_mul_transpose]
  exact hl.rank_matrix

theorem cone_face [DecidableEq V] (z : Fin (r+1) → V) (hz : Function.Injective z)
    (f : Fin (k+1) → V) (hf : Function.Injective f) (hk : k = r + 2)
    (hc : (univ.image f \ univ.image z).card ≤ 3) :
    ∃ l, ∀ i, i ≠ l → ∃ j, f j = z i := by
  have hm : (univ.image z \ univ.image f).card ≤ 1 := by
    have h := card_sdiff_add_card (univ.image z) (univ.image f)
    rw [union_comm, ← card_sdiff_add_card, card_image_of_injective _ hf,
      card_image_of_injective _ hz, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin] at h
    omega
  by_cases h : ∀ i, ∃ j, f j = z i
  · exact ⟨0, fun i _ => h i⟩
  obtain ⟨l, hl⟩ := not_forall.mp h
  refine ⟨l, fun i hi => ?_⟩
  by_contra hu
  have hmem (a) (hn : ¬∃ j, f j = z a) : z a ∈ univ.image z \ univ.image f := by
    refine Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    intro h'
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h'
    exact hn ⟨j, hj⟩
  exact hi (hz (card_le_one_iff.mp hm (hmem i hu) (hmem l hl)))

theorem flex_tangent (hr : 3 ≤ r) (p : V → Fin d → ℝ) (z : Fin (r+1) → V)
    (hg : (gram p z).det ≠ 0) (P : Params r → V → Fin d → ℝ) (h0 : P 0 = p)
    (hs : ∀ v t, ContDiffAt ℝ ∞ (fun y => P y v t) 0)
    (h : ∀ᶠ x in 𝓝 0, ∀ i, readback (gram p z) i (gram (P x) z) = block hr x) :
    Function.Injective (fderiv ℝ (fun x => gram (P x) z) 0) := by
  let F := fun x => gram (P x) z
  let a : Fin r := ⟨0, by omega⟩
  have hf : ContDiffAt ℝ ∞ F 0 := by
    apply smooth_matrix.mpr
    intro i j
    simp only [F, gram, Matrix.mul_apply, transpose_apply, diff, of_apply]
    apply ContDiffAt.sum
    exact fun _ _ => ((hs _ _).sub (hs _ _)).mul ((hs _ _).sub (hs _ _))
  have hg' : ContDiffAt ℝ ∞ (readback (gram p z) a) (F 0) := by
    simpa only [F, h0] using smooth_readback p z hg a
  have he : readback (gram p z) a ∘ F =ᶠ[𝓝 0] block hr := h.mono fun _ h' => h' a
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hu := fderiv_comp _ (hg'.differentiableAt (by simp)) (hf.differentiableAt (by simp))
  have hL := hu.symm.trans (hd.trans (block hr).toContinuousLinearMap.hasFDerivAt.fderiv)
  intro x y hxy
  apply block_injective hr
  change (block hr).toContinuousLinearMap x = (block hr).toContinuousLinearMap y
  exact (DFunLike.congr_fun hL x).symm.trans
    ((congrArg (fderiv ℝ (readback (gram p z) a) (F 0)) hxy).trans (DFunLike.congr_fun hL y))

/-- The affine independence hypothesis concerns only the apices. Every labelled
simplex with at most three base vertices has constant Euclidean volume. -/
theorem apex_metric_flex {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (hd : 7 ≤ d) (p : V → Fin d → ℝ)
    (z : Fin (d-4+1) → V) (ha : AffineIndependent ℝ (p ∘ z)) :
    let n := (d-3) * (d-6) / 2
    let D := fun (q : V → Fin d → ℝ) (f : Fin (d-2+1) → V) =>
      Matrix.of fun (i : Fin (d-2)) (t : Fin d) => q (f i.succ) t - q (f 0) t
    let A := fun (q : V → Fin d → ℝ) =>
      Matrix.of fun (i : Fin (d-4)) (t : Fin d) => q (z i.succ) t - q (z 0) t
    ∃ (P : (Fin n → ℝ) → V → Fin d → ℝ) (U : Set (Fin n → ℝ)),
      IsOpen U ∧ 0 ∈ U ∧ P 0 = p ∧ ContDiffOn ℝ ∞ P U ∧
      (∀ x ∈ U, ∀ f : Fin (d-2+1) → V, Function.Injective f →
        (univ.image f \ univ.image z).card ≤ 3 →
        Real.sqrt (D (P x) f * (D (P x) f)ᵀ).det / (Nat.factorial (d-2) : ℝ) =
        Real.sqrt (D p f * (D p f)ᵀ).det / (Nat.factorial (d-2) : ℝ)) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ i j,
        (∑ t, (P x (z i) t - P x (z j) t)^2) ≠ (∑ t, (P y (z i) t - P y (z j) t)^2)) ∧
      Function.Injective (fderiv ℝ (fun x => A (P x) * (A (P x))ᵀ) 0) ∧
      ∃ (L : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin (d-4+1)) (Fin (d-4+1)) ℝ)
        (R : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ),
        Function.Injective L ∧
        (∀ H, H ∈ LinearMap.range L ↔ Hᵀ = H ∧ (∀ i, H i i = 0) ∧ ∀ i, ∑ j, H i j = 0) ∧
        R 0 = 1 ∧ ContDiffOn ℝ ∞ R U ∧ ∀ x ∈ U,
          let Q := 1 + (A p)ᵀ * (L x).submatrix Fin.succ Fin.succ * A p
          0 < Q.det ∧ R x * (R x)ᵀ = (Q.det ^ ((d-2 : ℕ) : ℝ)⁻¹) • Q⁻¹ ∧
            ∀ v, P x v = p v ᵥ* R x := by
  have hr : 3 ≤ d - 4 := by omega
  have hz : Function.Injective z := ha.injective.of_comp
  have hg := det_ne_of_affine p z ha
  obtain ⟨P, h0, U, ho, hu, hf, R, hR0, hR, hQ⟩ := flex hr (show 0 < d-2 by omega) p z hg
  have hn : (d-3) * (d-6) / 2 = (d-4+1) * (d-4-2) / 2 := by
    rw [show d-4+1 = d-3 by omega, show d-4-2 = d-6 by omega]
  dsimp only
  rw [hn]
  refine ⟨P, U, ho, hu, h0, ?_, ?_, ?_, ?_, perturb hr, R, ?_, perturb_range hr,
    hR0, hR, ?_⟩
  · intro x hx
    exact (contDiffAt_pi.mpr fun v => contDiffAt_pi.mpr ((hf x hx).1 v)).contDiffWithinAt
  · intro x hx f hfi hc
    have h := (hf x hx).2.1 f (cone_face z hz f hfi (by omega) hc)
    exact congrArg (fun t => Real.sqrt t / (Nat.factorial (d-2) : ℝ)) h
  · intro x hx y hy hne
    exact separated hr p z (P := P) hne (hf _ hx).2.2 (hf _ hy).2.2
  · exact flex_tangent hr p z hg P h0 (hf _ hu).1 <|
      (eventually_mem_set.mpr (ho.mem_nhds hu)).mono fun x hx => (hf x hx).2.2
  · intro x y hxy
    exact block_injective hr (congrArg tailMat hxy)
  · intro x hx
    obtain ⟨hpos, he, hm⟩ := hQ x hx
    exact ⟨hpos, he, congrFun hm⟩

theorem nearby [Fintype V] (hr : 3 ≤ r) (hk : 0 < k) (p : V → Fin d → ℝ)
    (z : Fin (r+1) → V) (hg : (gram p z).det ≠ 0)
    (N : Set (V → Fin d → ℝ)) (hN : N ∈ 𝓝 p) :
    ∃ q ∈ N, (∀ f : Fin (k+1) → V, (∃ l, ∀ i, i ≠ l → ∃ j, f j = z i) →
      vol q f = vol p f) ∧ ∃ i j, sq q (z i) (z j) ≠ sq p (z i) (z j) := by
  obtain ⟨P, h0, U, ho, hu, hf, _⟩ := flex hr hk p z hg
  have hc : ContinuousAt P 0 :=
    continuousAt_pi.mpr fun v => continuousAt_pi.mpr fun t => ((hf 0 hu).1 v t).continuousAt
  have hmem : U ∩ P ⁻¹' N ∈ 𝓝 0 :=
    inter_mem (ho.mem_nhds hu) (hc.preimage_mem_nhds (h0.symm ▸ hN))
  have hn : 0 < (r+1)*(r-2)/2 := by
    have h := Nat.mul_le_mul (show 4 ≤ r+1 by omega) (show 1 ≤ r-2 by omega)
    omega
  let _ : Nonempty (Fin ((r+1)*(r-2)/2)) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hne, hx, hq⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {0}ᶜ hmem)
  refine ⟨P x, hq, (hf _ hx).2.1, ?_⟩
  simpa only [h0] using
    separated hr p z (P := P) (x := x) (y := 0) hne (hf _ hx).2.2 (hf _ hu).2.2

end VR
