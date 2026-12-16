import VRFlex
import VRJac

/-! Rank loss from a smooth family with a differentiable readout of its parameters. -/

noncomputable section
namespace VR
open Filter Topology Module
open scoped ContDiff Matrix.Norms.Elementwise

variable {E Y Z W T : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

theorem rank_loss {p : E} {e : E → Y} {f : Y → Z} {g : Y → W} {u : T → Y}
    (h0 : u 0 = e p) (he : DifferentiableAt ℝ e p) (hf : DifferentiableAt ℝ f (e p))
    (hg : DifferentiableAt ℝ g (e p)) (hu : DifferentiableAt ℝ u 0)
    (hfixed : f ∘ u =ᶠ[𝓝 0] fun _ => f (e p)) (L : T →ₗ[ℝ] W) (hL : Function.Injective L)
    (hread : g ∘ u =ᶠ[𝓝 0] L) :
    finrank ℝ (LinearMap.range (fderiv ℝ (f ∘ e) p).toLinearMap) + finrank ℝ T ≤
      finrank ℝ Y := by
  let A := fderiv ℝ f (e p)
  let B := fderiv ℝ u 0
  have hz : A.comp B = 0 := by
    have h := hfixed.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (h0.symm ▸ hf) hu, h0] at h
    exact h.trans (hasFDerivAt_const (f (e p)) (0 : T)).fderiv
  have hi : (fderiv ℝ g (e p)).comp B = L.toContinuousLinearMap := by
    have h := hread.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (h0.symm ▸ hg) hu, h0] at h
    exact h.trans (L.toContinuousLinearMap.hasFDerivAt.fderiv)
  have hb : Function.Injective B.toLinearMap := by
    intro x y h
    apply hL
    change L.toContinuousLinearMap x = L.toContinuousLinearMap y
    rw [← hi]
    exact congrArg (fderiv ℝ g (e p)) h
  have hker : LinearMap.range B.toLinearMap ≤ LinearMap.ker A.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hz v
  have hk := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hb] at hk
  rw [fderiv_comp _ hf he, ContinuousLinearMap.toLinearMap_comp,
    ← A.toLinearMap.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) hk

variable {V : Type} [Fintype V] {r k d m n : ℕ}

def lengths (e : Fin m → Fin 2 → V) (p : V → Fin d → ℝ) : Fin m → ℝ :=
  fun i => sq p (e i 0) (e i 1)

def measurements (s : Fin n → Fin (k+1) → V) (p : V → Fin d → ℝ) : Fin n → ℝ :=
  fun i => vol p (s i)

theorem smooth_placement {P : Params r → V → Fin d → ℝ} {x : Params r}
    (h : ∀ v t, ContDiffAt ℝ ∞ (fun y => P y v t) x) :
    ContDiffAt ℝ ∞ P x :=
  contDiffAt_pi.mpr fun v => contDiffAt_pi.mpr (h v)

theorem defect (hr : 3 ≤ r) (hk : 0 < k) (p : V → Fin d → ℝ)
    (z : Fin (r+1) → V) (hg : (gram p z).det ≠ 0)
    (s : Fin n → Fin (k+1) → V) (hs : ∀ i, ∃ l, ∀ a, a ≠ l → ∃ j, s i j = z a)
    (e : Fin m → Fin 2 → V)
    (F : (Fin m → ℝ) → Fin n → ℝ) (hF : Differentiable ℝ F)
    (hf : ∀ q : V → Fin d → ℝ, F (lengths e q) = measurements s q)
    (G : (Fin m → ℝ) → Matrix (Fin r) (Fin r) ℝ) (hG : Differentiable ℝ G)
    (hg' : ∀ q : V → Fin d → ℝ, G (lengths e q) = gram q z) :
    finrank ℝ (LinearMap.range (fderiv ℝ (measurements s) p).toLinearMap) +
      (r+1) * (r-2) / 2 ≤ m := by
  obtain ⟨P, hP0, U, ho, hz, hP, _⟩ := flex hr hk p z hg
  let a : Fin r := ⟨0, by omega⟩
  let u := lengths e ∘ P
  have he : Differentiable ℝ (lengths (d := d) e) :=
    differentiable_pi.mpr fun i => differentiable_sq _ _
  have hu : DifferentiableAt ℝ u 0 :=
    (he _).comp 0 ((smooth_placement (hP _ hz).1).differentiableAt (by simp))
  have hread : DifferentiableAt ℝ (readback (gram p z) a ∘ G) (lengths e p) := by
    apply DifferentiableAt.comp _ _ (hG _)
    rw [hg']
    exact (smooth_readback p z hg a).differentiableAt (by simp)
  have h1 : F ∘ u =ᶠ[𝓝 0] fun _ => F (lengths e p) := by
    filter_upwards [ho.mem_nhds hz] with x hx
    simp only [Function.comp_apply, u, hf]
    exact funext fun i => (hP x hx).2.1 _ (hs i)
  have h2 : (readback (gram p z) a ∘ G) ∘ u =ᶠ[𝓝 0] block hr := by
    filter_upwards [ho.mem_nhds hz] with x hx
    simp only [Function.comp_apply, u, hg']
    exact (hP x hx).2.2 a
  have h := rank_loss (e := lengths e) (p := p) (u := u) (by simp [u, hP0])
    (he _) (hF _) hread hu h1 (block hr) (block_injective hr) h2
  have hcomp : F ∘ lengths e = measurements (d := d) s := funext hf
  rw [← hcomp]
  simpa only [Params, finrank_pi, Fintype.card_fin] using h

end VR
