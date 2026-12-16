import VRDefect
import VRHallComb
import VRAlg

/-! All face measurements and the metric readout factor through the 52 edge lengths. -/

noncomputable section
namespace VR
open Matrix Finset
open scoped ContDiff Matrix.Norms.Elementwise

abbrev HallSpace := Fin 11 → Fin 8 → ℝ
abbrev EdgeSpace := Fin 52 → ℝ

def apices (i : Fin 5) : Fin 11 := i.castLE (by decide)

theorem apices_injective : Function.Injective apices :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin 11 => i.val) h)

private theorem edge_value (a b : Fin 11)
    (h : ∃ i, edgeSet i = {a, b}) :
    ∃ i, ∀ q : HallSpace, lengths edges q i = sq q a b := by
  obtain ⟨i, hi⟩ := h
  have ht (v : Fin 11) (hv : v ∈ edgeSet i) : v = a ∨ v = b := by
    simpa [hi] using hv
  have he (j) := ht (edges i j) (mem_image_of_mem _ (mem_univ j))
  have hn : edges i 0 ≠ edges i 1 := (edges_injective i).ne (by decide)
  refine ⟨i, fun q => ?_⟩
  unfold lengths
  rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1
  · exact (hn (h0.trans h1.symm)).elim
  · rw [h0, h1]
  · rw [h0, h1]
    exact sum_congr rfl fun j _ => by rw [← neg_sub, neg_sq]
  · exact (hn (h0.trans h1.symm)).elim

private theorem factor_gram {r : ℕ} (f : Fin (r+1) → Fin 11)
    (hf : ∀ a b, f a ≠ f b → ∃ i, edgeSet i = {f a, f b}) :
    ∃ G : EdgeSpace → Matrix (Fin r) (Fin r) ℝ, ContDiff ℝ ∞ G ∧
      ∀ q : HallSpace, G (lengths edges q) = gram q f := by
  have hp (a b) : ∃ g : EdgeSpace → ℝ, ContDiff ℝ ∞ g ∧
      ∀ q : HallSpace, g (lengths edges q) = sq q (f a) (f b) := by
    by_cases h : f a = f b
    · exact ⟨fun _ => 0, contDiff_const, by simp [h, sq]⟩
    obtain ⟨i, hi⟩ := edge_value _ _ (hf a b h)
    exact ⟨fun y => y i, contDiff_apply ℝ _ _, hi⟩
  choose g hs hg using hp
  refine ⟨fun y => .of fun i j => (g i.succ 0 y + g j.succ 0 y - g i.succ j.succ y) / 2,
    contDiff_iff_contDiffAt.mpr fun x => ?_, fun q => ?_⟩
  · apply smooth_matrix.mpr
    intro i j
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact (((hs _ _).add (hs _ _)).sub (hs _ _)).contDiffAt.mul contDiffAt_const
  · ext i j
    simp only [Matrix.of_apply, hg, gram_polar]

private theorem face_pair (a : Fin 52) (i j : Fin 7) (h : faces a i ≠ faces a j) :
    ∃ b, edgeSet b = {faces a i, faces a j} := by
  rw [edge_iff_subset_face]
  refine ⟨by simp [h], a, insert_subset ?_ (singleton_subset_iff.mpr ?_)⟩
  · exact mem_image_of_mem _ (mem_univ _)
  · exact mem_image_of_mem _ (mem_univ _)

private theorem apex_pair (i j : Fin 5) (h : apices i ≠ apices j) :
    ∃ b, edgeSet b = {apices i, apices j} := by
  rw [exists_edge_iff]
  refine ⟨by simp [h], ?_⟩
  have hi : (apices i).val < 5 := i.isLt
  have hj : (apices j).val < 5 := j.isLt
  simp only [Allowed, mem_insert, mem_singleton]
  omega

theorem hall_upper (p : HallSpace) (hp : (gram p apices).det ≠ 0) :
    (Matrix.of fun i => faceRow p (faces i)).rank ≤ 47 := by
  obtain ⟨G, hG, hg⟩ := factor_gram apices apex_pair
  choose Q hQ hq using fun i => factor_gram (faces i) (face_pair i)
  let F : EdgeSpace → Fin 52 → ℝ := fun y i => (Q i y).det
  have hF : Differentiable ℝ F :=
    differentiable_pi.mpr fun i x =>
      (smooth_det (hQ i).contDiffAt).differentiableAt (by simp)
  have hf (q : HallSpace) : F (lengths edges q) = measurements faces q := by
    funext i
    exact congrArg Matrix.det (hq i q)
  have h := defect (r := 4) (k := 6) (by decide) (by decide) p apices hp faces
    faces_apex edges F hF hf G (hG.differentiable (by simp)) hg
  unfold measurements at h
  rw [face_rank p faces] at h
  omega

theorem hall_upper_all (q : HallSpace) :
    (Matrix.of fun i => faceRow q (faces i)).rank ≤ 47 := by
  obtain ⟨p, hp⟩ := exists_algebraicIndependent (Fin 11) 8
  exact (faceRow_rank_le_of_algebraicIndependent hp q faces).trans
    (hall_upper p (vol_pos_of_algebraicIndependent hp apices_injective (by decide)).ne')

end VR
