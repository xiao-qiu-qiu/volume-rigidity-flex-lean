import VRCertFull
import VRIsometry
import VRHallRanks

/-! Definition 1.1 compares with the complete complex. Its faces are indexed
without repetitions by increasing seven-tuples. -/

namespace VR
open Matrix

abbrev CompleteFaces := {f : Fin 7 → Fin 11 // StrictMono f}

private theorem select_le {α I J : Type} [Fintype J] (R : α → J → ℝ)
    (good : α → Prop) (f : I → α) (hf : ∀ i, good (f i)) :
    (Matrix.of fun i => R (f i)).rank ≤ (Matrix.of fun i : Subtype good => R i.val).rank :=
  Matrix.rank_submatrix_le (Matrix.of fun i : Subtype good => R i.val)
    (fun i => ⟨f i, hf i⟩) id

private theorem generic_full_lower (p : HallSpace)
    (hp : AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2)) :
    ∃ f : Fin 52 → Fin 7 → Fin 11, (∀ i, StrictMono (f i)) ∧
      52 ≤ (Matrix.of fun i => faceRow p (f i)).rank := by
  obtain ⟨q, f, hs, hq⟩ := full_witness
  exact ⟨f, hs, hq.trans (faceRow_rank_le_of_algebraicIndependent hp q f)⟩

theorem complete_rank (p : HallSpace)
    (hp : AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2)) :
    volumeRank CompleteFaces Subtype.val p = 52 := by
  let _ := Fintype.ofFinite CompleteFaces
  rw [volumeRank_eq]
  refine le_antisymm (complete_upper p hp (@Subtype.val _ StrictMono)) ?_
  obtain ⟨f, hs, hl⟩ := generic_full_lower p hp
  exact hl.trans (select_le (faceRow p) StrictMono f hs)

end VR
