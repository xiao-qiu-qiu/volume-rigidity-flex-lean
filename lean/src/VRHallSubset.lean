import VRHallComb
import VRScale

/-! The differential Hall bound for every subfamily of the 52 faces. -/

namespace VR

theorem hall_subset (p : Fin 11 → Fin 8 → ℝ)
    (hp : (Matrix.of fun i => edgeRow p (edges i)).rank = 52) (S : Finset (Fin 52)) :
    S.card ≤ Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : Fin 11 → Fin 8 → ℝ =>
        fun i : {j : Fin 52 // ∃ a ∈ S, edgeSet j ⊆ faceSet a} =>
          sq q (edges i.val 0) (edges i.val 1) / 2) p).toLinearMap) := by
  classical
  let incident (j : Fin 52) := ∃ a ∈ S, edgeSet j ⊆ faceSet a
  let matchEdge : S → Subtype incident := fun a =>
    ⟨perm a.val, a.val, a.property, perm_spec a.val⟩
  have hinj : Function.Injective matchEdge := fun _ _ h =>
    Subtype.ext (perm.injective (congrArg Subtype.val h))
  have hcard : S.card ≤ Fintype.card (Subtype incident) := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective matchEdge hinj
  have hrows : LinearIndependent ℝ (Matrix.of fun i => edgeRow p (edges i)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hp, Fintype.card_fin]
  rw [ordinary_rank p (fun i : Subtype incident => edges i.val)]
  refine hcard.trans (ge_of_eq ?_)
  apply LinearIndependent.rank_matrix
  exact hrows.comp (@Subtype.val _ incident) Subtype.val_injective

end VR
