import VRSphereOct
import VRSphereSplit

/-! A triangulated two-sphere on every prescribed number of vertices from six onwards. -/

namespace VR
open Sphere

private theorem mesh_exists (n : ℕ) (hn : 6 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      Fintype.card V = n ∧ Nonempty (Mesh V) := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨Signed, inferInstance, inferInstance, by simp [Signed], ⟨octahedron⟩⟩
  | succ n _ ih =>
    obtain ⟨V, f, dec, h, ⟨K⟩⟩ := ih
    exact ⟨Option V, inferInstance, inferInstance, by rw [Fintype.card_option, h],
      ⟨K.subdivide⟩⟩

/-- Starting with the octahedron, repeatedly bisect a marked edge, then label by `Fin n`. -/
theorem sphere_exists (n : ℕ) (hn : 6 ≤ n) :
    ∃ S : Set (Finset (Fin n)), (∀ a ∈ S, a.card ≤ 3) ∧
      (∀ a ∈ S, ∀ b ⊆ a, b ∈ S) ∧ (∀ i : Fin n, {i} ∈ S) ∧
      Nonempty (({x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
        ∃ a ∈ S, ∀ i, i ∉ a → x i = 0} : Set (Fin n → ℝ)) ≃ₜ
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨V, f, dec, h, ⟨K⟩⟩ := mesh_exists n hn
  let e := Fintype.equivFinOfCardEq h
  refine ⟨relabel e K.faces, ?_, ?_, ?_, ⟨(relabelHomeo e K.faces).trans K.homeo⟩⟩
  · intro a ha
    simpa using K.small (a.map e.symm.toEmbedding) ha
  · intro a ha b hba
    exact K.closed _ ha _ (Finset.map_subset_map.mpr hba)
  · intro i
    change Finset.map e.symm.toEmbedding {i} ∈ K.faces
    rw [Finset.map_singleton]
    exact K.vertices _

end VR
