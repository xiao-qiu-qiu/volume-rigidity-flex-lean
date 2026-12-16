import VRHallData
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Sets

/-! Seven-vertex faces and edges of the join, with the matching from `HallReplay.py`. -/

namespace VR

open Finset

def faceSet (i : Fin 52) : Finset (Fin 11) := univ.image (faces i)

def edgeSet (i : Fin 52) : Finset (Fin 11) := univ.image (edges i)

/-- No opposite pair from the octahedron occurs together. -/
def Allowed (s : Finset (Fin 11)) : Prop :=
  ¬ (5 ∈ s ∧ 6 ∈ s) ∧ ¬ (7 ∈ s ∧ 8 ∈ s) ∧ ¬ (9 ∈ s ∧ 10 ∈ s)

instance (s : Finset (Fin 11)) : Decidable (Allowed s) := by
  unfold Allowed
  infer_instance

theorem faces_strictMono : ∀ i, StrictMono (faces i) := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem edges_strictMono : ∀ i, StrictMono (edges i) := by
  simp only [Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem faces_injective (i : Fin 52) : Function.Injective (faces i) :=
  (faces_strictMono i).injective

theorem edges_injective (i : Fin 52) : Function.Injective (edges i) :=
  (edges_strictMono i).injective

theorem faceSet_card (i : Fin 52) : (faceSet i).card = 7 := by
  rw [faceSet, card_image_of_injective _ (faces_injective i), card_univ, Fintype.card_fin]

theorem edgeSet_card (i : Fin 52) : (edgeSet i).card = 2 := by
  rw [edgeSet, card_image_of_injective _ (edges_injective i), card_univ, Fintype.card_fin]

-- Compare adjacent rows in lexicographic order, using the first vertex as the high digit.
private def rowCode {k : Nat} (f : Fin k → Fin 11) : Nat :=
  (List.ofFn f).foldl (fun n v => 11 * n + v.val) 0

private theorem image_injective {k : Nat} {f : Fin 52 → Fin k → Fin 11}
    (hs : ∀ i, StrictMono (f i)) (hr : StrictMono (rowCode ∘ f)) :
    Function.Injective (fun i => univ.image (f i)) := by
  intro i j h
  change univ.image (f i) = univ.image (f j) at h
  have heq : Set.range (f i) = Set.range (f j) := by
    rw [← Fintype.coe_image_univ, ← Fintype.coe_image_univ, h]
  have hrow := ((hs i).range_inj_of_wellFoundedLT (hs j)).mp heq
  exact hr.injective (congrArg rowCode hrow)

theorem faceSet_injective : Function.Injective faceSet := by
  refine image_injective faces_strictMono ?_
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

theorem edgeSet_injective : Function.Injective edgeSet := by
  refine image_injective edges_strictMono ?_
  rw [Fin.strictMono_iff_lt_succ]
  decide +kernel

private def allowedSets (k : Nat) : Finset (Finset (Fin 11)) :=
  (univ.powersetCard k).filter Allowed

private theorem complete_enum {k : Nat} {rows : Fin 52 → Finset (Fin 11)}
    (hinj : Function.Injective rows) (hcard : ∀ i, (rows i).card = k)
    (hok : ∀ i, Allowed (rows i)) (hcount : (allowedSets k).card = 52)
    (s : Finset (Fin 11)) : (∃ i, rows i = s) ↔ s.card = k ∧ Allowed s := by
  have hsub : univ.image rows ⊆ allowedSets k := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard i⟩, hok i⟩
  have heq : univ.image rows = allowedSets k := by
    apply eq_of_subset_of_card_le hsub
    rw [hcount, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hmem : s ∈ univ.image rows ↔ s ∈ allowedSets k := by rw [heq]
  simpa only [allowedSets, mem_image, mem_univ, true_and, mem_filter, mem_powersetCard,
    subset_univ] using hmem

theorem exists_face_iff (s : Finset (Fin 11)) :
    (∃ i, faceSet i = s) ↔ s.card = 7 ∧ Allowed s :=
  complete_enum faceSet_injective faceSet_card (by decide +kernel) (by decide +kernel) s

theorem exists_edge_iff (s : Finset (Fin 11)) :
    (∃ i, edgeSet i = s) ↔ s.card = 2 ∧ Allowed s :=
  complete_enum edgeSet_injective edgeSet_card (by decide +kernel) (by decide +kernel) s

theorem faces_apex : ∀ i, ∃ l : Fin 5, ∀ a : Fin 5, a ≠ l →
    ∃ j, faces i j = a.castLE (by decide) := by
  decide +kernel

-- The two base-52 tables give the matching and the inverse owner map, respectively.
private def matchIndex (i : Fin 52) : Fin 52 :=
  let table := 33531635943595369801896697841608856359992509344862064179869363677964509519071782109507760
  ⟨table / 52 ^ i.val % 52, Nat.mod_lt _ (by decide)⟩

private def ownerIndex (i : Fin 52) : Fin 52 :=
  let table := 103158950977237527811965440950994811599858685239149020238002084878762229909780680471963415
  ⟨table / 52 ^ i.val % 52, Nat.mod_lt _ (by decide)⟩

def perm : Equiv.Perm (Fin 52) where
  toFun := matchIndex
  invFun := ownerIndex
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem perm_spec : ∀ i, edgeSet (perm i) ⊆ faceSet i := by
  decide +kernel

theorem edge_iff_subset_face (s : Finset (Fin 11)) :
    (∃ i, edgeSet i = s) ↔ s.card = 2 ∧ ∃ i, s ⊆ faceSet i := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨edgeSet_card i, perm.symm i, by simpa using perm_spec (perm.symm i)⟩
  · rintro ⟨hs, i, h⟩
    obtain ⟨h56, h78, h9⟩ := ((exists_face_iff _).mp ⟨i, rfl⟩).2
    exact (exists_edge_iff s).mpr ⟨hs, fun p => h56 ⟨h p.1, h p.2⟩,
      fun p => h78 ⟨h p.1, h p.2⟩, fun p => h9 ⟨h p.1, h p.2⟩⟩

end VR
