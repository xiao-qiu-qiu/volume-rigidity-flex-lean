import VRHallUpper
import VRHallSubset
import VRCert
import VRGeneric

/-! Genericity both over the rationals and on a dense open set of real placements. -/

noncomputable section
namespace VR
open Matrix Module Finset

def ordinary (I : Type) (E : I → Fin 2 → Fin 11) (p : HallSpace) :=
  finrank ℝ (LinearMap.range (fderiv ℝ (fun q : HallSpace =>
    fun i => sq q (E i 0) (E i 1) / 2) p).toLinearMap)

def volumeRank (I : Type) (F : I → Fin 7 → Fin 11) (p : HallSpace) :=
  finrank ℝ (LinearMap.range (fderiv ℝ (fun q : HallSpace =>
    fun i => vol q (F i) / ((Nat.factorial 6 : ℝ)^2)) p).toLinearMap)

theorem ordinary_eq (I : Type) (E : I → Fin 2 → Fin 11) (p : HallSpace) :
    ordinary I E p = (Matrix.of fun i => edgeRow p (E i)).rank :=
  ordinary_rank p E

theorem volumeRank_eq (I : Type) (F : I → Fin 7 → Fin 11) (p : HallSpace) :
    volumeRank I F p = (Matrix.of fun i => faceRow p (F i)).rank :=
  volume_rank p F

def maximal (p : HallSpace) : Prop :=
  ordinary (Fin 52) edges p = 52 ∧ volumeRank (Fin 52) faces p = 47

theorem upper_bounds (p : HallSpace) :
    ordinary (Fin 52) edges p ≤ 52 ∧ volumeRank (Fin 52) faces p ≤ 47 := by
  rw [ordinary_eq, volumeRank_eq]
  exact ⟨by simpa only [Fintype.card_fin] using
    rank_le_card_height (Matrix.of fun i => edgeRow p (edges i)), hall_upper_all p⟩

theorem maximal_iff (p : HallSpace) :
    maximal p ↔ 52 ≤ (Matrix.of fun i => edgeRow p (edges i)).rank ∧
      47 ≤ (Matrix.of fun i => faceRow p (faces i)).rank := by
  rw [maximal, ← ordinary_eq (Fin 52) edges, ← volumeRank_eq (Fin 52) faces]
  exact and_congr ⟨fun h => h.ge, le_antisymm (upper_bounds p).1⟩
    ⟨fun h => h.ge, le_antisymm (upper_bounds p).2⟩

theorem generic_maximal (p : HallSpace)
    (hp : AlgebraicIndependent ℚ (fun x : Fin 11 × Fin 8 => p x.1 x.2)) :
    maximal p := by
  obtain ⟨q, he, hf⟩ := rank_witness
  exact (maximal_iff p).mpr ⟨he.trans (edgeRow_rank_le_of_algebraicIndependent hp q edges),
    hf.trans (faceRow_rank_le_of_algebraicIndependent hp q faces)⟩

private theorem simultaneous {V : Type} [Fintype V] [DecidableEq V] {n d k : ℕ}
    (e : Fin n → Fin 2 → V) (f : Fin n → Fin (k+1) → V) (a b : ℕ)
    (M : (V → Fin d → ℝ) → Prop)
    (hM : ∀ p, M p ↔ a ≤ (Matrix.of fun i => edgeRow p (e i)).rank ∧
      b ≤ (Matrix.of fun i => faceRow p (f i)).rank)
    (hw : ∃ p, M p) : IsOpen {p | M p} ∧ Dense {p | M p} := by
  let E := fun p : V → Fin d → ℝ => Matrix.of fun i => edgeRow p (e i)
  let F := fun p : V → Fin d → ℝ => Matrix.of fun i => faceRow p (f i)
  obtain ⟨p, hp⟩ := hw
  obtain ⟨he, hf⟩ := (hM p).mp hp
  obtain ⟨oe, de⟩ := generic_rank E (fun i j => analyticOnNhd_edgeRow (e i) j) a ⟨p, he⟩
  obtain ⟨of', df⟩ := generic_rank F (fun i j => analyticOnNhd_faceRow (f i) j) b ⟨p, hf⟩
  have hs : {p | M p} = {p | a ≤ (E p).rank} ∩ {p | b ≤ (F p).rank} :=
    Set.ext hM
  rw [hs]
  exact ⟨oe.inter of', de.inter_of_isOpen_left df oe⟩

theorem maximal_open_dense : IsOpen {p | maximal p} ∧ Dense {p | maximal p} := by
  obtain ⟨p, hp⟩ := exists_algebraicIndependent (Fin 11) 8
  exact simultaneous edges faces 52 47 maximal maximal_iff ⟨p, generic_maximal p hp⟩

theorem matched_rank (p : HallSpace) (hp : maximal p) :
    IsGreatest {m : ℕ | ∃ a b : Fin m ↪ Fin 52,
      (∀ i, edgeSet (b i) ⊆ faceSet (a i)) ∧ ordinary (Fin m) (fun i => edges (b i)) p = m} 52 := by
  constructor
  · refine ⟨perm.symm.toEmbedding, Function.Embedding.refl _, ?_, hp.1⟩
    intro i
    simpa using perm_spec (perm.symm i)
  · rintro m ⟨a, _⟩
    simpa using Fintype.card_le_of_injective a a.injective

end VR
