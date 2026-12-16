import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Barycentric realizations of triangular complexes with a distinguished edge. -/

noncomputable section
namespace VR.Sphere

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev UnitSphere := Metric.sphere (0 : Space) 1

variable {V W : Type} [Fintype V] [Fintype W]

def realization (S : Set (Finset V)) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ a ∈ S, ∀ i, i ∉ a → x i = 0}

/-- Retain one edge for the next subdivision. -/
structure Mesh (V : Type) [Fintype V] [DecidableEq V] where
  faces : Set (Finset V)
  small : ∀ a ∈ faces, a.card ≤ 3
  closed : ∀ a ∈ faces, ∀ b ⊆ a, b ∈ faces
  vertices : ∀ v : V, {v} ∈ faces
  i : V
  j : V
  ne : i ≠ j
  edge : {i, j} ∈ faces
  homeo : realization faces ≃ₜ UnitSphere

def relabel (e : V ≃ W) (S : Set (Finset V)) : Set (Finset W) :=
  {a | a.map e.symm.toEmbedding ∈ S}

def relabelHomeo (e : V ≃ W) (S : Set (Finset V)) :
    realization (relabel e S) ≃ₜ realization S where
  toFun x := ⟨fun v => x.val (e v), by
    obtain ⟨hx, hsum, a, ha, hzero⟩ := x.property
    refine ⟨fun v => hx _, (e.sum_comp x.val).trans hsum, a.map e.symm.toEmbedding, ha, ?_⟩
    intro v hv
    exact hzero _ (by simpa using hv)⟩
  invFun x := ⟨fun w => x.val (e.symm w), by
    obtain ⟨hx, hsum, a, ha, hzero⟩ := x.property
    refine ⟨fun w => hx _, (e.symm.sum_comp x.val).trans hsum, a.map e.toEmbedding, ?_, ?_⟩
    · change (a.map e.toEmbedding).map e.symm.toEmbedding ∈ S
      have h : (a.map e.toEmbedding).map e.symm.toEmbedding = a := by ext; simp
      exact h.symm ▸ ha
    · intro w hw
      exact hzero _ (by simpa using hw)⟩
  left_inv x := by ext w; simp
  right_inv x := by ext v; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    have hv : Continuous (fun x : W → ℝ => x (e v)) := continuous_apply _
    exact hv.comp (show Continuous (fun x : realization (relabel e S) => x.val) from
      continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    have hw : Continuous (fun x : V → ℝ => x (e.symm w)) := continuous_apply _
    exact hw.comp (show Continuous (fun x : realization S => x.val) from continuous_subtype_val)

end VR.Sphere
