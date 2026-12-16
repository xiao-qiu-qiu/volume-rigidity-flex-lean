import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Basic.Real.Basic

/-! Coordinate conventions for labelled simplices and their measurements. -/

noncomputable section
namespace VR

open Matrix

variable {V : Type} {d k : ℕ}

def diff (p : V → Fin d → ℝ) (f : Fin (k+1) → V) : Matrix (Fin k) (Fin d) ℝ :=
  .of fun i j => p (f i.succ) j - p (f 0) j

def vol (p : V → Fin d → ℝ) (f : Fin (k+1) → V) : ℝ :=
  ((diff p f) * (diff p f)ᵀ).det

def sq (p : V → Fin d → ℝ) (i j : V) : ℝ :=
  ∑ t, (p i t - p j t)^2

def edgeRow [DecidableEq V] (p : V → Fin d → ℝ) (e : Fin 2 → V) (x : V × Fin d) : ℝ :=
  ((if e 0 = x.1 then (1 : ℝ) else 0) - (if e 1 = x.1 then (1 : ℝ) else 0)) *
    (p (e 0) x.2 - p (e 1) x.2)

def faceRow [DecidableEq V] (p : V → Fin d → ℝ) (f : Fin (k+1) → V) (x : V × Fin d) : ℝ :=
  ∑ i : Fin k, ((if f i.succ = x.1 then (1 : ℝ) else 0) -
    (if f 0 = x.1 then (1 : ℝ) else 0)) *
    (((diff p f * (diff p f)ᵀ).adjugate * diff p f) i x.2)

end VR
