import VRCertPack

/-! Integer checks for a simplex. With D the difference matrix, store a
scaled inverse W of the Gram matrix and put X = W D. Check X Dᵀ = c I
and the action of X on packed vertex velocities. -/

namespace VR.Cert

variable {k n : ℕ}

abbrev Weight (k : ℕ) := Fin k → Fin k → ℤ

def delta (p : Velocity ℤ) (f : Fin (k+1) → Fin 11) : LocalRow k :=
  fun a t => p (f a.succ) t - p (f 0) t

def coeff (p : Velocity ℤ) (f : Fin (k+1) → Fin 11) (w : Weight k) : LocalRow k :=
  fun a t => sumZ k fun b => w a b * delta p f b t

def gramOK (p : Velocity ℤ) (f : Fin (k+1) → Fin 11) (x : LocalRow k) (c : ℤ) : Bool :=
  (c != 0) && every k fun a => every k fun b =>
    (sumZ 8 fun t => x a t * delta p f b t) == if a = b then c else 0

def checkRow (p : Velocity ℤ) (f : Fin (k+1) → Fin 11) (w : Weight k) (c : ℤ)
    (v : Velocity ℕ) (d : ℤ) (i : Fin n) : Bool :=
  let x := coeff p f w
  gramOK p f x c &&
    (every k fun a => every 8 fun t => (x a t).natAbs ≤ 128) &&
    (response f x (fun a t => ↑(v a t)) == d * ↑(radix ^ i.val))

end VR.Cert
