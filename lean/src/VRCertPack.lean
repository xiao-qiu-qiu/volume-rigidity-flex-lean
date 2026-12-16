import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Basic

/-!
Check an integer linear map on many columns at once. The packed image has
signed digits. To rule out cancellation by carries we bound each digit of
the *difference* from the claimed image strictly by the radix.
-/

namespace VR.Cert

variable {n k : ℕ}

def every (n : ℕ) (f : Fin n → Bool) : Bool :=
  Fin.foldr n (fun i r => f i && r) true

theorem every_iff {f : Fin n → Bool} : every n f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Fin.foldr_succ, Bool.and_eq_true, Fin.forall_fin_succ]
    exact and_congr_right fun _ => ih (f := fun i => f i.succ)

def sumZ (n : ℕ) (f : Fin n → ℤ) : ℤ :=
  Fin.foldr n (fun i r => f i + r) 0

theorem sumZ_eq (f : Fin n → ℤ) : sumZ n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [sumZ, Fin.foldr_succ, Fin.sum_univ_succ, ← ih]
    rfl

def radix : ℕ := 68719476736

def pack (a : Fin n → ℤ) : ℤ := ∑ j, a j * (radix : ℤ) ^ j.val

private theorem pack_succ (a : Fin (n+1) → ℤ) :
    pack a = a 0 + pack (fun j : Fin n => a j.succ) * radix := by
  simp only [pack, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.sum_mul, mul_assoc]

private theorem unpack_zero (a : Fin n → ℤ) (h : pack a = 0)
    (ha : ∀ j, |a j| < (radix : ℤ)) : ∀ j, a j = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack_succ] at h
    have h0 : a 0 = 0 := by
      have hd : (radix : ℤ) ∣ a 0 := by
        rw [eq_neg_of_add_eq_zero_left h]
        exact dvd_neg.mpr (dvd_mul_left ..)
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have hlt := ha 0
      rw [← Int.natCast_natAbs] at hlt
      exact Int.ofNat_lt.mp hlt
    rw [h0, zero_add] at h
    have ht := (mul_eq_zero.mp h).resolve_right (by decide)
    exact Fin.forall_fin_succ.mpr ⟨h0, ih _ ht fun i => ha i.succ⟩

abbrev Velocity (α : Type) := Fin 11 → Fin 8 → α
abbrev LocalRow (k : ℕ) := Fin k → Fin 8 → ℤ

def digit (v : Velocity ℕ) (j : Fin n) : Velocity ℤ :=
  fun a t => ↑(v a t / radix ^ j.val % 1048576)

def wellPacked (n : ℕ) (v : Velocity ℕ) : Bool :=
  every 11 fun a => every 8 fun t =>
    Fin.foldr n (fun j r => v a t / radix ^ j.val % 1048576 + r * radix) 0 == v a t

private theorem horner (f : Fin n → ℕ) :
    (Fin.foldr n (fun j r => f j + r * radix) 0 : ℕ) =
      pack (fun j => (f j : ℤ)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Fin.foldr_succ, pack_succ, Int.natCast_add, Int.natCast_mul, ih]

theorem pack_digit {v : Velocity ℕ} (hv : wellPacked n v = true) (a : Fin 11) (t : Fin 8) :
    pack (fun j : Fin n => digit v j a t) = v a t := by
  have h := eq_of_beq (every_iff.mp (every_iff.mp hv a) t)
  unfold digit
  rw [← horner (fun j : Fin n => v a t / radix ^ j.val % 1048576), h]

def response (f : Fin (k+1) → Fin 11) (x : LocalRow k) (v : Velocity ℤ) : ℤ :=
  sumZ k fun a => sumZ 8 fun t => x a t * (v (f a.succ) t - v (f 0) t)

private theorem pack_sum {m : ℕ} (g : Fin m → Fin n → ℤ) :
    pack (fun j => ∑ i, g i j) = ∑ i, pack (g i) := by
  simp only [pack, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem pack_response {v : Velocity ℕ} (hv : wellPacked n v = true)
    (f : Fin (k+1) → Fin 11) (x : LocalRow k) :
    pack (fun j : Fin n => response f x (digit v j)) =
      response f x (fun a t => ↑(v a t)) := by
  simp only [response, sumZ_eq]
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [pack_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← pack_digit hv (f a.succ) t, ← pack_digit hv (f 0) t]
  simp only [pack, mul_assoc, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem abs_diff (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

private theorem sum_bound {m : ℕ} (g : Fin m → ℤ) (b : ℤ) (h : ∀ i, |g i| ≤ b) :
    |∑ i, g i| ≤ m * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private theorem response_bound {f : Fin (k+1) → Fin 11} {x : LocalRow k}
    (hk : k ≤ 6) (hx : ∀ a t, |x a t| ≤ 128) (v : Velocity ℕ) (j : Fin n) :
    |response f x (digit v j)| ≤ 12884901888 := by
  simp only [response, sumZ_eq]
  refine (sum_bound _ (8 * 268435456) ?_).trans ?_
  · intro a
    refine sum_bound _ 268435456 ?_
    intro t
    rw [abs_mul]
    have hd (u : Fin 11) : |digit v j u t| ≤ 1048576 := by
      simp only [digit, Int.abs_natCast]
      exact_mod_cast (Nat.mod_lt (v u t / radix ^ j.val) (by decide : 0 < 1048576)).le
    have ht := (abs_diff _ _).trans (add_le_add (hd (f a.succ)) (hd (f 0)))
    exact mul_le_mul (hx a t) ht (abs_nonneg _) (by decide)
  · omega

/-- A single integer equality certifies an entire row of a scaled identity. -/
theorem response_diagonal {v : Velocity ℕ} (hv : wellPacked n v = true)
    {f : Fin (k+1) → Fin 11} {x : LocalRow k} (hk : k ≤ 6)
    (hx : ∀ a t, |x a t| ≤ 128) {d : ℤ} (hd : |d| ≤ 1024) (i : Fin n)
    (h : response f x (fun a t => ↑(v a t)) = d * (radix : ℤ) ^ i.val) :
    ∀ j : Fin n, response f x (digit v j) = if i = j then d else 0 := by
  let a (j : Fin n) := response f x (digit v j) - if i = j then d else 0
  have hz : pack a = 0 := by
    have hdiag : pack (fun j : Fin n => if i = j then d else 0) = d * (radix : ℤ) ^ i.val := by
      simp [pack, ite_mul]
    rw [← sub_eq_zero, ← hdiag, ← pack_response hv] at h
    simpa only [a, pack, sub_mul, Finset.sum_sub_distrib] using h
  have hb (j : Fin n) : |a j| < (radix : ℤ) := by
    refine (abs_diff _ _).trans_lt ?_
    have h1 := response_bound (f := f) hk hx v j
    have h2 : |if i = j then d else 0| ≤ (1024 : ℤ) := by split <;> simp [hd]
    exact (add_le_add h1 h2).trans_lt (by decide)
  exact fun j => sub_eq_zero.mp (unpack_zero a hz hb j)

end VR.Cert
