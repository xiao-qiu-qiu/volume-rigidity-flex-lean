import VRJac

/-! Jacobian ranks for squared simplex volumes and half squared edge lengths. -/

namespace VR

variable {I : Type}

private theorem range_fderiv_div {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → I → ℝ) (p : E) {c : ℝ} (hc : c ≠ 0)
    (hg : ∀ i, DifferentiableAt ℝ (fun q => g q i) p) :
    LinearMap.range (fderiv ℝ (fun q i => g q i / c) p).toLinearMap =
      LinearMap.range (fderiv ℝ g p).toLinearMap := by
  have scale : (fun q i => g q i / c) = c⁻¹ • g := by
    funext q i
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  have deriv : HasFDerivAt (c⁻¹ • g) (c⁻¹ • fderiv ℝ g p) p := by
    have h : DifferentiableAt ℝ g p := differentiableAt_pi.mpr hg
    exact hasFDerivAt_pi'' fun i =>
      (hasFDerivAt_pi'.mp h.hasFDerivAt i).const_smul c⁻¹
  rw [scale, deriv.fderiv]
  exact LinearMap.range_smul (fderiv ℝ g p).toLinearMap c⁻¹ (inv_ne_zero hc)

variable {d k : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The squared simplex volume is the Gram determinant divided by `(k!)²`. -/
theorem volume_rank (p : V → Fin d → ℝ) (f : I → Fin (k+1) → V) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : V → Fin d → ℝ => fun i => vol q (f i) / ((k.factorial : ℝ)^2))
        p).toLinearMap) =
      (Matrix.of fun i => faceRow p (f i)).rank := by
  have hc : (k.factorial : ℝ)^2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [range_fderiv_div (fun q i => vol q (f i)) p hc (fun i => differentiable_vol (f i) p),
    face_rank]

/-- Half squared edge lengths give the ordinary rigidity matrix. -/
theorem ordinary_rank (p : V → Fin d → ℝ) (e : I → Fin 2 → V) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : V → Fin d → ℝ => fun i => sq q (e i 0) (e i 1) / 2)
        p).toLinearMap) =
      (Matrix.of fun i => edgeRow p (e i)).rank := by
  rw [range_fderiv_div (fun q i => sq q (e i 0) (e i 1)) p two_ne_zero
    (fun i => differentiable_sq (e i 0) (e i 1) p), edge_rank]

end VR
