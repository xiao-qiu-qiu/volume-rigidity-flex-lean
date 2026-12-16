import VRSphereBasic

/-! The boundary of the octahedron in signed barycentric coordinates. -/

noncomputable section
namespace VR.Sphere

private def mass (x : Space) : ℝ := ∑ k, |x k|

private theorem mass_continuous : Continuous mass := by
  unfold mass
  exact continuous_finsetSum _ fun k _ => (PiLp.continuous_apply _ _ k).abs

private theorem mass_smul (c : ℝ) (x : Space) : mass (c • x) = |c| * mass x := by
  simp [mass, PiLp.smul_apply, abs_mul, Finset.mul_sum]

private theorem mass_pos {x : Space} (hx : x ≠ 0) : 0 < mass x := by
  by_contra! h
  have hz : mass x = 0 := le_antisymm h (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply hx
  ext k
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => abs_nonneg (x i))).mp hz k (Finset.mem_univ k))

private def boundary := {x : Space | mass x = 1}

private theorem boundary_ne (x : boundary) : x.val ≠ 0 := by
  have hx : mass x.val = 1 := x.property
  intro h
  simp [h, mass] at hx

private theorem sphere_norm (x : UnitSphere) : ‖x.val‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp x.property

private theorem sphere_mass (x : UnitSphere) : 0 < mass x.val :=
  mass_pos (norm_ne_zero_iff.mp (by rw [sphere_norm]; exact one_ne_zero))

/-- Radial rescaling between the ℓ¹ and Euclidean unit spheres. -/
private def radial : boundary ≃ₜ UnitSphere where
  toFun x := ⟨‖x.val‖⁻¹ • x.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr
        (boundary_ne x))]⟩
  invFun x := ⟨(mass x.val)⁻¹ • x.val, by
    change mass _ = 1
    rw [mass_smul, abs_of_pos (inv_pos.mpr (sphere_mass x)), inv_mul_cancel₀ (sphere_mass x).ne']⟩
  left_inv x := by
    apply Subtype.ext
    change (mass (‖x.val‖⁻¹ • x.val))⁻¹ • ‖x.val‖⁻¹ • x.val = x.val
    have hx : mass x.val = 1 := x.property
    rw [mass_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hx, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (boundary_ne x)), one_smul]
  right_inv x := by
    apply Subtype.ext
    change ‖(mass x.val)⁻¹ • x.val‖⁻¹ • (mass x.val)⁻¹ • x.val = x.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sphere_mass x)), sphere_norm,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (sphere_mass x).ne', one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.mpr (boundary_ne x)).smul
      continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((mass_continuous.comp continuous_subtype_val).inv₀ fun x => (sphere_mass x).ne').smul
      continuous_subtype_val

abbrev Signed := Fin 3 ⊕ Fin 3

private def octFaces : Set (Finset Signed) :=
  {a | ∀ k : Fin 3, Sum.inl k ∉ a ∨ Sum.inr k ∉ a}

private theorem octSmall (a : Finset Signed) (ha : a ∈ octFaces) : a.card ≤ 3 := by
  suffices a.card ≤ (Finset.univ : Finset (Fin 3)).card by simpa using this
  apply Finset.card_le_card_of_injOn (Sum.elim id id) (fun _ _ => Finset.mem_univ _)
  rintro (i | i) hi (j | j) hj h <;> change i = j at h <;> subst j
  · rfl
  · exact ((ha i).elim (fun h => h hi) (fun h => h hj)).elim
  · exact ((ha i).elim (fun h => h hj) (fun h => h hi)).elim
  · rfl

private def decode (x : Signed → ℝ) : Space :=
  WithLp.toLp 2 fun k => x (.inl k) - x (.inr k)

private def encode (z : Space) : Signed → ℝ :=
  Sum.elim (fun k => max (z k) 0) (fun k => max (-z k) 0)

private theorem disjointSigns (x : realization octFaces) (k : Fin 3) :
    x.val (.inl k) = 0 ∨ x.val (.inr k) = 0 := by
  obtain ⟨a, ha, hz⟩ := x.property.2.2
  exact (ha k).imp (hz _) (hz _)

private theorem decode_mem (x : realization octFaces) : decode x.val ∈ boundary := by
  have h := x.property.2.1
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h
  change (∑ k : Fin 3, |x.val (.inl k) - x.val (.inr k)|) = 1
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  rcases disjointSigns x k with hk | hk
  · rw [hk, zero_sub, abs_neg, abs_of_nonneg (x.property.1 _), zero_add]
  · rw [hk, sub_zero, abs_of_nonneg (x.property.1 _), add_zero]

private theorem encode_mem (z : boundary) : encode z.val ∈ realization octFaces := by
  refine ⟨?_, ?_, Finset.univ.filter (fun v => encode z.val v ≠ 0), ?_, ?_⟩
  · rintro (k | k) <;> exact le_max_right _ _
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hz : (∑ k, |z.val k|) = 1 := z.property
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hz
    change max (z.val k) 0 + max (-z.val k) 0 = |z.val k|
    rcases le_total 0 (z.val k) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · intro k
    rcases le_total (z.val k) 0 with h | h
    · exact .inl fun hv => (Finset.mem_filter.mp hv).2 (max_eq_right h)
    · exact .inr fun hv => (Finset.mem_filter.mp hv).2 (max_eq_right (neg_nonpos.mpr h))
  · intro v hv
    simpa using hv

private def signedCoords : realization octFaces ≃ₜ boundary where
  toFun x := ⟨decode x.val, decode_mem x⟩
  invFun z := ⟨encode z.val, encode_mem z⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    rcases v with k | k <;>
      rcases disjointSigns x k with hk | hk <;>
      simp [encode, decode, hk, max_eq_left (x.property.1 _),
        max_eq_right (neg_nonpos.mpr (x.property.1 _))]
  right_inv z := by
    apply Subtype.ext
    ext k
    change max (z.val k) 0 - max (-z.val k) 0 = z.val k
    rcases le_total 0 (z.val k) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  continuous_toFun := by
    have h : Continuous decode :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k =>
        (continuous_apply (Sum.inl k : Signed)).sub (continuous_apply (Sum.inr k : Signed)))
    exact (h.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous encode := by
      apply continuous_pi
      rintro (k | k)
      · exact (PiLp.continuous_apply _ _ k).max continuous_const
      · exact (PiLp.continuous_apply _ _ k).neg.max continuous_const
    exact (h.comp continuous_subtype_val).subtype_mk _

def octahedron : Mesh Signed where
  faces := octFaces
  small := octSmall
  closed _ ha _ hba k := (ha k).imp (mt (@hba _)) (mt (@hba _))
  vertices v := by
    intro k
    cases v <;> simp
  i := .inl 0
  j := .inl 1
  ne := by decide
  edge := by intro k; right; simp
  homeo := signedCoords.trans radial

end VR.Sphere
