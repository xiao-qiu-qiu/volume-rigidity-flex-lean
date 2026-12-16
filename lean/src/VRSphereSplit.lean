import VRSphereBasic

/-! Stellar subdivision at the midpoint of a marked edge. -/

noncomputable section
namespace VR.Sphere.Mesh

variable {V : Type} [Fintype V] [DecidableEq V] (K : Mesh V)

/-- Replace the new vertex by both endpoints to recover the old carrier. -/
private def carrier (a : Finset (Option V)) : Finset V :=
  if none ∈ a then insert K.i (insert K.j a.eraseNone) else a.eraseNone

private theorem mem_carrier {a : Finset (Option V)} {v : V} :
    v ∈ K.carrier a ↔ some v ∈ a ∨ (none ∈ a ∧ (v = K.i ∨ v = K.j)) := by
  by_cases h : none ∈ a <;> simp [carrier, h]
  tauto

private def splitFaces : Set (Finset (Option V)) :=
  {a | K.carrier a ∈ K.faces ∧ (some K.i ∉ a ∨ some K.j ∉ a)}

private theorem splitSmall (a : Finset (Option V)) (ha : a ∈ K.splitFaces) : a.card ≤ 3 := by
  have hc := K.small _ ha.1
  by_cases h : none ∈ a
  · have hsub : a.eraseNone ⊆ K.carrier a :=
      fun _ hv => K.mem_carrier.mpr (.inl (Finset.mem_eraseNone.mp hv))
    have hlt : a.eraseNone ⊂ K.carrier a := by
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      rcases ha.2 with hi | hj
      · exact ⟨K.i, K.mem_carrier.mpr (.inr ⟨h, .inl rfl⟩), mt Finset.mem_eraseNone.mp hi⟩
      · exact ⟨K.j, K.mem_carrier.mpr (.inr ⟨h, .inr rfl⟩), mt Finset.mem_eraseNone.mp hj⟩
    have := Finset.card_lt_card hlt
    rw [Finset.card_eraseNone_of_mem h] at this
    omega
  · simpa [carrier, h, Finset.card_eraseNone_of_notMem h] using hc

private theorem splitClosed (a : Finset (Option V)) (ha : a ∈ K.splitFaces)
    (b : Finset (Option V)) (hba : b ⊆ a) : b ∈ K.splitFaces := by
  refine ⟨K.closed _ ha.1 _ ?_, ha.2.imp (mt (@hba _)) (mt (@hba _))⟩
  intro v hv
  rw [mem_carrier] at hv ⊢
  exact hv.imp (@hba _) (fun h => ⟨hba h.1, h.2⟩)

private theorem splitVertices (v : Option V) : {v} ∈ K.splitFaces := by
  cases v with
  | none =>
    have h : K.carrier {none} = {K.i, K.j} := by ext; simp [mem_carrier]
    exact ⟨h.symm ▸ K.edge, .inl (by simp)⟩
  | some v =>
    have h : K.carrier {some v} = {v} := by ext; simp [mem_carrier]
    refine ⟨h.symm ▸ K.vertices v, ?_⟩
    by_cases hv : K.i = v
    · exact .inr (by simp [← hv, K.ne.symm])
    · exact .inl (by simp [hv])

private theorem splitEdge : {some K.i, none} ∈ K.splitFaces := by
  have h : K.carrier {some K.i, none} = {K.i, K.j} := by
    ext v
    simp [mem_carrier]
  exact ⟨h.symm ▸ K.edge, .inr (by simp [K.ne.symm])⟩

/-- Transfer twice the smaller endpoint coordinate to the midpoint. -/
private def liftPoint (x : V → ℝ) : Option V → ℝ
  | none => 2 * min (x K.i) (x K.j)
  | some v => x v - (if v = K.i then min (x K.i) (x K.j) else 0)
    - (if v = K.j then min (x K.i) (x K.j) else 0)

private def projectPoint (y : Option V → ℝ) (v : V) : ℝ :=
  y (some v) + (if v = K.i then y none / 2 else 0) + (if v = K.j then y none / 2 else 0)

private theorem lift_mem (x : realization K.faces) :
    K.liftPoint x.val ∈ realization K.splitFaces := by
  obtain ⟨hx, hsum, a, ha, hz⟩ := x.property
  let b := Finset.univ.filter fun v => K.liftPoint x.val v ≠ 0
  have hb (v) : v ∈ b ↔ K.liftPoint x.val v ≠ 0 := by simp [b]
  refine ⟨?_, ?_, b, ⟨K.closed a ha _ ?_, ?_⟩, ?_⟩
  · rintro (_ | v)
    · exact mul_nonneg (by norm_num) (le_min (hx _) (hx _))
    · by_cases hi : v = K.i
      · simp [liftPoint, hi, K.ne]
      by_cases hj : v = K.j
      · simp [liftPoint, hj, K.ne.symm]
      simp [liftPoint, hi, hj, hx]
  · rw [Fintype.sum_option]
    simp [liftPoint, Finset.sum_sub_distrib, hsum]
    ring
  · intro v hv
    by_contra h
    have hmin : v = K.i ∨ v = K.j → min (x.val K.i) (x.val K.j) = 0 := by
      rintro (rfl | rfl)
      · rw [hz _ h, min_eq_left (hx _)]
      · rw [hz _ h, min_eq_right (hx _)]
    rcases K.mem_carrier.mp hv with hv | ⟨hn, he⟩
    · apply (hb _).mp hv
      by_cases he : v = K.i ∨ v = K.j
      · simp [liftPoint, hz v h, hmin he]
      · simp [liftPoint, hz v h, not_or.mp he |>.1, not_or.mp he |>.2]
    · exact (hb _).mp hn (by simp [liftPoint, hmin he])
  · rcases le_total (x.val K.i) (x.val K.j) with hi | hj
    · left
      simp [hb, liftPoint, K.ne, min_eq_left hi]
    · right
      simp [hb, liftPoint, K.ne.symm, min_eq_right hj]
  · intro v hv
    simpa [hb] using hv

private theorem project_mem (y : realization K.splitFaces) :
    K.projectPoint y.val ∈ realization K.faces := by
  obtain ⟨hy, hsum, a, ha, hz⟩ := y.property
  refine ⟨?_, ?_, K.carrier a, ha.1, ?_⟩
  · intro v
    have hn (w : V) : 0 ≤ (if v = w then y.val none / 2 else 0) := by
      split
      · exact div_nonneg (hy _) (by norm_num)
      · exact le_rfl
    exact add_nonneg (add_nonneg (hy _) (hn _)) (hn _)
  · rw [Fintype.sum_option] at hsum
    simp [projectPoint, Finset.sum_add_distrib]
    linarith
  · intro v hv
    rw [mem_carrier, not_or] at hv
    by_cases hn : none ∈ a
    · obtain ⟨hi, hj⟩ := not_or.mp (fun he => hv.2 ⟨hn, he⟩)
      simp [projectPoint, hz _ hv.1, hi, hj]
    · simp [projectPoint, hz _ hv.1, hz _ hn]

private theorem project_lift (x : V → ℝ) : K.projectPoint (K.liftPoint x) = x := by
  funext v
  simp only [projectPoint, liftPoint, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

private theorem lift_project (y : realization K.splitFaces) :
    K.liftPoint (K.projectPoint y.val) = y.val := by
  obtain ⟨hy, _, a, ha, hz⟩ := y.property
  have hm : min (K.projectPoint y.val K.i) (K.projectPoint y.val K.j) = y.val none / 2 := by
    simp only [projectPoint, K.ne, K.ne.symm, ite_true, ite_false, add_zero]
    rcases ha.2 with hi | hj
    · rw [hz _ hi, zero_add, min_eq_left (le_add_of_nonneg_left (hy _))]
    · rw [hz _ hj, zero_add, min_eq_right (le_add_of_nonneg_left (hy _))]
  funext v
  cases v with
  | none => rw [liftPoint, hm]; ring
  | some v =>
    rw [liftPoint, hm, projectPoint]
    ring

private def splitHomeo : realization K.splitFaces ≃ₜ realization K.faces where
  toFun y := ⟨K.projectPoint y.val, K.project_mem y⟩
  invFun x := ⟨K.liftPoint x.val, K.lift_mem x⟩
  left_inv y := Subtype.ext (K.lift_project y)
  right_inv x := Subtype.ext (K.project_lift x.val)
  continuous_toFun := by
    have h : Continuous K.projectPoint := by
      apply continuous_pi
      intro v
      unfold projectPoint
      split_ifs <;> fun_prop
    exact (h.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous K.liftPoint := by
      apply continuous_pi
      rintro (_ | v) <;> simp only [liftPoint]
      · fun_prop
      · split_ifs <;> fun_prop
    exact (h.comp continuous_subtype_val).subtype_mk _

def subdivide : Mesh (Option V) where
  faces := K.splitFaces
  small := K.splitSmall
  closed := K.splitClosed
  vertices := K.splitVertices
  i := some K.i
  j := none
  ne := by simp
  edge := K.splitEdge
  homeo := K.splitHomeo.trans K.homeo

end VR.Sphere.Mesh
