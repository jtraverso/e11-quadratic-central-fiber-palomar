module

public import E11Paper1.SmoothConeFaceCoherence
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Geometric intersections of the certified smooth local cones

The cones below are actual nonnegative real spans in the same declared
common-parity lattice used by the literal ring maps. Strict support
certificates force coefficients of nonshared rays to vanish on overlaps.
This identifies local cone intersections, not the coverage or gluing of the
manuscript family or transitions between different original sectors.
-/

def smoothRealRay (r : SmoothRay) : Fin 4 → ℝ :=
  fun k => (smoothRelativeRayCoord r k : ℝ)

def smoothRealRayCombination (a : SmoothRay → ℝ) : Fin 4 → ℝ :=
  ∑ r, a r • smoothRealRay r

def smoothRealRayCone (rays : Finset SmoothRay) : Set (Fin 4 → ℝ) :=
  {x | ∃ a : SmoothRay → ℝ, (∀ r, 0 ≤ a r) ∧
    (∀ r, r ∉ rays → a r = 0) ∧ smoothRealRayCombination a = x}

def smoothRealCellCone (c : SmoothCell) : Set (Fin 4 → ℝ) :=
  smoothRealRayCone (Finset.univ.image c)

def smoothRealSupport (s : SmoothSupport) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, (∑ l, (s l : ℝ) *
    (smoothDeclaredLatticeBasisMatrix l k : ℝ)) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp [← mul_assoc, mul_left_comm a, Finset.mul_sum]

theorem smoothRealSupport_apply_ray (s : SmoothSupport) (r : SmoothRay) :
    smoothRealSupport s (smoothRealRay r) = (smoothSupportValue s r : ℝ) := by
  have hrec (l : Fin 4) :
      ∑ k, (smoothDeclaredLatticeBasisMatrix l k : ℝ) *
        (smoothRelativeRayCoord r k : ℝ) = (smoothScaledCoord r l : ℝ) := by
    have hint := congrFun (smoothRelativeRayCoord_reconstruct r) l
    change (∑ k, smoothDeclaredLatticeBasisMatrix l k *
      smoothRelativeRayCoord r k) = smoothScaledCoord r l at hint
    exact_mod_cast hint
  change (∑ k, (∑ l, (s l : ℝ) *
    (smoothDeclaredLatticeBasisMatrix l k : ℝ)) *
      (smoothRelativeRayCoord r k : ℝ)) = _
  calc
    _ = ∑ l, (s l : ℝ) * (∑ k, (smoothDeclaredLatticeBasisMatrix l k : ℝ) *
        (smoothRelativeRayCoord r k : ℝ)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = ∑ l, (s l : ℝ) * (smoothScaledCoord r l : ℝ) := by simp only [hrec]
    _ = (smoothSupportValue s r : ℝ) := by simp [smoothSupportValue]

theorem smoothRealRayCone_mono {a b : Finset SmoothRay} (hab : a ⊆ b) :
    smoothRealRayCone a ⊆ smoothRealRayCone b := by
  rintro x ⟨v, hv, hz, hx⟩
  exact ⟨v, hv, fun r hr => hz r (fun hra => hr (hab hra)), hx⟩

theorem smoothRealRay_mem_cone {rays : Finset SmoothRay} {r : SmoothRay}
    (hr : r ∈ rays) : smoothRealRay r ∈ smoothRealRayCone rays := by
  refine ⟨Pi.single r 1, ?_, ?_, ?_⟩
  · intro q
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · intro q hq
    have hqr : q ≠ r := by intro h; subst q; exact hq hr
    simp [hqr]
  · simp [smoothRealRayCombination, Pi.single_apply]

theorem smoothSupport_real_eq_iff {w : SmoothWeights} {s : SmoothSupport}
    {c : SmoothCell} (h : SupportsSmoothExactly w s c) (r : SmoothRay) :
    smoothRealSupport s (smoothRealRay r) = ((2 * w r : ℤ) : ℝ) ↔
      r ∈ Finset.univ.image c := by
  rw [smoothRealSupport_apply_ray, Int.cast_inj]
  constructor
  · intro hr
    obtain ⟨j, hj⟩ := h.2.2 r hr
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  · intro hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact h.1 j

theorem smoothSupport_real_le {w : SmoothWeights} {s : SmoothSupport}
    {c : SmoothCell} (h : SupportsSmoothExactly w s c) (r : SmoothRay) :
    smoothRealSupport s (smoothRealRay r) ≤ ((2 * w r : ℤ) : ℝ) := by
  rw [smoothRealSupport_apply_ray]
  exact_mod_cast h.2.1 r

theorem smoothSupport_weight_sum {w : SmoothWeights} {s : SmoothSupport}
    {c : SmoothCell} (h : SupportsSmoothExactly w s c)
    (a : SmoothRay → ℝ) (hz : ∀ r, r ∉ Finset.univ.image c → a r = 0) :
    smoothRealSupport s (smoothRealRayCombination a) =
      ∑ r, a r * ((2 * w r : ℤ) : ℝ) := by
  simp only [smoothRealRayCombination, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r ∈ Finset.univ.image c
  · rw [(smoothSupport_real_eq_iff h r).2 hr]
  · rw [hz r hr, zero_mul, zero_mul]

/-- No combinatorial intersection premise: the strict support certificates
alone force the equality of the actual real cones. -/
theorem smoothRealCellCone_inter {w : SmoothWeights}
    {c d : SmoothCell} {sc sd : SmoothSupport}
    (hc : SupportsSmoothExactly w sc c) (hd : SupportsSmoothExactly w sd d) :
    smoothRealCellCone c ∩ smoothRealCellCone d =
      smoothRealRayCone (Finset.univ.image c ∩ Finset.univ.image d) := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨a, ha, hza, hxa⟩, ⟨b, hb, hzb, hxb⟩⟩
    have hca : smoothRealSupport sc x =
        ∑ r, a r * ((2 * w r : ℤ) : ℝ) := by
      rw [← hxa]
      exact smoothSupport_weight_sum hc a hza
    have hdb : smoothRealSupport sd x =
        ∑ r, b r * ((2 * w r : ℤ) : ℝ) := by
      rw [← hxb]
      exact smoothSupport_weight_sum hd b hzb
    have hdc : smoothRealSupport sd x ≤ smoothRealSupport sc x := by
      rw [hca, ← hxa]
      simp only [smoothRealRayCombination, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (smoothSupport_real_le hd r) (ha r)
    have hcd : smoothRealSupport sc x ≤ smoothRealSupport sd x := by
      rw [hdb, ← hxb]
      simp only [smoothRealRayCombination, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (smoothSupport_real_le hc r) (hb r)
    have heq : smoothRealSupport sc x = smoothRealSupport sd x :=
      le_antisymm hcd hdc
    have hslack :
        ∑ r, a r * (((2 * w r : ℤ) : ℝ) -
          smoothRealSupport sd (smoothRealRay r)) = 0 := by
      rw [Finset.sum_congr rfl (fun r _ => mul_sub _ _ _),
        Finset.sum_sub_distrib, ← hca]
      have hmap : ∑ r, a r * smoothRealSupport sd (smoothRealRay r) =
          smoothRealSupport sd x := by
        rw [← hxa]
        simp [smoothRealRayCombination]
      rw [hmap, heq, sub_self]
    have hnonneg : ∀ r ∈ (Finset.univ : Finset SmoothRay),
        0 ≤ a r * (((2 * w r : ℤ) : ℝ) -
          smoothRealSupport sd (smoothRealRay r)) := by
      intro r _
      exact mul_nonneg (ha r) (sub_nonneg.mpr (smoothSupport_real_le hd r))
    refine ⟨a, ha, ?_, hxa⟩
    intro r hr
    by_cases hrc : r ∈ Finset.univ.image c
    · have hrd : r ∉ Finset.univ.image d :=
        fun h => hr (Finset.mem_inter.mpr ⟨hrc, h⟩)
      have hneq : smoothRealSupport sd (smoothRealRay r) ≠
          ((2 * w r : ℤ) : ℝ) :=
        fun h => hrd ((smoothSupport_real_eq_iff hd r).1 h)
      have hpos : 0 < ((2 * w r : ℤ) : ℝ) -
          smoothRealSupport sd (smoothRealRay r) :=
        sub_pos.mpr (lt_of_le_of_ne (smoothSupport_real_le hd r) hneq)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hslack r
        (Finset.mem_univ r)
      exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt hpos)
    · exact hza r hrc
  · intro x hx
    exact ⟨smoothRealRayCone_mono Finset.inter_subset_left hx,
      smoothRealRayCone_mono Finset.inter_subset_right hx⟩

theorem smoothRealCellCone_inter_face {w : SmoothWeights}
    {c d : SmoothCell} {sc sd : SmoothSupport}
    (hc : SupportsSmoothExactly w sc c) (hd : SupportsSmoothExactly w sd d) :
    smoothRealCellCone c ∩ smoothRealCellCone d =
      smoothRealRayCone ((smoothCellCommonRayFace c d).image c) := by
  rw [smoothCellCommonRayFace_image]
  exact smoothRealCellCone_inter hc hd

/-- Every pair of occurrences in an actually certified local subdivision. -/
theorem smoothRegularityCertificate_geometric_intersections
    {w : SmoothWeights} {P : List SmoothCell} {S : List SmoothSupport}
    (h : SmoothRegularityCertificate w P S) (i j : Fin P.length) :
    smoothRealCellCone (P.get i) ∩ smoothRealCellCone (P.get j) =
      smoothRealRayCone ((smoothCellCommonRayFace (P.get i) (P.get j)).image
        (P.get i)) := by
  have hi := List.Forall₂.get h i.isLt (by rw [← h.length_eq]; exact i.isLt)
  have hj := List.Forall₂.get h j.isLt (by rw [← h.length_eq]; exact j.isLt)
  exact smoothRealCellCone_inter_face hi hj

theorem smoothDistinctPattern_has_real_support_certificate
    (P : List SmoothCell) (hP : P ∈ smoothDistinctPatternCellLists) :
    ∃ w S, SmoothRegularityCertificate w P S := by
  simp only [smoothDistinctPatternCellLists, List.mem_cons, List.not_mem_nil,
    or_false] at hP
  rcases hP with h | h | h | h | h | h | h
  · subst P; exact ⟨_, _, smoothChart1_regular⟩
  · subst P; exact ⟨_, _, smoothChart2_regular⟩
  · subst P; exact ⟨_, _, smoothChart3_regular⟩
  · subst P; exact ⟨_, _, smoothChart7_regular⟩
  · subst P; exact ⟨_, _, smoothChart8_regular⟩
  · subst P; exact ⟨_, _, smoothChart9_regular⟩
  · subst P; exact ⟨_, _, smoothChart10_regular⟩

theorem smoothPattern_geometric_intersections
    (P : List SmoothCell) (hP : P ∈ smoothDistinctPatternCellLists)
    (i j : Fin P.length) :
    smoothRealCellCone (P.get i) ∩ smoothRealCellCone (P.get j) =
      smoothRealRayCone ((smoothCellCommonRayFace (P.get i) (P.get j)).image
        (P.get i)) := by
  obtain ⟨w, S, h⟩ := smoothDistinctPattern_has_real_support_certificate P hP
  exact smoothRegularityCertificate_geometric_intersections h i j

def smoothRealCharacter (m : Fin 4 → ℤ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, (m k : ℝ) * x k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp [← mul_assoc, mul_left_comm a, Finset.mul_sum]

theorem smoothRealCharacter_apply_ray (m : Fin 4 → ℤ) (r : SmoothRay) :
    smoothRealCharacter m (smoothRealRay r) = (smoothRayPairing r m : ℝ) := by
  simp [smoothRealCharacter, smoothRealRay, smoothRayPairing, mul_comm]

/-- The semigroup used by our localized face rings is the integral dual of
the actual real cone, not merely a finite ray-label test. -/
theorem smoothFaceDualSemigroup_geometric_iff
    (rays : Finset SmoothRay) (m : Fin 4 → ℤ) :
    m ∈ smoothFaceDualSemigroup rays ↔
      ∀ x ∈ smoothRealRayCone rays, 0 ≤ smoothRealCharacter m x := by
  constructor
  · intro hm x hx
    obtain ⟨a, ha, hz, hax⟩ := hx
    rw [← hax]
    simp only [smoothRealRayCombination, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_nonneg
    intro r _
    by_cases hr : r ∈ rays
    · apply mul_nonneg (ha r)
      rw [smoothRealCharacter_apply_ray]
      exact_mod_cast hm r hr
    · rw [hz r hr, zero_mul]
  · intro h r hr
    have hp := h (smoothRealRay r) (smoothRealRay_mem_cone hr)
    rw [smoothRealCharacter_apply_ray] at hp
    exact_mod_cast hp

theorem smoothPattern_overlap_dual_geometric_iff
    (P : List SmoothCell) (hP : P ∈ smoothDistinctPatternCellLists)
    (i j : Fin P.length) (m : Fin 4 → ℤ) :
    m ∈ smoothCellFaceDualSemigroup (P.get i)
        (smoothCellCommonRayFace (P.get i) (P.get j)) ↔
      ∀ x ∈ smoothRealCellCone (P.get i) ∩ smoothRealCellCone (P.get j),
        0 ≤ smoothRealCharacter m x := by
  rw [smoothPattern_geometric_intersections P hP i j]
  exact smoothFaceDualSemigroup_geometric_iff _ m

/-- Consume geometric intersection identification together with the exact
literal ring-map compatibility on that overlap, for every certified pair. -/
theorem smoothPattern_geometric_literal_overlap
    (R : Type*) [CommRing R] (P : List SmoothCell)
    (hP : P ∈ smoothDistinctPatternCellLists) (i j : Fin P.length) :
    (smoothRealCellCone (P.get i) ∩ smoothRealCellCone (P.get j) =
      smoothRealRayCone ((smoothCellCommonRayFace (P.get i) (P.get j)).image
        (P.get i))) ∧
    ((smoothCellCommonFaceTransition R (P.get i)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩)) (P.get j)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P j⟩))).toRingHom.comp
      (smoothLiteralConeFaceMap R (P.get i)
        (smoothCellCommonRayFace (P.get i) (P.get j))) =
      smoothLiteralConeFaceMap R (P.get j)
        (smoothCellCommonRayFace (P.get j) (P.get i))) :=
  ⟨smoothPattern_geometric_intersections P hP i j,
    smoothPattern_commonFace_transition_literal R P hP i j⟩

end

end E11Paper1
