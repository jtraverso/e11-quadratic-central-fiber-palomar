module

public import E11Paper1.OriginalCrossedIntersectionLocalizations

@[expose] public section

/-! The actual unit normalization commutes with full-face restriction and
with the exact coefficient-pin ideals. No central fibre is reduced. -/
namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedIntersectionUnitNormalization
open OriginalExceptionalFaceLattice OriginalCrossedFaceIntersections OriginalSmoothFaceNormalization
abbrev Ambient (k f g : Fin 4) := AddMonoidAlgebra (D k) (SparsePair f g)
def degree (f g : Fin 4) (j : Fin 4) : SparsePair f g →+ ℤ where
  toFun m := m.val j
  map_zero' := rfl
  map_add' _ _ := rfl

def twist (k f g : Fin 4) : Ambient k f g ≃ₐ[D k] Ambient k f g :=
  (gradedMonoidTwist (degree f g 2) (-1)).trans
    (gradedMonoidTwist (degree f g 3) (-(delta k)⁻¹))

theorem twist_single (k f g : Fin 4) (m : SparsePair f g) (a : D k) :
    twist k f g (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m (a * (scale k m.val : D k)) := by
  simp only [twist, AlgEquiv.trans_apply, gradedMonoidTwist_single]
  change AddMonoidAlgebra.single m ((a * ↑((-1 : (D k)ˣ) ^ m.val 2)) *
    ↑((-(delta k)⁻¹) ^ m.val 3)) = _
  rw [mul_assoc]
  rfl

theorem twist_restriction (k f g : Fin 4) : (twist k f g).toRingHom.comp (sparseRingRestriction (D k) f g) =
    (sparseRingRestriction (D k) f g).comp (OriginalSmoothFaceNormalization.twist k f).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change twist k f g (AddMonoidAlgebra.mapDomain (sparseRestriction f g) (AddMonoidAlgebra.single 0 a)) =
      AddMonoidAlgebra.mapDomain (sparseRestriction f g) (OriginalSmoothFaceNormalization.twist k f (AddMonoidAlgebra.single 0 a))
    rw [AddMonoidAlgebra.mapDomain_single, twist_single, OriginalSmoothFaceNormalization.twist_single,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  · intro m
    change twist k f g (AddMonoidAlgebra.mapDomain (sparseRestriction f g) (AddMonoidAlgebra.single m 1)) =
      AddMonoidAlgebra.mapDomain (sparseRestriction f g) (OriginalSmoothFaceNormalization.twist k f (AddMonoidAlgebra.single m 1))
    rw [AddMonoidAlgebra.mapDomain_single, twist_single, OriginalSmoothFaceNormalization.twist_single,
      AddMonoidAlgebra.mapDomain_single]
    rfl

def monomial (k f g : Fin 4) (v : Fin 5) : Ambient k f g :=
  AddMonoidAlgebra.single (sparseRestriction f g (faceCharacter f v)) 1

theorem restriction_monomial (k f g : Fin 4) (v : Fin 5) : sparseRingRestriction (D k) f g
    (OriginalSmoothFaceNormalization.monomial k f v) = monomial k f g v := AddMonoidAlgebra.mapDomain_single

theorem restriction_coefficient (k f g : Fin 4) (a : D k) : sparseRingRestriction (D k) f g
    (algebraMap (D k) _ a) = algebraMap (D k) _ a := by
  change AddMonoidAlgebra.mapDomain (sparseRestriction f g) (AddMonoidAlgebra.single 0 a) = AddMonoidAlgebra.single 0 a
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

def normalizedRelation (k f g : Fin 4) (j : Fin 4) : Ambient k f g :=
  monomial k f g j.castSucc - algebraMap (D k) _ (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X j))
def actualRelation (k f g : Fin 4) : Fin 4 → Ambient k f g :=
  ![algebraMap (D k) _ (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X 0)) -
      algebraMap (D k) _ (bUnit k : D k) * monomial k f g 0,
    monomial k f g 1 - algebraMap (D k) _ (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X 1)),
    monomial k f g 2 - algebraMap (D k) _ (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X 2)),
    -monomial k f g 3 - algebraMap (D k) _ (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X 3))]
def normalizedIdeal (k f g : Fin 4) : Ideal (Ambient k f g) := Ideal.span (Set.range (normalizedRelation k f g))
def actualIdeal (k f g : Fin 4) : Ideal (Ambient k f g) := Ideal.span (Set.range (actualRelation k f g))

theorem normalized_relation_map (k f g : Fin 4) (j : Fin 4) : sparseRingRestriction (D k) f g
    (OriginalSmoothIntrinsicUnitQuotient.normalizedRelation k f j) = normalizedRelation k f g j := by
  rw [OriginalSmoothIntrinsicUnitQuotient.normalizedRelation, map_sub, restriction_monomial, restriction_coefficient]
  rfl

theorem actual_relation_map (k f g : Fin 4) (j : Fin 4) : sparseRingRestriction (D k) f g
    (OriginalSmoothIntrinsicUnitQuotient.actualRelation k f j) = actualRelation k f g j := by
  fin_cases j
  · change sparseRingRestriction (D k) f g
      (algebraMap (D k) _ _ - algebraMap (D k) _ (bUnit k : D k) * OriginalSmoothFaceNormalization.monomial k f 0) = _
    rw [map_sub, map_mul, restriction_coefficient, restriction_coefficient, restriction_monomial]
    rfl
  · change sparseRingRestriction (D k) f g (OriginalSmoothFaceNormalization.monomial k f 1 - algebraMap (D k) _ _) = _
    rw [map_sub, restriction_monomial, restriction_coefficient]
    rfl
  · change sparseRingRestriction (D k) f g (OriginalSmoothFaceNormalization.monomial k f 2 - algebraMap (D k) _ _) = _
    rw [map_sub, restriction_monomial, restriction_coefficient]
    rfl
  · change sparseRingRestriction (D k) f g (-OriginalSmoothFaceNormalization.monomial k f 3 - algebraMap (D k) _ _) = _
    rw [map_sub, map_neg, restriction_monomial, restriction_coefficient]
    rfl

theorem twist_relation (k f g : Fin 4) (j : Fin 4) : twist k f g (normalizedRelation k f g j) =
    if j = 0 then -actualRelation k f g j else actualRelation k f g j := by
  have h := RingHom.congr_fun (twist_restriction k f g) (OriginalSmoothIntrinsicUnitQuotient.normalizedRelation k f j)
  change twist k f g (sparseRingRestriction (D k) f g (OriginalSmoothIntrinsicUnitQuotient.normalizedRelation k f j)) =
    sparseRingRestriction (D k) f g (OriginalSmoothFaceNormalization.twist k f
      (OriginalSmoothIntrinsicUnitQuotient.normalizedRelation k f j)) at h
  rw [normalized_relation_map, OriginalSmoothIntrinsicUnitQuotient.twist_relation] at h
  split_ifs with hj
  · rw [if_pos hj, map_neg, actual_relation_map] at h
    exact h
  · rw [if_neg hj, actual_relation_map] at h
    exact h

theorem ideal_map (k f g : Fin 4) : (normalizedIdeal k f g).map (twist k f g).toRingHom = actualIdeal k f g := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change twist k f g (normalizedRelation k f g j) ∈ actualIdeal k f g
    rw [twist_relation]
    have hj : actualRelation k f g j ∈ actualIdeal k f g := Ideal.subset_span ⟨j,rfl⟩
    split_ifs
    · exact (actualIdeal k f g).neg_mem hj
    · exact hj
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : twist k f g (normalizedRelation k f g j) ∈ (normalizedIdeal k f g).map (twist k f g).toRingHom :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
    rw [twist_relation] at hj
    split_ifs at hj
    · exact (Ideal.neg_mem_iff _).mp hj
    · exact hj

def quotientIso (k f g : Fin 4) : (Ambient k f g ⧸ normalizedIdeal k f g) ≃ₐ[D k]
    (Ambient k f g ⧸ actualIdeal k f g) :=
  Ideal.quotientEquivAlg _ _ (twist k f g) (ideal_map k f g).symm

def normalizedRestriction (k f g : Fin 4) : OriginalSmoothNormalizedCoefficientPullback.Ring k f →+*
    (Ambient k f g ⧸ normalizedIdeal k f g) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (sparseRingRestriction (D k) f g)) (by
    change OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f ≤
      RingHom.ker ((Ideal.Quotient.mk (normalizedIdeal k f g)).comp (sparseRingRestriction (D k) f g))
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Ideal.Quotient.mk _ (sparseRingRestriction (D k) f g
      (OriginalSmoothIntrinsicUnitQuotient.normalizedRelation k f j)) = 0
    rw [normalized_relation_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩))

def actualRestriction (k f g : Fin 4) :
    (OriginalSmoothIntrinsicUnitQuotient.Ambient k f ⧸ OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f) →+*
      (Ambient k f g ⧸ actualIdeal k f g) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (sparseRingRestriction (D k) f g)) (by
    change OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f ≤
      RingHom.ker ((Ideal.Quotient.mk (actualIdeal k f g)).comp (sparseRingRestriction (D k) f g))
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Ideal.Quotient.mk _ (sparseRingRestriction (D k) f g
      (OriginalSmoothIntrinsicUnitQuotient.actualRelation k f j)) = 0
    rw [actual_relation_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩))

/-- Exact normalization descends compatibly to the full intersection quotient. -/
theorem quotient_square (k f g : Fin 4) : (quotientIso k f g).toRingHom.comp (normalizedRestriction k f g) =
    (actualRestriction k f g).comp (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change Ideal.Quotient.mk _ (twist k f g (sparseRingRestriction (D k) f g a)) =
    Ideal.Quotient.mk _ (sparseRingRestriction (D k) f g (OriginalSmoothFaceNormalization.twist k f a))
  have h := RingHom.congr_fun (twist_restriction k f g) a
  change twist k f g (sparseRingRestriction (D k) f g a) =
    sparseRingRestriction (D k) f g (OriginalSmoothFaceNormalization.twist k f a) at h
  exact congrArg (Ideal.Quotient.mk _) h

end OriginalCrossedIntersectionUnitNormalization
end
end E11Paper1
