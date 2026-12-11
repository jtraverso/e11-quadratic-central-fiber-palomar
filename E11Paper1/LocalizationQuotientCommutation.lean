module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace E11Paper1

noncomputable section

/-! The actual localization of a quotient, not a newly presented replacement.
Both inverse maps retain the complete original ring map. -/

variable (A : Type) [CommRing A] (I : Ideal A) (x : A)

abbrev LocalizedOriginalQuotient := Localization.Away (Ideal.Quotient.mk I x)

abbrev QuotientOfLocalizedAmbient :=
  Localization.Away x ⧸ I.map (algebraMap A (Localization.Away x))

def quotientLocalizedAmbientBaseHom : A →+* QuotientOfLocalizedAmbient A I x :=
  (Ideal.Quotient.mk _).comp (algebraMap A (Localization.Away x))

def quotientLocalizedAmbientQuotientHom : A ⧸ I →+* QuotientOfLocalizedAmbient A I x :=
  Ideal.Quotient.lift I (quotientLocalizedAmbientBaseHom A I x) (by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))

def localizedQuotientForward :
    LocalizedOriginalQuotient A I x →+* QuotientOfLocalizedAmbient A I x :=
  IsLocalization.Away.lift (Ideal.Quotient.mk I x)
    (S := LocalizedOriginalQuotient A I x)
    (g := quotientLocalizedAmbientQuotientHom A I x) (by
      change IsUnit (Ideal.Quotient.mk _ (algebraMap A (Localization.Away x) x))
      exact (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away x) x).map (Ideal.Quotient.mk _))

def localizedAmbientToOriginalQuotient :
    Localization.Away x →+* LocalizedOriginalQuotient A I x :=
  IsLocalization.Away.lift x (S := Localization.Away x)
    (g := (algebraMap (A ⧸ I) (LocalizedOriginalQuotient A I x)).comp
      (Ideal.Quotient.mk I))
    (IsLocalization.Away.algebraMap_isUnit
      (S := LocalizedOriginalQuotient A I x) (Ideal.Quotient.mk I x))

def localizedQuotientBackward :
    QuotientOfLocalizedAmbient A I x →+* LocalizedOriginalQuotient A I x :=
  Ideal.Quotient.lift _ (localizedAmbientToOriginalQuotient A I x) (by
    have h : I.map (algebraMap A (Localization.Away x)) ≤
        RingHom.ker (localizedAmbientToOriginalQuotient A I x) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change localizedAmbientToOriginalQuotient A I x
        (algebraMap A (Localization.Away x) a) = 0
      simp [localizedAmbientToOriginalQuotient,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    intro a ha
    exact h ha)

theorem localizedQuotientForward_mk (a : A) :
    localizedQuotientForward A I x
      (algebraMap (A ⧸ I) (LocalizedOriginalQuotient A I x) (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away x) a) := by
  unfold localizedQuotientForward
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem localizedQuotientBackward_mk (a : A) :
    localizedQuotientBackward A I x
      (Ideal.Quotient.mk _ (algebraMap A (Localization.Away x) a)) =
      algebraMap (A ⧸ I) (LocalizedOriginalQuotient A I x) (Ideal.Quotient.mk I a) := by
  unfold localizedQuotientBackward
  rw [Ideal.Quotient.lift_mk]
  exact IsLocalization.Away.lift_eq _ _ a

theorem localizedQuotientBackward_forward :
    (localizedQuotientBackward A I x).comp (localizedQuotientForward A I x) =
      RingHom.id (LocalizedOriginalQuotient A I x) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I x))
  apply RingHom.ext
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change localizedQuotientBackward A I x (localizedQuotientForward A I x
    (algebraMap (A ⧸ I) (LocalizedOriginalQuotient A I x)
      (Ideal.Quotient.mk I a))) = _
  rw [localizedQuotientForward_mk, localizedQuotientBackward_mk]
  rfl

theorem localizedQuotientForward_backward :
    (localizedQuotientForward A I x).comp (localizedQuotientBackward A I x) =
      RingHom.id (QuotientOfLocalizedAmbient A I x) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro a
  change localizedQuotientForward A I x (localizedQuotientBackward A I x
    (Ideal.Quotient.mk _ (algebraMap A (Localization.Away x) a))) = _
  rw [localizedQuotientBackward_mk, localizedQuotientForward_mk]
  rfl

def localizationQuotientRingEquiv :
    LocalizedOriginalQuotient A I x ≃+* QuotientOfLocalizedAmbient A I x where
  toFun := localizedQuotientForward A I x
  invFun := localizedQuotientBackward A I x
  left_inv a := RingHom.congr_fun (localizedQuotientBackward_forward A I x) a
  right_inv a := RingHom.congr_fun (localizedQuotientForward_backward A I x) a
  map_mul' := map_mul _
  map_add' := map_add _

theorem localizationQuotientRingEquiv_mk (a : A) :
    localizationQuotientRingEquiv A I x
      (algebraMap (A ⧸ I) (LocalizedOriginalQuotient A I x) (Ideal.Quotient.mk I a)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away x) a) := by
  simp [localizationQuotientRingEquiv, localizedQuotientForward,
    quotientLocalizedAmbientQuotientHom, quotientLocalizedAmbientBaseHom]

end
end E11Paper1
