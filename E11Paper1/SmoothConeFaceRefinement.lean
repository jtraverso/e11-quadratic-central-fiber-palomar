module

public import E11Paper1.SmoothConeRefinementMaps
public import E11Paper1.PartialOrthantLocalization

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Literal smooth-cone maps on common-ray face localizations

The two chart descriptions of a common ray set have the same intrinsic
character semigroup. The resulting transition of localized polynomial rings
preserves the actual map from the literal quadratic cone, not just constants.
These algebraic statements do not identify cone intersections, prove coverage,
or glue the whole manuscript family.
-/

def smoothFaceDualSemigroup (rays : Finset SmoothRay) :
    AddSubmonoid (Fin 4 → ℤ) where
  carrier := {m | ∀ r ∈ rays, 0 ≤ smoothRayPairing r m}
  zero_mem' := by simp [smoothRayPairing]
  add_mem' := by
    intro m n hm hn r hr
    rw [smoothRayPairing_add]
    exact add_nonneg (hm r hr) (hn r hr)

def smoothCellFaceDualSemigroup (c : SmoothCell) (face : Finset (Fin 4)) :=
  smoothFaceDualSemigroup (face.image c)

theorem mem_smoothCellFaceDualSemigroup_iff
    (c : SmoothCell) (face : Finset (Fin 4)) (m : Fin 4 → ℤ) :
    m ∈ smoothCellFaceDualSemigroup c face ↔
      ∀ k ∈ face, 0 ≤ smoothRayPairing (c k) m := by
  constructor
  · intro hm k hk
    exact hm _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · intro hm r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact hm k hk

def smoothCellPairingEquiv (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) :
    (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) :=
  unimodularLatticeAddEquiv (smoothRelativeCellMatrix c).transpose
    (Matrix.isUnit_det_transpose _ hc)

theorem smoothCellPairingEquiv_apply (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (m : Fin 4 → ℤ) (k : Fin 4) :
    smoothCellPairingEquiv c hc m k = smoothRayPairing (c k) m := by
  rw [smoothCellPairingEquiv, unimodularLatticeAddEquiv_apply]
  rfl

def smoothCellFaceDualSemigroupEquiv (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) :
    smoothCellFaceDualSemigroup c face ≃+ faceIntegralOrthant face where
  toFun m := ⟨smoothCellPairingEquiv c hc m.1, by
    intro k hk
    rw [smoothCellPairingEquiv_apply]
    exact (mem_smoothCellFaceDualSemigroup_iff c face m.1).mp m.2 k hk⟩
  invFun z := ⟨(smoothCellPairingEquiv c hc).symm z.1, by
    rw [mem_smoothCellFaceDualSemigroup_iff]
    intro k hk
    rw [← smoothCellPairingEquiv_apply c hc _ k]
    simpa using z.2 k hk⟩
  left_inv m := by
    apply Subtype.ext
    exact (smoothCellPairingEquiv c hc).symm_apply_apply m.1
  right_inv z := by
    apply Subtype.ext
    exact (smoothCellPairingEquiv c hc).apply_symm_apply z.1
  map_add' m n := by
    apply Subtype.ext
    exact map_add (smoothCellPairingEquiv c hc) m.1 n.1

def smoothOriginalFourToFaceHom (c : SmoothCell) (face : Finset (Fin 4)) :
    SmoothOriginalFourDualSemigroup →+ smoothCellFaceDualSemigroup c face where
  toFun m := ⟨m.1, by intro r hr; exact smoothRayPairing_nonneg m r⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem smoothRefinementExponentHom_to_face (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) :
    (smoothCellFaceDualSemigroupEquiv c hc face).symm.toAddMonoidHom.comp
        ((finsuppNatToFaceIntegralOrthant face).comp
          (smoothRefinementExponentHom c)) =
      smoothOriginalFourToFaceHom c face := by
  apply AddMonoidHom.ext
  intro m
  apply (smoothCellFaceDualSemigroupEquiv c hc face).injective
  change (smoothCellFaceDualSemigroupEquiv c hc face)
      ((smoothCellFaceDualSemigroupEquiv c hc face).symm
        (finsuppNatToFaceIntegralOrthant face (smoothRefinementExponentHom c m))) =
    (smoothCellFaceDualSemigroupEquiv c hc face)
      (smoothOriginalFourToFaceHom c face m)
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  funext k
  change (smoothRefinementExponentHom c m k : ℤ) =
    smoothCellPairingEquiv c hc m.1 k
  rw [smoothRefinementExponentHom_cast, smoothCellPairingEquiv_apply]
  rfl

def smoothCellFaceLocalizationEquiv (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (face : Finset (Fin 4)) :
    Localization.Away (faceComplementPolynomial R face) ≃+*
      AddMonoidAlgebra R (smoothCellFaceDualSemigroup c face) :=
  (faceLocalizationPartialOrthantRingEquiv R face).trans
    (AddMonoidAlgebra.mapDomainRingEquiv R
      (smoothCellFaceDualSemigroupEquiv c hc face).symm)

theorem smoothCellFaceLocalizationEquiv_comp_polynomial
    (R : Type*) [CommRing R] (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) :
    (smoothCellFaceLocalizationEquiv R c hc face).toRingHom.comp
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R face))) =
      (AddMonoidAlgebra.mapDomainRingHom R
        (smoothCellFaceDualSemigroupEquiv c hc face).symm.toAddMonoidHom).comp
          (polynomialToFaceIntegralOrthantAlgebra R face) := by
  change (AddMonoidAlgebra.mapDomainRingHom R
      (smoothCellFaceDualSemigroupEquiv c hc face).symm.toAddMonoidHom).comp
        ((faceLocalizationToPartialOrthantAlgebra R face).comp _) = _
  congr 1
  exact IsLocalization.Away.lift_comp
    (x := faceComplementPolynomial R face)
    (g := polynomialToFaceIntegralOrthantAlgebra R face) _

def smoothLiteralConeFaceMap (R : Type*) [CommRing R]
    (c : SmoothCell) (face : Finset (Fin 4)) :
    SmoothFourEquationRing R →+*
      Localization.Away (faceComplementPolynomial R face) :=
  (algebraMap (MvPolynomial (Fin 4) R)
    (Localization.Away (faceComplementPolynomial R face))).comp
      (smoothRefinementChartHom R c).toRingHom

theorem smoothLiteralConeFaceMap_intrinsic (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (face : Finset (Fin 4)) :
    (smoothCellFaceLocalizationEquiv R c hc face).toRingHom.comp
        (smoothLiteralConeFaceMap R c face) =
      (AddMonoidAlgebra.mapDomainRingHom R
        (smoothOriginalFourToFaceHom c face)).comp
          (smoothOriginalFourEquationEquiv R).symm.toRingHom := by
  unfold smoothLiteralConeFaceMap smoothRefinementChartHom smoothRefinementConeAlgHom
  rw [← RingHom.comp_assoc, smoothCellFaceLocalizationEquiv_comp_polynomial]
  change ((AddMonoidAlgebra.mapDomainRingHom R
      (smoothCellFaceDualSemigroupEquiv c hc face).symm.toAddMonoidHom).comp
        (AddMonoidAlgebra.mapDomainRingHom R
          (finsuppNatToFaceIntegralOrthant face))).comp
            ((AddMonoidAlgebra.mapDomainRingHom R
              (smoothRefinementExponentHom c)).comp
                (smoothOriginalFourEquationEquiv R).symm.toRingHom) = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, ← RingHom.comp_assoc,
    ← AddMonoidAlgebra.mapDomainRingHom_comp]
  change (AddMonoidAlgebra.mapDomainRingHom R
    ((smoothCellFaceDualSemigroupEquiv c hc face).symm.toAddMonoidHom.comp
      ((finsuppNatToFaceIntegralOrthant face).comp
        (smoothRefinementExponentHom c)))).comp _ = _
  rw [smoothRefinementExponentHom_to_face]

/-- Coordinate positions whose rays also occur in the other cell. -/
def smoothCellCommonRayFace (c d : SmoothCell) : Finset (Fin 4) :=
  Finset.univ.filter fun k => c k ∈ Finset.univ.image d

theorem smoothCellCommonRayFace_image (c d : SmoothCell) :
    (smoothCellCommonRayFace c d).image c =
      Finset.univ.image c ∩ Finset.univ.image d := by
  ext r
  constructor
  · intro hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hk).2⟩
  · intro hr
    obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

theorem smoothCellCommonRayFace_images_agree (c d : SmoothCell) :
    (smoothCellCommonRayFace c d).image c =
      (smoothCellCommonRayFace d c).image d := by
  rw [smoothCellCommonRayFace_image, smoothCellCommonRayFace_image,
    Finset.inter_comm]

def smoothCellCommonFaceDualEquiv (c d : SmoothCell) :
    smoothCellFaceDualSemigroup c (smoothCellCommonRayFace c d) ≃+
      smoothCellFaceDualSemigroup d (smoothCellCommonRayFace d c) where
  toFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    simpa only [smoothCellCommonRayFace_images_agree c d] using hr⟩
  invFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    simpa only [smoothCellCommonRayFace_images_agree c d] using hr⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem smoothCellCommonFaceIntrinsic_comp (R : Type*) [CommRing R]
    (c d : SmoothCell) :
    (AddMonoidAlgebra.mapDomainRingEquiv R
        (smoothCellCommonFaceDualEquiv c d)).toRingHom.comp
      (AddMonoidAlgebra.mapDomainRingHom R
        (smoothOriginalFourToFaceHom c (smoothCellCommonRayFace c d))) =
      AddMonoidAlgebra.mapDomainRingHom R
        (smoothOriginalFourToFaceHom d (smoothCellCommonRayFace d c)) := by
  rw [AddMonoidAlgebra.toRingHom_mapDomainRingEquiv,
    ← AddMonoidAlgebra.mapDomainRingHom_comp]
  congr 1

/-- Actual polynomial-localization transition for the common ray set. -/
def smoothCellCommonFaceTransition (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace c d)) ≃+*
      Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace d c)) :=
  (smoothCellFaceLocalizationEquiv R c hc (smoothCellCommonRayFace c d)).trans
    ((AddMonoidAlgebra.mapDomainRingEquiv R
      (smoothCellCommonFaceDualEquiv c d)).trans
        (smoothCellFaceLocalizationEquiv R d hd
          (smoothCellCommonRayFace d c)).symm)

theorem smoothCellCommonFaceTransition_comp_literal (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    (smoothCellCommonFaceTransition R c hc d hd).toRingHom.comp
        (smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d)) =
      smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c) := by
  apply RingHom.ext
  intro z
  apply (smoothCellFaceLocalizationEquiv R d hd
    (smoothCellCommonRayFace d c)).injective
  change (smoothCellFaceLocalizationEquiv R d hd (smoothCellCommonRayFace d c))
      ((smoothCellFaceLocalizationEquiv R d hd (smoothCellCommonRayFace d c)).symm
        ((AddMonoidAlgebra.mapDomainRingEquiv R (smoothCellCommonFaceDualEquiv c d))
          ((smoothCellFaceLocalizationEquiv R c hc (smoothCellCommonRayFace c d))
            (smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d) z)))) =
    (smoothCellFaceLocalizationEquiv R d hd (smoothCellCommonRayFace d c))
      (smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c) z)
  rw [RingEquiv.apply_symm_apply]
  have hcm := RingHom.congr_fun
    (smoothLiteralConeFaceMap_intrinsic R c hc (smoothCellCommonRayFace c d)) z
  have hdm := RingHom.congr_fun
    (smoothLiteralConeFaceMap_intrinsic R d hd (smoothCellCommonRayFace d c)) z
  change (smoothCellFaceLocalizationEquiv R c hc (smoothCellCommonRayFace c d))
      (smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d) z) =
    (AddMonoidAlgebra.mapDomainRingHom R
      (smoothOriginalFourToFaceHom c (smoothCellCommonRayFace c d)))
        ((smoothOriginalFourEquationEquiv R).symm z) at hcm
  change (smoothCellFaceLocalizationEquiv R d hd (smoothCellCommonRayFace d c))
      (smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c) z) =
    (AddMonoidAlgebra.mapDomainRingHom R
      (smoothOriginalFourToFaceHom d (smoothCellCommonRayFace d c)))
        ((smoothOriginalFourEquationEquiv R).symm z) at hdm
  rw [hcm, hdm]
  exact RingHom.congr_fun (smoothCellCommonFaceIntrinsic_comp R c d)
    ((smoothOriginalFourEquationEquiv R).symm z)

/-- The common-face transition also preserves the original parameter map. -/
theorem smoothCellCommonFaceTransition_comp_parameter
    (R : Type*) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    (smoothCellCommonFaceTransition R c hc d hd).toRingHom.comp
        ((smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d)).comp
          (smoothParameterToEquationRing R).toRingHom) =
      (smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c)).comp
        (smoothParameterToEquationRing R).toRingHom := by
  rw [← RingHom.comp_assoc, smoothCellCommonFaceTransition_comp_literal]

/-- Application to every pair of occurrences of a certified pattern. -/
theorem smoothPattern_commonFace_transition_literal
    (R : Type*) [CommRing R] (P : List SmoothCell)
    (hP : P ∈ smoothDistinctPatternCellLists) (i j : Fin P.length) :
    (smoothCellCommonFaceTransition R (P.get i)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩)) (P.get j)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P j⟩))).toRingHom.comp
      (smoothLiteralConeFaceMap R (P.get i)
        (smoothCellCommonRayFace (P.get i) (P.get j))) =
      smoothLiteralConeFaceMap R (P.get j)
        (smoothCellCommonRayFace (P.get j) (P.get i)) :=
  smoothCellCommonFaceTransition_comp_literal R _ _ _ _

end

end E11Paper1
