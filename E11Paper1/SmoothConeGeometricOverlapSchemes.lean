module

public import E11Paper1.SmoothConeGeometricIntersections
public import E11Paper1.E11ToricFaceLocalizationCoordinates
public import E11Paper1.E11ToricFaceOpen

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-!
# Actual scheme maps on the smooth geometric common-face overlaps

The overlap rings have been identified with the integral dual of the
geometric intersection in the preceding module. Here their affine spectra
are actual open subschemes of the refined charts, and their transition
isomorphisms commute with the same literal quadratic cone and parameter.
No global family, coverage, properness or gluing is asserted.
-/

abbrev SmoothFaceOpen (R : Type) [CommRing R] (face : Finset (Fin 4)) :=
  LocalizationAwaySpec (MvPolynomial (Fin 4) R) (faceComplementPolynomial R face)

def smoothFaceOpenι (R : Type) [CommRing R] (face : Finset (Fin 4)) :
    SmoothFaceOpen R face ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) :=
  localizationAwaySpecι _ (faceComplementPolynomial R face)

theorem smoothFaceOpenι_isOpenImmersion
    (R : Type) [CommRing R] (face : Finset (Fin 4)) :
    IsOpenImmersion (smoothFaceOpenι R face) :=
  localizationAwaySpecι_isOpenImmersion _ _

def smoothFaceToLiteralSpecMap (R : Type) [CommRing R]
    (c : SmoothCell) (face : Finset (Fin 4)) :
    SmoothFaceOpen R face ⟶ Spec (CommRingCat.of (SmoothFourEquationRing R)) :=
  Spec.map (CommRingCat.ofHom (smoothLiteralConeFaceMap R c face))

theorem smoothFaceToLiteralSpecMap_eq
    (R : Type) [CommRing R] (c : SmoothCell) (face : Finset (Fin 4)) :
    smoothFaceOpenι R face ≫ smoothRefinementSpecMap R c =
      smoothFaceToLiteralSpecMap R c face := by
  unfold smoothFaceOpenι localizationAwaySpecι smoothRefinementSpecMap
    smoothFaceToLiteralSpecMap
  rw [← Spec.map_comp]
  rfl

def smoothCommonFaceSchemeIso (R : Type) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    SmoothFaceOpen R (smoothCellCommonRayFace c d) ≅
      SmoothFaceOpen R (smoothCellCommonRayFace d c) :=
  specIsoOfRingEquiv (smoothCellCommonFaceTransition R c hc d hd)

theorem smoothCommonFaceSchemeIso_over_literal
    (R : Type) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    (smoothCommonFaceSchemeIso R c hc d hd).hom ≫
        smoothFaceToLiteralSpecMap R d (smoothCellCommonRayFace d c) =
      smoothFaceToLiteralSpecMap R c (smoothCellCommonRayFace c d) := by
  unfold smoothCommonFaceSchemeIso specIsoOfRingEquiv smoothFaceToLiteralSpecMap
  change Spec.map (CommRingCat.ofHom
        (smoothCellCommonFaceTransition R c hc d hd).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (smoothCellCommonFaceTransition R c hc d hd).symm
      (smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c) x) =
    smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d) x
  have h := RingHom.congr_fun
    (smoothCellCommonFaceTransition_comp_literal R c hc d hd) x
  change (smoothCellCommonFaceTransition R c hc d hd)
      (smoothLiteralConeFaceMap R c (smoothCellCommonRayFace c d) x) =
    smoothLiteralConeFaceMap R d (smoothCellCommonRayFace d c) x at h
  rw [← h, RingEquiv.symm_apply_apply]

theorem smoothCommonFaceSchemeIso_over_parameter
    (R : Type) [CommRing R]
    (c : SmoothCell) (hc : IsUnit (smoothRelativeCellMatrix c).det)
    (d : SmoothCell) (hd : IsUnit (smoothRelativeCellMatrix d).det) :
    (smoothCommonFaceSchemeIso R c hc d hd).hom ≫
        (smoothFaceToLiteralSpecMap R d (smoothCellCommonRayFace d c) ≫
          smoothEquationToParameterSpec R) =
      smoothFaceToLiteralSpecMap R c (smoothCellCommonRayFace c d) ≫
        smoothEquationToParameterSpec R := by
  rw [← Category.assoc, smoothCommonFaceSchemeIso_over_literal]

/-- The local geometric equality is consumed with the actual scheme
transition over the literal cone, for each certified pair of occurrences. -/
theorem smoothPattern_geometric_scheme_overlap
    (R : Type) [CommRing R] (P : List SmoothCell)
    (hP : P ∈ smoothDistinctPatternCellLists) (i j : Fin P.length) :
    (smoothRealCellCone (P.get i) ∩ smoothRealCellCone (P.get j) =
      smoothRealRayCone ((smoothCellCommonRayFace (P.get i) (P.get j)).image
        (P.get i))) ∧
    ((smoothCommonFaceSchemeIso R (P.get i)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩)) (P.get j)
      (smoothDistinctPatternCell_isUnit_det
        (List.mem_flatten.mpr ⟨P, hP, List.get_mem P j⟩))).hom ≫
      smoothFaceToLiteralSpecMap R (P.get j)
        (smoothCellCommonRayFace (P.get j) (P.get i)) =
      smoothFaceToLiteralSpecMap R (P.get i)
        (smoothCellCommonRayFace (P.get i) (P.get j))) :=
  ⟨smoothPattern_geometric_intersections P hP i j,
    smoothCommonFaceSchemeIso_over_literal R _ _ _ _⟩

end

end E11Paper1
