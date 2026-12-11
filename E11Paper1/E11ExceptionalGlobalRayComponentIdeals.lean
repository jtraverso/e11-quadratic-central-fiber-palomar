module

public import E11Paper1.E11GlobalRayComponentOverlap
public import E11Paper1.E11ExceptionalGluedFamily

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (R : Type) [CommRing R]

def e11AffineChartRayComponentIdealSheaf (i : E11AffineChartIndex) (r : RefinedRay) :
    (e11AffineChart R i).IdealSheafData := specIdealSheafOfIdeal (e11AffineChartRayComponentIdeal R i r)

def e11AffineChartFaceRayComponentIdealSheaf (i : E11AffineChartIndex) (r : RefinedRay)
    (face : Finset (Fin 4)) : (E11AffineChartFaceOpen R i face).IdealSheafData :=
  specIdealSheafOfIdeal (Ideal.span {e11AffineChartFaceRayComponentElement R i r face})

theorem e11AffineChartRayComponentIdealSheaf_comap_face
    (i : E11AffineChartIndex) (r : RefinedRay) (face : Finset (Fin 4)) :
    (e11AffineChartRayComponentIdealSheaf R i r).comap (e11AffineChartFaceOpenι R i face) =
      e11AffineChartFaceRayComponentIdealSheaf R i r face := by
  unfold e11AffineChartRayComponentIdealSheaf e11AffineChartFaceOpenι localizationAwaySpecι
  rw [specIdealSheafOfIdeal_comap_specMap]
  simp [e11AffineChartFaceRayComponentIdealSheaf, e11AffineChartRayComponentIdeal,
    e11AffineChartFaceRayComponentElement, Ideal.map_span, Set.image_singleton]

theorem e11AffineChartOverlapRayComponentIdealSheaf_compatible
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    (e11AffineChartFaceRayComponentIdealSheaf R j r (e11AffineChartOverlapFace j i)).comap
      (e11AffineChartOverlapSchemeIso R i j).hom =
    e11AffineChartFaceRayComponentIdealSheaf R i r (e11AffineChartOverlapFace i j) := by
  rw [e11AffineChartFaceRayComponentIdealSheaf, e11AffineChartOverlapSchemeIso,
    specIdealSheafOfIdeal_comap_specIso]
  unfold e11AffineChartFaceRayComponentIdealSheaf
  apply congrArg specIdealSheafOfIdeal
  rw [← e11AffineChartOverlapRayComponent_span_eq R i j r]
  rw [show Ideal.span {(e11AffineChartOverlapRingEquiv R i j
      (e11AffineChartFaceRayComponentElement R i r (e11AffineChartOverlapFace i j)))} =
      (Ideal.span {e11AffineChartFaceRayComponentElement R i r (e11AffineChartOverlapFace i j)}).map
        (e11AffineChartOverlapRingEquiv R i j) by rw [Ideal.map_span, Set.image_singleton]]
  rw [Ideal.map_symm]
  exact Ideal.comap_map_of_bijective _ (e11AffineChartOverlapRingEquiv R i j).bijective

theorem e11ToricFaceTransition_rayComponent_compatible
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    (e11AffineChartFaceRayComponentIdealSheaf R j r (e11AffineChartOverlapFace j i)).comap
      (e11ToricFaceTransition R i j).hom =
    e11AffineChartFaceRayComponentIdealSheaf R i r (e11AffineChartOverlapFace i j) := by
  classical
  by_cases h : i = j
  · subst j
    simp only [e11ToricFaceTransition]
    exact Scheme.IdealSheafData.comap_id _
  · simpa [e11ToricFaceTransition, h] using
      e11AffineChartOverlapRayComponentIdealSheaf_compatible R i j r

theorem e11ToricChartRayComponentIdealSheaf_overlapCompatible
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    (e11AffineChartRayComponentIdealSheaf R i r).comap ((e11ToricSchemeGlueData R).f i j) =
    (e11AffineChartRayComponentIdealSheaf R j r).comap
      ((e11ToricSchemeGlueData R).t i j ≫ (e11ToricSchemeGlueData R).f j i) := by
  rw [← e11ToricOverlapIso_hom_faceOpenι R i j,
    ← e11ToricOverlapIso_hom_faceOpenι R j i,
    ← Category.assoc, e11ToricFaceTransition_compatible, Category.assoc]
  simp only [Scheme.IdealSheafData.comap_comp,
    e11AffineChartRayComponentIdealSheaf_comap_face, e11ToricFaceTransition_rayComponent_compatible]

/-- A global ray component ideal on the actual sixteen-chart exceptional
toric model. Compatibility has been proved for individual rays, not supplied
as a premise or inferred from preservation of the product boundary. -/
def e11ExceptionalGlobalRayComponentIdealSheaf (r : RefinedRay) :
    (e11ExceptionalSchemeGlueData R).glued.IdealSheafData :=
  ⨅ i : Fin 16, (e11AffineChartRayComponentIdealSheaf R (e11ExceptionalChartIndex i) r).map
    ((e11ExceptionalSchemeGlueData R).ι i)

theorem e11ExceptionalGlobalRayComponentIdealSheaf_chart (r : RefinedRay) (i : Fin 16) :
    (e11ExceptionalGlobalRayComponentIdealSheaf R r).comap ((e11ExceptionalSchemeGlueData R).ι i) =
      e11AffineChartRayComponentIdealSheaf R (e11ExceptionalChartIndex i) r := by
  letI : Finite (e11ExceptionalSchemeGlueData R).J := inferInstanceAs (Finite (Fin 16))
  apply (idealSheaf_finiteDescent_chart_eq (e11ExceptionalSchemeGlueData R)
    (fun j => e11AffineChartRayComponentIdealSheaf R (e11ExceptionalChartIndex j) r)
    (fun j k => e11ToricChartRayComponentIdealSheaf_overlapCompatible R
      (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k) r)
    (fun j => schemeGlueData_ι_quasiCompact_of_affine_overlaps (e11ExceptionalSchemeGlueData R)
      (fun j => inferInstanceAs (IsAffine (e11AffineChart R (e11ExceptionalChartIndex j))))
      (fun j k => by
        let e := e11ToricOverlapIso R (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k)
        have hAffine : IsAffine (E11AffineChartFaceOpen R (e11ExceptionalChartIndex j)
            (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k))) :=
          inferInstance
        exact @IsAffine.of_isIso _ _ e.hom e.isIso_hom hAffine) j) i).symm

end
end E11Paper1
