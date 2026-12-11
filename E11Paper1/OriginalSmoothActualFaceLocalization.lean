module

public import E11Paper1.OriginalSmoothPinnedFaceIdeal

@[expose] public section

/-! The selected toric-face localization removes NO points from the actual
specialized smooth chart, including its literal s=0 fibre. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothActualFaceLocalization
open OriginalSmoothActualFacePresentation

def outside : Fin 4 → Fin 5 := ![4,4,4,2]

theorem original_coordinate (f : Fin 4) :
    coordinates f 3 = -MvPolynomial.X (outside f) := by
  fin_cases f <;>
    simp [coordinates, OriginalSectorCharts.coordinates,
      OriginalExceptionalFaceLattice.sparseChart, outside,
      bZeroSpSubst_explicit.1, bZeroSpSubst_explicit.2.1,
      bZeroSpSubst_explicit.2.2.1, bZeroSpSubst_explicit.2.2.2.2.2.2.2]

def denominator (k f : Fin 4) : Presentation k f := Ideal.Quotient.mk _ (MvPolynomial.X (outside f))

theorem denominator_original (k f : Fin 4) : x k f 3 = -denominator k f := by
  change RelativePolynomialBaseChange.fromSource (F k f) (coordinates f) _
    (Ideal.Quotient.mk _ (coordinates f 3)) = _
  rw [RelativePolynomialBaseChange.fromSource_mk, original_coordinate, map_neg, MvPolynomial.map_X, map_neg]
  rfl

theorem denominator_isUnit (k f : Fin 4) : IsUnit (denominator k f) := by
  have h := d_unit k f
  rw [denominator_original] at h
  simpa only [neg_neg] using h.neg

abbrev FaceRing (k f : Fin 4) := Localization.Away (denominator k f)

def faceInclusion (k f : Fin 4) : Spec (CommRingCat.of (FaceRing k f)) ⟶
    Spec (CommRingCat.of (Presentation k f)) := localizationAwaySpecι _ (denominator k f)

instance (k f : Fin 4) : IsIso (faceInclusion k f) :=
  isIso_localizationAwaySpecι_of_isUnit _ (denominator_isUnit k f)

def actualFaceIso (k f : Fin 4) : Spec (CommRingCat.of (FaceRing k f)) ≅
    Spec (CommRingCat.of (Presentation k f)) := asIso (faceInclusion k f)

def parameter (k f : Fin 4) : Spec (CommRingCat.of (Presentation k f)) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (principalParameterHom (s k f)))

def faceParameter (k f : Fin 4) := faceInclusion k f ≫ parameter k f

/-- Base change of the ACTUAL isomorphism to the literal zero fibre. -/
def zeroMap (k f : Fin 4) : pullback (faceParameter k f) (polynomialZeroLocusι ℂ) ⟶
    pullback (parameter k f) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (actualFaceIso k f).hom (𝟙 _) (𝟙 _)
    (by simp [actualFaceIso, faceParameter]) (by simp)

instance (k f : Fin 4) : IsIso (zeroMap k f) := by unfold zeroMap; infer_instance

def literalZeroIso (k f : Fin 4) : pullback (faceParameter k f) (polynomialZeroLocusι ℂ) ≅
    pullback (parameter k f) (polynomialZeroLocusι ℂ) := asIso (zeroMap k f)

@[reassoc]
theorem literalZeroIso_fst (k f : Fin 4) :
    (literalZeroIso k f).hom ≫ pullback.fst (parameter k f) (polynomialZeroLocusι ℂ) =
      pullback.fst (faceParameter k f) (polynomialZeroLocusι ℂ) ≫ faceInclusion k f := by
  simp only [literalZeroIso, asIso_hom, zeroMap, pullback.map, pullback.lift_fst, actualFaceIso]

end OriginalSmoothActualFaceLocalization
end
end E11Paper1
