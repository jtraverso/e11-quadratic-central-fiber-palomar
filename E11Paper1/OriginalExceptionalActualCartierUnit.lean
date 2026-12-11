module

public import E11Paper1.OriginalExceptionalCommonRootOpen
public import E11Paper1.OriginalSmoothActualIntrinsicFace

@[expose] public section

/-! The original Cartier coordinate is a unit on the ACTUAL normalized
exceptional face. Its coefficient map is the fixed subdivision map. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalActualCartierUnit
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalFaceCoefficients
abbrev A := OriginalPencilConeAlgebra 0
abbrev FaceRing (k f : Fin 4) := AddMonoidAlgebra ℂ (exceptionalDual k f)

def restrictedCharacter (k f : Fin 4) (m : OriginalPencilConeMonoid 0) : exceptionalDual k f :=
  (globalFaceEquiv k f).symm (e11ExceptionalCharacterInFace (exceptionalIndex k f) boundaryFace (actualCharacter m))

theorem restrictedCharacter_value (k f : Fin 4) (m : OriginalPencilConeMonoid 0) :
    (restrictedCharacter k f m).val = (actualCharacter m).val := by
  change e11LocalToGlobalCharacter.symm (e11LocalToGlobalCharacter (actualCharacter m).val) = _
  exact e11LocalToGlobalCharacter.symm_apply_apply _

def localizationHom (k f : Fin 4) :
    UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix (e11ExceptionalChartIndex (exceptionalIndex k f)))
      (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex (exceptionalIndex k f))) →+*
    E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace :=
  algebraMap _ (Localization.Away (e11AffineChartFaceElement ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace))

def toricCoefficient (k f : Fin 4) : A →+* FaceRing k f :=
  (actualRingIso k f).toRingHom.comp ((localizationHom k f).comp
    ((e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f)).comp
      ((e11QuadraticCoefficientToConeHom ℂ).comp originalE11ConeAlgebraEquiv.toRingHom)))

theorem toricCoefficient_single (k f : Fin 4) (m : OriginalPencilConeMonoid 0) (a : ℂ) :
    toricCoefficient k f (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single (restrictedCharacter k f m) a := by
  change actualRingIso k f (localizationHom k f (e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f)
    (e11QuadraticCoefficientToConeHom ℂ (originalE11ConeAlgebraEquiv (AddMonoidAlgebra.single m a))))) = _
  rw [actual_coefficient_single, localizationHom, actualRingIso, RingEquiv.trans_apply]
  exact (congrArg (fun q => (AddMonoidAlgebra.domCongr ℂ ℂ (globalFaceEquiv k f).symm).toRingEquiv q)
    (e11ExceptionalSubdivisionCoordinateHom_face_normalForm ℂ (exceptionalIndex k f) boundaryFace (actualCharacter m) a)).trans
      (AddMonoidAlgebra.domCongr_single (R := ℂ) (globalFaceEquiv k f).symm _ a)

def originalEquationCoefficient : A →+* QuadraticEquationAlgebra (e11BaseQuarticMonomial ℂ) :=
  (algebraMap (E11EvenBaseAlgebra ℂ) _).comp originalE11ConeAlgebraEquiv.toRingHom

@[reassoc]
theorem actual_coefficient_triangle (k f : Fin 4) : normalizedToEquation k f ≫
    Spec.map (CommRingCat.ofHom originalEquationCoefficient) = Spec.map (CommRingCat.ofHom (toricCoefficient k f)) := by
  unfold normalizedToEquation faceToEquation e11ExceptionalChartEquationMap
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone]
  simp only [Category.assoc, e11ExceptionalSubdivisionMap_chart_assoc]
  change Spec.map (CommRingCat.ofHom (actualRingIso k f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (localizationHom k f)) ≫
    Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f))) ≫
    Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv ℂ).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom originalEquationCoefficient) = _
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

theorem gamma_pairing_zero (k f : Fin 4) (l : Fin 3) :
    spPair (restrictedCharacter k f (originalPencilDualGenerator 0 k)).val (exceptionalRay k f l) = 0 := by
  rw [restrictedCharacter_value, actualCharacter_value, ← pairing_transport, cartier_character]
  have h : spPair (-spCharD) (sparseRay f l) = -spPair spCharD (sparseRay f l) := by
    simp [spPair, neg_mul, Finset.sum_neg_distrib]
  rw [h, sparse_face_coordinate, neg_zero]

def negativeGamma (k f : Fin 4) : exceptionalDual k f :=
  ⟨-(restrictedCharacter k f (originalPencilDualGenerator 0 k)).val, fun l => by
    simp only [spPair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    change 0 ≤ -spPair (restrictedCharacter k f (originalPencilDualGenerator 0 k)).val (exceptionalRay k f l)
    rw [gamma_pairing_zero, neg_zero]⟩

def gammaUnit (k f : Fin 4) : (FaceRing k f)ˣ where
  val := AddMonoidAlgebra.single (restrictedCharacter k f (originalPencilDualGenerator 0 k)) 1
  inv := AddMonoidAlgebra.single (negativeGamma k f) 1
  val_inv := by
    have h : restrictedCharacter k f (originalPencilDualGenerator 0 k) + negativeGamma k f = 0 :=
      Subtype.ext (add_neg_cancel _)
    rw [AddMonoidAlgebra.single_mul_single, h, one_mul, AddMonoidAlgebra.one_def]
  inv_val := by
    have h : negativeGamma k f + restrictedCharacter k f (originalPencilDualGenerator 0 k) = 0 :=
      Subtype.ext (neg_add_cancel _)
    rw [AddMonoidAlgebra.single_mul_single, h, one_mul, AddMonoidAlgebra.one_def]

theorem actual_gamma_isUnit (k f : Fin 4) : IsUnit (toricCoefficient k f (OriginalExceptionalCommonPrincipalOpen.gamma k)) := by
  rw [OriginalExceptionalCommonPrincipalOpen.gamma, toricCoefficient_single]
  exact (gammaUnit k f).isUnit

theorem all_points_gamma (k f : Fin 4) (x : Spec (CommRingCat.of (FaceRing k f))) :
    OriginalExceptionalCommonPrincipalOpen.gamma k ∉ (Spec.map (CommRingCat.ofHom (toricCoefficient k f)) x).asIdeal :=
  fun h => x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem h (actual_gamma_isUnit k f))

end OriginalExceptionalActualCartierUnit
end
end E11Paper1
