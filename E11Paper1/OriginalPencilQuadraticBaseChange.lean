module

public import E11Paper1.QuadraticParameterBaseChange
public import E11Paper1.QuadraticUnitFamilyBaseChange
public import E11Paper1.QuadraticUnitCoverFaithfullyFlat
public import E11Paper1.OriginalPencilFacePencilOpen

@[expose] public section

namespace E11Paper1
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/- Literal degree-two parameter base change on B != 0 for ALL eleven
ORIGINAL pencil charts. No global cover or modification is assumed. -/
abbrev OriginalPencilOpenCoefficients (i : Fin 11) :=
  Localization.Away (originalPencilSparseSection i)

def originalPencilOpenCentral (i : Fin 11) : OriginalPencilOpenCoefficients i :=
  algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i)
    (originalPencilCentralSection i)

/-- The unit is -B^-1, forced by the ORIGINAL sign q+tB=0. -/
def originalPencilQuadraticUnit (i : Fin 11) : (OriginalPencilOpenCoefficients i)ˣ :=
  -(rawAwayCoefficientUnit (originalPencilSparseSection i))⁻¹

def originalPencilOpenParameter (i : Fin 11) : OriginalPencilOpenCoefficients i :=
  (originalPencilQuadraticUnit i : OriginalPencilOpenCoefficients i) *
    originalPencilOpenCentral i

theorem originalPencilOpenParameter_graphRoot (i : Fin 11) :
    rawPencilGraphRoot (originalPencilOpenCentral i)
      (rawAwayCoefficientUnit (originalPencilSparseSection i)) =
      originalPencilOpenParameter i := by
  simp [originalPencilOpenParameter, originalPencilQuadraticUnit,
    rawPencilGraphRoot, neg_mul]

abbrev OriginalPencilSparseOpenAlgebra (i : Fin 11) :=
  RawAffinePencilCoefficientOpen (originalPencilCentralSection i) (originalPencilSparseSection i)

def originalPencilSparseOpenEquiv (i : Fin 11) :
    OriginalPencilSparseOpenAlgebra i ≃+* OriginalPencilOpenCoefficients i :=
  (rawAffinePencilOpenGraphEquiv (originalPencilCentralSection i)
    (originalPencilSparseSection i)).trans
      (rawPencilGraphEquiv (originalPencilOpenCentral i)
        (rawAwayCoefficientUnit (originalPencilSparseSection i))).toRingEquiv

theorem originalPencilSparseOpenEquiv_mk (i : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilSparseOpenEquiv i
      (algebraMap (OriginalPencilChartAlgebra i) (OriginalPencilSparseOpenAlgebra i)
        (Ideal.Quotient.mk _ f)) =
      (f.map (algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i))).eval
        (originalPencilOpenParameter i) := by
  change rawPencilGraphEquiv (originalPencilOpenCentral i)
    (rawAwayCoefficientUnit (originalPencilSparseSection i))
    (rawAffinePencilOpenGraphEquiv (originalPencilCentralSection i)
      (originalPencilSparseSection i)
      (algebraMap (OriginalPencilChartAlgebra i) (OriginalPencilSparseOpenAlgebra i)
        (Ideal.Quotient.mk _ f))) = _
  erw [rawAffinePencilOpenGraphEquiv_mk]
  change rawPencilGraphEquiv (originalPencilOpenCentral i)
    (rawAwayCoefficientUnit (originalPencilSparseSection i))
    (Ideal.Quotient.mk _ (f.map (algebraMap (OriginalPencilConeAlgebra i)
      (OriginalPencilOpenCoefficients i)))) = _
  rw [rawPencilGraphEquiv_mk, originalPencilOpenParameter_graphRoot]

def originalPencilOpenGraphHom (i : Fin 11) :
    OriginalPencilChartAlgebra i →+* OriginalPencilOpenCoefficients i :=
  (originalPencilSparseOpenEquiv i).toRingHom.comp
    (algebraMap (OriginalPencilChartAlgebra i) (OriginalPencilSparseOpenAlgebra i))

theorem originalPencilOpenGraphHom_mk (i : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilOpenGraphHom i (Ideal.Quotient.mk _ f) =
      (f.map (algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i))).eval
        (originalPencilOpenParameter i) :=
  originalPencilSparseOpenEquiv_mk i f

theorem originalPencilOpenGraphHom_coefficient (i : Fin 11) (c : OriginalPencilConeAlgebra i) :
    originalPencilOpenGraphHom i (Ideal.Quotient.mk _ (C c)) =
      algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i) c := by
  rw [originalPencilOpenGraphHom_mk, Polynomial.map_C, Polynomial.eval_C]

theorem originalPencilOpenGraphHom_parameter (i : Fin 11) :
    originalPencilOpenGraphHom i (originalPencilChartParameter i) = originalPencilOpenParameter i := by
  rw [originalPencilChartParameter, originalPencilOpenGraphHom_mk,
    Polynomial.map_X, Polynomial.eval_X]

def originalPencilOpenComplexHom (i : Fin 11) : ℂ →+* OriginalPencilOpenCoefficients i :=
  (algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i)).comp
    (algebraMap ℂ (OriginalPencilConeAlgebra i))

theorem originalPencilOpenGraphHom_over_complex_parameter (i : Fin 11) :
    (originalPencilOpenGraphHom i).comp (originalPencilChartToParameterHom i) =
      polynomialParameterValueHom (originalPencilOpenComplexHom i) (originalPencilOpenParameter i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_C,
      polynomialParameterValueHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change originalPencilOpenGraphHom i
      (Ideal.Quotient.mk _ (C (algebraMap ℂ (OriginalPencilConeAlgebra i) c))) =
      originalPencilOpenComplexHom i c
    rw [originalPencilOpenGraphHom_coefficient]
    rfl
  · simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_X,
      polynomialParameterValueHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact originalPencilOpenGraphHom_parameter i

def originalPencilOpenGraphSpec (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilOpenCoefficients i)) ⟶
      Spec (CommRingCat.of (OriginalPencilChartAlgebra i)) :=
  Spec.map (CommRingCat.ofHom (originalPencilOpenGraphHom i))

theorem originalPencilOpenGraphSpec_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (originalPencilOpenGraphSpec i) := by
  unfold originalPencilOpenGraphSpec originalPencilOpenGraphHom
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  haveI : IsIso (CommRingCat.ofHom (originalPencilSparseOpenEquiv i).toRingHom) :=
    inferInstanceAs (IsIso (originalPencilSparseOpenEquiv i).toCommRingCatIso.hom)
  infer_instance

theorem originalPencilOpenGraphSpec_over_complex_parameter (i : Fin 11) :
    originalPencilOpenGraphSpec i ≫ originalPencilChartToParameterSpec i =
      Spec.map (CommRingCat.ofHom (polynomialParameterValueHom
        (originalPencilOpenComplexHom i) (originalPencilOpenParameter i))) := by
  unfold originalPencilOpenGraphSpec originalPencilChartToParameterSpec
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalPencilOpenGraphHom_over_complex_parameter i

abbrev OriginalPencilQuadraticAlgebra (i : Fin 11) :=
  QuadraticEquationAlgebra (originalPencilOpenParameter i)

def originalPencilQuadraticRoot (i : Fin 11) : OriginalPencilQuadraticAlgebra i :=
  AdjoinRoot.root (X ^ 2 - C (originalPencilOpenParameter i))

/-- The literal equation s^2=(-B^-1)q, with the original central section. -/
theorem originalPencilQuadraticRoot_sq (i : Fin 11) :
    originalPencilQuadraticRoot i ^ 2 =
      AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i))
        ((originalPencilQuadraticUnit i : OriginalPencilOpenCoefficients i) *
          originalPencilOpenCentral i) :=
  quadraticEquation_root_sq (originalPencilOpenParameter i)

def originalPencilToQuadraticHom (i : Fin 11) :
    OriginalPencilChartAlgebra i →+* OriginalPencilQuadraticAlgebra i :=
  (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i))).comp (originalPencilOpenGraphHom i)

theorem originalPencilToQuadraticHom_parameter (i : Fin 11) :
    originalPencilToQuadraticHom i (originalPencilChartParameter i) =
      originalPencilQuadraticRoot i ^ 2 := by
  change AdjoinRoot.of _ (originalPencilOpenGraphHom i (originalPencilChartParameter i)) = _
  rw [originalPencilOpenGraphHom_parameter]
  exact (quadraticEquation_root_sq (originalPencilOpenParameter i)).symm

theorem originalPencilToQuadraticHom_coefficient (i : Fin 11) (c : OriginalPencilConeAlgebra i) :
    originalPencilToQuadraticHom i (Ideal.Quotient.mk _ (C c)) =
      AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i))
        (algebraMap (OriginalPencilConeAlgebra i) (OriginalPencilOpenCoefficients i) c) := by
  change AdjoinRoot.of _ (originalPencilOpenGraphHom i (Ideal.Quotient.mk _ (C c))) = _
  rw [originalPencilOpenGraphHom_coefficient]

/-- Actual square-parameter pullback, identified with the original B != 0 open above. -/
theorem originalPencilQuadratic_isPullback (i : Fin 11) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i)))))
      (Spec.map (CommRingCat.ofHom (quadraticRootParameterHom (originalPencilOpenComplexHom i)
        (originalPencilOpenParameter i))))
      (Spec.map (CommRingCat.ofHom (polynomialParameterValueHom (originalPencilOpenComplexHom i)
        (originalPencilOpenParameter i))))
      (Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ))) :=
  quadraticParameterBaseChange_isPullback (originalPencilOpenComplexHom i)
    (originalPencilOpenParameter i)

def originalPencilSparseOpenToParameterHom (i : Fin 11) :
    ℂ[X] →+* OriginalPencilSparseOpenAlgebra i :=
  (algebraMap (OriginalPencilChartAlgebra i) (OriginalPencilSparseOpenAlgebra i)).comp
    (originalPencilChartToParameterHom i)

def originalPencilSparseOpenSpecIso (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilOpenCoefficients i)) ≅
      Spec (CommRingCat.of (OriginalPencilSparseOpenAlgebra i)) :=
  Scheme.Spec.mapIso (originalPencilSparseOpenEquiv i).toCommRingCatIso.op

theorem originalPencilSparseOpenEquiv_over_complex_parameter (i : Fin 11) :
    (originalPencilSparseOpenEquiv i).toRingHom.comp
      (originalPencilSparseOpenToParameterHom i) =
      polynomialParameterValueHom (originalPencilOpenComplexHom i)
        (originalPencilOpenParameter i) := by
  simpa only [originalPencilSparseOpenToParameterHom, originalPencilOpenGraphHom,
    RingHom.comp_assoc] using originalPencilOpenGraphHom_over_complex_parameter i

def originalPencilQuadraticToSparseOpenHom (i : Fin 11) :
    OriginalPencilSparseOpenAlgebra i →+* OriginalPencilQuadraticAlgebra i :=
  (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i))).comp
    (originalPencilSparseOpenEquiv i).toRingHom

/-- The square is cartesian on the LITERAL localized original pencil quotient. -/
theorem originalPencilQuadratic_originalOpen_isPullback (i : Fin 11) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (originalPencilQuadraticToSparseOpenHom i)))
      (Spec.map (CommRingCat.ofHom (quadraticRootParameterHom (originalPencilOpenComplexHom i)
        (originalPencilOpenParameter i))))
      (Spec.map (CommRingCat.ofHom (originalPencilSparseOpenToParameterHom i)))
      (Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ))) := by
  apply (originalPencilQuadratic_isPullback i).of_iso
    (Iso.refl _) (originalPencilSparseOpenSpecIso i) (Iso.refl _) (Iso.refl _)
  · change Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫
      Spec.map (CommRingCat.ofHom (originalPencilSparseOpenEquiv i).toRingHom) =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (originalPencilQuadraticToSparseOpenHom i))
    rw [Category.id_comp, ← Spec.map_comp]
    rfl
  · simp
  · change Spec.map (CommRingCat.ofHom (polynomialParameterValueHom
        (originalPencilOpenComplexHom i) (originalPencilOpenParameter i))) ≫ 𝟙 _ =
      Spec.map (CommRingCat.ofHom (originalPencilSparseOpenEquiv i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (originalPencilSparseOpenToParameterHom i))
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (originalPencilSparseOpenEquiv_over_complex_parameter i).symm
  · simp

abbrev OriginalPencilQuadraticUnitCover (i : Fin 11) :=
  QuadraticUnitCover (originalPencilQuadraticUnit i)

abbrev OriginalPencilNormalizedQuadraticAlgebra (i : Fin 11) :=
  QuadraticEquationAlgebra (algebraMap (OriginalPencilOpenCoefficients i)
    (OriginalPencilQuadraticUnitCover i) (originalPencilOpenCentral i))

/-- Actual normalization ONLY after the explicit coefficient root cover. -/
def originalPencilQuadraticToNormalizedHom (i : Fin 11) :
    OriginalPencilQuadraticAlgebra i →+* OriginalPencilNormalizedQuadraticAlgebra i :=
  (quadraticUnitBaseChangeEquiv (originalPencilQuadraticUnit i)
    (originalPencilOpenCentral i)).toRingHom.comp
      (quadraticEquationBaseChangeHom
        (algebraMap (OriginalPencilOpenCoefficients i) (OriginalPencilQuadraticUnitCover i))
        (originalPencilOpenParameter i))

theorem originalPencilQuadraticToNormalizedHom_root (i : Fin 11) :
    originalPencilQuadraticToNormalizedHom i (originalPencilQuadraticRoot i) =
      algebraMap (OriginalPencilQuadraticUnitCover i) (OriginalPencilNormalizedQuadraticAlgebra i)
        (quadraticUnitCoverRootUnit (originalPencilQuadraticUnit i) : OriginalPencilQuadraticUnitCover i) *
      AdjoinRoot.root (X ^ 2 - C (algebraMap (OriginalPencilOpenCoefficients i)
        (OriginalPencilQuadraticUnitCover i) (originalPencilOpenCentral i))) :=
  quadraticUnitBaseChangeEquiv_parameter (originalPencilQuadraticUnit i) (originalPencilOpenCentral i)

theorem originalPencilQuadraticToNormalizedHom_coefficient (i : Fin 11)
    (c : OriginalPencilOpenCoefficients i) :
    originalPencilQuadraticToNormalizedHom i
      (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter i)) c) =
      algebraMap (OriginalPencilQuadraticUnitCover i) (OriginalPencilNormalizedQuadraticAlgebra i)
        (algebraMap (OriginalPencilOpenCoefficients i) (OriginalPencilQuadraticUnitCover i) c) := by
  change quadraticUnitBaseChangeEquiv (originalPencilQuadraticUnit i)
    (originalPencilOpenCentral i)
    (quadraticEquationBaseChangeHom
      (algebraMap (OriginalPencilOpenCoefficients i) (OriginalPencilQuadraticUnitCover i))
      ((originalPencilQuadraticUnit i : OriginalPencilOpenCoefficients i) *
        originalPencilOpenCentral i)
      (AdjoinRoot.of _ c)) = _
  rw [quadraticEquationBaseChangeHom_of]
  exact (quadraticUnitBaseChangeEquiv (originalPencilQuadraticUnit i)
    (originalPencilOpenCentral i)).commutes _

def originalPencilNormalizedFamilyPullbackIso (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilNormalizedQuadraticAlgebra i)) ≅
      pullback (quadraticUnitCoverMap (originalPencilQuadraticUnit i))
        (Spec.map (CommRingCat.ofHom (AdjoinRoot.of
          (X ^ 2 - C (originalPencilOpenParameter i))))) :=
  quadraticUnitFamilyPullbackIso (originalPencilQuadraticUnit i) (originalPencilOpenCentral i)

def originalPencilToNormalizedHom (i : Fin 11) :
    OriginalPencilChartAlgebra i →+* OriginalPencilNormalizedQuadraticAlgebra i :=
  (originalPencilQuadraticToNormalizedHom i).comp (originalPencilToQuadraticHom i)

theorem originalPencilToNormalizedHom_parameter (i : Fin 11) :
    originalPencilToNormalizedHom i (originalPencilChartParameter i) =
      (algebraMap (OriginalPencilQuadraticUnitCover i) (OriginalPencilNormalizedQuadraticAlgebra i)
        (quadraticUnitCoverRootUnit (originalPencilQuadraticUnit i) : OriginalPencilQuadraticUnitCover i) *
      AdjoinRoot.root (X ^ 2 - C (algebraMap (OriginalPencilOpenCoefficients i)
        (OriginalPencilQuadraticUnitCover i) (originalPencilOpenCentral i)))) ^ 2 := by
  unfold originalPencilToNormalizedHom
  rw [RingHom.comp_apply, originalPencilToQuadraticHom_parameter, map_pow,
    originalPencilQuadraticToNormalizedHom_root]

/-- Invertibility of two comes from the ACTUAL complex coefficient map. -/
def originalPencilOpenTwoInvertible (i : Fin 11) :
    Invertible (2 : OriginalPencilOpenCoefficients i) where
  invOf := originalPencilOpenComplexHom i ((2 : ℂ)⁻¹)
  invOf_mul_self := by
    calc
      originalPencilOpenComplexHom i ((2 : ℂ)⁻¹) * 2 =
          originalPencilOpenComplexHom i ((2 : ℂ)⁻¹) *
            originalPencilOpenComplexHom i (2 : ℂ) := by rw [map_ofNat]
      _ = originalPencilOpenComplexHom i ((2 : ℂ)⁻¹ * 2) := (map_mul _ _ _).symm
      _ = 1 := by norm_num
  mul_invOf_self := by
    calc
      2 * originalPencilOpenComplexHom i ((2 : ℂ)⁻¹) =
          originalPencilOpenComplexHom i (2 : ℂ) *
            originalPencilOpenComplexHom i ((2 : ℂ)⁻¹) := by rw [map_ofNat]
      _ = originalPencilOpenComplexHom i (2 * (2 : ℂ)⁻¹) := (map_mul _ _ _).symm
      _ = 1 := by norm_num

theorem originalPencilQuadraticUnitCover_etale (i : Fin 11) :
    Etale (quadraticUnitCoverMap (originalPencilQuadraticUnit i)) := by
  letI := originalPencilOpenTwoInvertible i
  exact quadraticUnitCoverMap_etale (originalPencilQuadraticUnit i)

theorem originalPencilQuadraticUnitCover_surjective (i : Fin 11) :
    Surjective (quadraticUnitCoverMap (originalPencilQuadraticUnit i)) :=
  quadraticUnitCoverMap_surjective_general (originalPencilQuadraticUnit i)

/-- The morphism of the ACTUAL normalized family, not an abstract new chart. -/
def originalPencilNormalizedFamilyMap (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilNormalizedQuadraticAlgebra i)) ⟶
      Spec (CommRingCat.of (OriginalPencilQuadraticAlgebra i)) :=
  Spec.map (CommRingCat.ofHom (originalPencilQuadraticToNormalizedHom i))

theorem originalPencilNormalizedFamilyMap_eq (i : Fin 11) :
    originalPencilNormalizedFamilyMap i =
      quadraticUnitTrivializedFamilyMap (originalPencilQuadraticUnit i)
        (originalPencilOpenCentral i) := by
  unfold originalPencilNormalizedFamilyMap originalPencilQuadraticToNormalizedHom
  erw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

theorem originalPencilNormalizedFamilyMap_etale (i : Fin 11) :
    Etale (originalPencilNormalizedFamilyMap i) := by
  letI := originalPencilOpenTwoInvertible i
  rw [originalPencilNormalizedFamilyMap_eq]
  exact quadraticUnitTrivializedFamilyMap_etale
    (originalPencilQuadraticUnit i) (originalPencilOpenCentral i)

theorem originalPencilNormalizedFamilyMap_surjective (i : Fin 11) :
    Surjective (originalPencilNormalizedFamilyMap i) := by
  haveI : Surjective (quadraticUnitCoveredFamilyMap (originalPencilQuadraticUnit i)
      (originalPencilOpenCentral i)) :=
    MorphismProperty.of_isPullback
      (quadraticEquation_isPullback
        (algebraMap (OriginalPencilOpenCoefficients i) (OriginalPencilQuadraticUnitCover i))
        (originalPencilOpenParameter i))
      (originalPencilQuadraticUnitCover_surjective i)
  rw [originalPencilNormalizedFamilyMap_eq]
  let e := quadraticUnitBaseChangeSpecIso (originalPencilQuadraticUnit i)
    (originalPencilOpenCentral i)
  letI : IsIso e.hom := e.isIso_hom
  change Surjective (e.hom ≫ quadraticUnitCoveredFamilyMap
    (originalPencilQuadraticUnit i) (originalPencilOpenCentral i))
  infer_instance

theorem originalPencilNormalizedFamilyPullbackIso_hom_snd (i : Fin 11) :
    (originalPencilNormalizedFamilyPullbackIso i).hom ≫ pullback.snd _ _ =
      originalPencilNormalizedFamilyMap i := by
  rw [originalPencilNormalizedFamilyMap_eq]
  exact quadraticUnitFamilyPullbackIso_hom_snd
    (originalPencilQuadraticUnit i) (originalPencilOpenCentral i)

end
end E11Paper1
