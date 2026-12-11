module

public import E11Paper1.UniversalSectorFanScheme

@[expose] public section

/-! Whole final schemes for every smooth ORIGINAL sector, obtained by the
literal graph equation B=B_i(x) on the SAME fifteen-chart ambient refinement.
The charts are canonical base changes of its full open atlas. Original
coordinates and the root parameter are glued, not supplied as assumptions. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorGlued

abbrev AmbientRing := MvPolynomial (Fin 6) ℂ

def ambientCoordinates : Fin 4 → AmbientRing := ![X 0, X 1, X 2, -X 3]
def ambientCoefficientAlg : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] AmbientRing := aeval ambientCoordinates
def ambientPencilHom : Polynomial (MvPolynomial (Fin 4) ℂ) →+* AmbientRing :=
  Polynomial.eval₂RingHom ambientCoefficientAlg.toRingHom (X 4 ^ 2)

def graphPolynomial (i : Fin 10) : AmbientRing := X 5 - opIncSparse i ambientCoordinates
def graphEquation (i : Fin 10) (c : Fin 15) : UniversalSectorFan.A c :=
  UniversalSectorFan.ambientAlg c (graphPolynomial i)

theorem ambient_coordinates (c : Fin 15) (k : Fin 4) :
    UniversalSectorFan.ambientAlg c (ambientCoordinates k) =
      UniversalSectorFan.originalCoordinates c k := by
  fin_cases k <;> simp [ambientCoordinates, UniversalSectorFan.originalCoordinates,
    UniversalSectorFan.ambientAlg]

theorem graphEquation_eq (i : Fin 10) (c : Fin 15) : graphEquation i c =
    UniversalSectorFan.charMonomial c 5 - opIncSparse i (UniversalSectorFan.originalCoordinates c) := by
  simp only [graphEquation, graphPolynomial, map_sub]
  rw [UniversalSectorFan.ambientAlg, MvPolynomial.aeval_X]
  change UniversalSectorFan.charMonomial c 5 -
    UniversalSectorFan.ambientAlg c (opIncSparse i ambientCoordinates) = _
  rw [opIncSparse_map]
  congr 2
  funext k
  exact ambient_coordinates c k

theorem principal_naturality {R T : Type} [CommRing R] [Algebra ℂ R]
    [CommRing T] [Algebra ℂ T] (f : R →ₐ[ℂ] T) (b : R) :
    f.toRingHom.comp (principalParameterHom (R := ℂ) b) = principalParameterHom (R := ℂ) (f b) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [principalParameterHom]
  · simp [principalParameterHom]

def graphMap (i : Fin 10) : UniversalSectorFan.Ambient ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  UniversalSectorFan.toAmbient ≫ Spec.map (CommRingCat.ofHom (principalParameterHom (graphPolynomial i)))

@[reassoc]
theorem chart_graphMap (i : Fin 10) (c : Fin 15) : UniversalSectorFan.chart c ≫ graphMap i =
    Spec.map (CommRingCat.ofHom (principalParameterHom (graphEquation i c))) := by
  rw [graphMap, UniversalSectorFan.chart_toAmbient_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (principal_naturality (UniversalSectorFan.ambientAlg c) (graphPolynomial i))

abbrev Model (i : Fin 10) : Scheme := pullback (graphMap i) (polynomialZeroLocusι ℂ)
def projection (i : Fin 10) : Model i ⟶ UniversalSectorFan.Ambient := pullback.fst _ _
abbrev ChartRing (i : Fin 10) (c : Fin 15) :=
  UniversalSectorFan.A c ⧸ Ideal.span {graphEquation i c}

def chart (i : Fin 10) (c : Fin 15) : Spec (CommRingCat.of (ChartRing i c)) ⟶ Model i :=
  principalChartZeroFiberι (graphEquation i c) (graphMap i) (UniversalSectorFan.chart c) (chart_graphMap i c)

instance (i : Fin 10) (c : Fin 15) : IsOpenImmersion (chart i c) := by
  unfold chart; infer_instance

def chartPullbackIso (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (ChartRing i c)) ≅ pullback (UniversalSectorFan.chart c) (projection i) :=
  (principalChartZeroFiberIso (graphEquation i c) (graphMap i)
    (UniversalSectorFan.chart c) (chart_graphMap i c)).symm

@[reassoc]
theorem chart_projection (i : Fin 10) (c : Fin 15) :
    chart i c ≫ projection i =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {graphEquation i c}))) ≫
        UniversalSectorFan.chart c := principalChartZeroFiberι_comp _ _ _ _

theorem chart_cover (i : Fin 10) (z : Model i) : ∃ c y, chart i c y = z := by
  obtain ⟨c, x, hx⟩ := UniversalSectorFan.chart_cover (projection i z)
  obtain ⟨y, hy⟩ := principalChartZeroFiberι_cover (graphEquation i c) (graphMap i)
    (UniversalSectorFan.chart c) (chart_graphMap i c) z x hx
  exact ⟨c, y, hy⟩

def cover (i : Fin 10) : (Model i).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 15) (fun c => Spec (CommRingCat.of (ChartRing i c)))
    (chart i) (chart_cover i)

def originalX (i : Fin 10) (c : Fin 15) (k : Fin 4) : ChartRing i c :=
  Ideal.Quotient.mk _ (UniversalSectorFan.originalCoordinates c k)
def root (i : Fin 10) (c : Fin 15) : ChartRing i c :=
  Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial c 4)

theorem graph_zero (i : Fin 10) (c : Fin 15) :
    Ideal.Quotient.mk (Ideal.span {graphEquation i c}) (UniversalSectorFan.charMonomial c 5) =
      opIncSparse i (originalX i c) := by
  have h : Ideal.Quotient.mk (Ideal.span {graphEquation i c}) (graphEquation i c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : Ideal.Quotient.mk (Ideal.span {graphEquation i c})
      (UniversalSectorFan.charMonomial c 5 - opIncSparse i (UniversalSectorFan.originalCoordinates c)) = 0 := by
    rw [← graphEquation_eq]
    exact h
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact opIncSparse_map i (Ideal.Quotient.mkₐ ℂ (Ideal.span {graphEquation i c}))
    (UniversalSectorFan.originalCoordinates c)

theorem literal_equation (i : Fin 10) (c : Fin 15) :
    originalX i c 0 * originalX i c 1 * originalX i c 2 * originalX i c 3 +
      (root i c)^2 * opIncSparse i (originalX i c) = 0 := by
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {graphEquation i c}))
    (UniversalSectorFan.original_identity c)
  simp only [map_add, map_mul, map_pow, map_zero] at h
  rw [graph_zero] at h
  exact h

def rawChartHom (i : Fin 10) (c : Fin 15) : OriginalPencilSmoothChartAlgebra i →+* ChartRing i c :=
  opIncPencilHom i (originalX i c) ((root i c)^2) (literal_equation i c)

def rawChartMap (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (ChartRing i c)) ⟶ Spec (CommRingCat.of (OriginalPencilSmoothChartAlgebra i)) :=
  Spec.map (CommRingCat.ofHom (rawChartHom i c))

def rawEmbedding (i : Fin 10) : Spec (CommRingCat.of (OriginalPencilSmoothChartAlgebra i)) ⟶
    Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 4) ℂ))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

instance (i : Fin 10) : IsClosedImmersion (rawEmbedding i) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def toRawAmbient (i : Fin 10) : Model i ⟶
    Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin 4) ℂ))) :=
  projection i ≫ UniversalSectorFan.toAmbient ≫ Spec.map (CommRingCat.ofHom ambientPencilHom)

theorem rawChartHom_lift (i : Fin 10) (c : Fin 15) :
    (rawChartHom i c).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk (Ideal.span {graphEquation i c})).comp
        ((UniversalSectorFan.ambientHom c).comp ambientPencilHom) := by
  apply Polynomial.ringHom_ext
  · intro f
    have he : (MvPolynomial.eval₂Hom (algebraMap ℂ (ChartRing i c)) (originalX i c)) =
        (Ideal.Quotient.mk (Ideal.span {graphEquation i c})).comp
          ((UniversalSectorFan.ambientHom c).comp ambientCoefficientAlg.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simpa [ambientCoefficientAlg, UniversalSectorFan.ambientHom, UniversalSectorFan.ambientAlg] using
          ((Ideal.Quotient.mkₐ ℂ (Ideal.span {graphEquation i c})).commutes a).symm
      · intro k
        simp only [MvPolynomial.eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ambientCoefficientAlg, MvPolynomial.aeval_X]
        exact congrArg (Ideal.Quotient.mk _) (ambient_coordinates c k).symm
    calc
      ((rawChartHom i c).comp (Ideal.Quotient.mk _)) (Polynomial.C f) =
          MvPolynomial.eval₂ (algebraMap ℂ (ChartRing i c)) (originalX i c) f :=
        opIncPencilHom_coefficient i (originalX i c) ((root i c)^2) (literal_equation i c) f
      _ = _ := by
        simp only [RingHom.comp_apply, ambientPencilHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change MvPolynomial.eval₂Hom (algebraMap ℂ (ChartRing i c)) (originalX i c) f =
          (Ideal.Quotient.mk (Ideal.span {graphEquation i c}))
            (UniversalSectorFan.ambientHom c (ambientCoefficientAlg f))
        exact RingHom.congr_fun he f
  · simp [rawChartHom, opIncPencilHom, ambientPencilHom, root,
      UniversalSectorFan.ambientHom, UniversalSectorFan.ambientAlg]

@[reassoc]
theorem chart_toRawAmbient (i : Fin 10) (c : Fin 15) :
    chart i c ≫ toRawAmbient i = rawChartMap i c ≫ rawEmbedding i := by
  rw [toRawAmbient, chart_projection_assoc, UniversalSectorFan.chart_toAmbient_assoc]
  simp only [rawChartMap, rawEmbedding, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (rawChartHom_lift i c).symm

theorem raw_compatible (i : Fin 10) (c d : Fin 15) :
    pullback.fst (chart i c) (chart i d) ≫ rawChartMap i c =
      pullback.snd (chart i c) (chart i d) ≫ rawChartMap i d := by
  apply (cancel_mono (rawEmbedding i)).mp
  simp only [Category.assoc]
  rw [← chart_toRawAmbient i c, ← chart_toRawAmbient i d, ← Category.assoc,
    pullback.condition, Category.assoc]

def toRawOriginal (i : Fin 10) : Model i ⟶ Spec (CommRingCat.of (OriginalPencilSmoothChartAlgebra i)) :=
  (cover i).glueMorphisms (rawChartMap i) (raw_compatible i)

@[reassoc]
theorem chart_toRawOriginal (i : Fin 10) (c : Fin 15) :
    chart i c ≫ toRawOriginal i = rawChartMap i c :=
  Scheme.Cover.ι_glueMorphisms (cover i) _ _ c

def toOriginal (i : Fin 10) : Model i ⟶ OriginalPencilSchemeChart i.succ :=
  toRawOriginal i ≫ (originalPencilSmoothSpecIso i).hom

def rootMap : UniversalSectorFan.Ambient ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  UniversalSectorFan.toAmbient ≫ Spec.map (CommRingCat.ofHom (principalParameterHom (X 4 : AmbientRing)))
def parameter (i : Fin 10) : Model i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) := projection i ≫ rootMap

@[reassoc]
theorem chart_parameter (i : Fin 10) (c : Fin 15) : chart i c ≫ parameter i =
    Spec.map (CommRingCat.ofHom (principalParameterHom (root i c))) := by
  rw [parameter, rootMap, chart_projection_assoc, UniversalSectorFan.chart_toAmbient_assoc]
  have h := principal_naturality
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {graphEquation i c})).comp (UniversalSectorFan.ambientAlg c))
    (X 4 : AmbientRing)
  have h' : ((Ideal.Quotient.mk (Ideal.span {graphEquation i c})).comp
      (UniversalSectorFan.ambientHom c)).comp (principalParameterHom (R := ℂ) (X 4 : AmbientRing)) =
        principalParameterHom (R := ℂ) (root i c) := by
    simp only [AlgHom.comp_apply, UniversalSectorFan.ambientAlg, MvPolynomial.aeval_X] at h
    exact h
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using
    congrArg (fun h => Spec.map (CommRingCat.ofHom h)) h'

theorem rawChartHom_parameter (i : Fin 10) (c : Fin 15) :
    (rawChartHom i c).comp (originalPencilSmoothToParameterHom i) =
      (principalParameterHom (root i c)).comp (squareParameterRingHom ℂ) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [rawChartHom, opIncPencilHom, originalPencilSmoothToParameterHom,
      principalParameterHom, squareParameterRingHom]
  · simp [rawChartHom, opIncPencilHom, originalPencilSmoothToParameterHom,
      principalParameterHom, squareParameterRingHom]

theorem chart_literal_square (i : Fin 10) (c : Fin 15) :
    rawChartMap i c ≫ (originalPencilSmoothSpecIso i).hom ≫ originalPencilChartToParameterSpec i.succ =
      Spec.map (CommRingCat.ofHom (principalParameterHom (root i c))) ≫ bZeroIncidenceSquareParameter := by
  rw [originalPencilSmoothSpecIso_over_complex_parameter]
  change Spec.map (CommRingCat.ofHom (rawChartHom i c)) ≫
      Spec.map (CommRingCat.ofHom (originalPencilSmoothToParameterHom i)) =
    Spec.map (CommRingCat.ofHom (principalParameterHom (root i c))) ≫
      Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    rawChartHom_parameter]

theorem literal_square (i : Fin 10) : toOriginal i ≫ originalPencilChartToParameterSpec i.succ =
    parameter i ≫ bZeroIncidenceSquareParameter := by
  apply (cover i).hom_ext
  intro c
  change chart i c ≫ (toOriginal i ≫ originalPencilChartToParameterSpec i.succ) =
    chart i c ≫ (parameter i ≫ bZeroIncidenceSquareParameter)
  simp only [toOriginal, Category.assoc]
  exact (chart_toRawOriginal_assoc i c _).trans
    ((chart_literal_square i c).trans (chart_parameter_assoc i c _).symm)

def toQuadraticChart (i : Fin 10) : Model i ⟶ OriginalPencilGlobalQuadraticChart i.succ :=
  pullback.lift (toOriginal i) (parameter i) (literal_square i)

@[reassoc]
theorem toQuadraticChart_fst (i : Fin 10) :
    toQuadraticChart i ≫ pullback.fst (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = toOriginal i := pullback.lift_fst _ _ _
@[reassoc]
theorem toQuadraticChart_snd (i : Fin 10) :
    toQuadraticChart i ≫ pullback.snd (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = parameter i := pullback.lift_snd _ _ _

def toGlobalQuadratic (i : Fin 10) : Model i ⟶ OriginalPencilGlobalQuadraticFamily :=
  toQuadraticChart i ≫ originalPencilGlobalQuadraticChartι i.succ

@[reassoc]
theorem toGlobalQuadratic_parameter (i : Fin 10) :
    toGlobalQuadratic i ≫ originalPencilGlobalQuadraticParameter = parameter i := by
  rw [toGlobalQuadratic, Category.assoc, originalPencilGlobalQuadraticChartι_parameter, toQuadraticChart_snd]

end OriginalSectorGlued
end
end E11Paper1
