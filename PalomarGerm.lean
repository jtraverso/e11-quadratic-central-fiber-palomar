module

public import PalomarPencil
public import E11Paper1.OriginalPencilPointedGerm

@[expose] public section

namespace E11Palomar

noncomputable section
open AlgebraicGeometry CategoryTheory
open E11Paper1

set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

local instance germChartRing (i : Fin 11) : CommRing (ChartRing i) :=
  Ideal.Quotient.commRing (Ideal.span {pencilEquation i})

private theorem simultaneousSign_eq_phase :
    simultaneousSign = e11PolynomialPhaseAlgHom (e11NegIdentityPhaseEmbedding 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  unfold simultaneousSign
  rw [MvPolynomial.aeval_X, e11PolynomialPhaseAlgHom_X]
  have h : e11PhaseScalar (e11NegIdentityPhaseEmbedding 1) i = -1 := by
    change Complex.I ^ 2 = -1
    exact Complex.I_sq
  rw [h, map_neg, map_one, neg_one_mul]

private theorem sign_apply (p : CoordinateRing) :
    (Multiplicative.ofAdd (1 : Fin 2)) • p = simultaneousSign p := by
  change e11PolynomialPhaseAlgEquiv (e11NegIdentityPhaseEmbedding 1) p = simultaneousSign p
  rw [e11PolynomialPhaseAlgEquiv_apply, simultaneousSign_eq_phase]

theorem invariantRing_eq :
    invariantRing = e11EvenPolynomialInvariantSubalgebra := by
  apply SetLike.ext
  intro p
  change simultaneousSign p = p ↔ p ∈ e11EvenPolynomialInvariantSubalgebra
  rw [mem_e11EvenPolynomialInvariantSubalgebra_iff]
  constructor
  · intro hp q
    have hq : q.toAdd = 0 ∨ q.toAdd = 1 := by
      generalize q.toAdd = i
      fin_cases i <;> decide
    rcases hq with hq | hq
    · have he : q = 1 := hq
      rw [he, one_smul]
    · have he : q = Multiplicative.ofAdd (1 : Fin 2) := hq
      rw [he, sign_apply, hp]
  · intro hp
    exact (sign_apply p).symm.trans (hp (Multiplicative.ofAdd (1 : Fin 2)))

/-- Identifies the invariant ring in the port with the literal sign-fixed
subalgebra in the independently stated result. -/
def invariantEquiv : e11EvenPolynomialInvariantSubalgebra ≃ₐ[ℂ] invariantRing :=
  Subalgebra.equivOfEq _ _ invariantRing_eq.symm

theorem invariantEquiv_quartic :
    invariantEquiv (e11EvenBaseAlgebraEquivFixed (e11BaseQuarticMonomial ℂ)) = invariantQuartic :=
  Subtype.ext e11EvenBaseQuartic_maps_to_coordinateProduct

def evenBaseToInvariant : E11EvenBaseAlgebra ℂ ≃ₐ[ℂ] invariantRing :=
  e11EvenBaseAlgebraEquivFixed.trans invariantEquiv

private theorem evenBaseToInvariant_sparse :
    evenBaseToInvariant e11RawSparseLocalCoefficient = invariantSparse := by
  apply Subtype.ext
  let f := e11EvenPolynomialInvariantSubalgebra.val.comp e11EvenBaseAlgebraEquivFixed.toAlgHom
  have hm (v : DeltaVertex) : f (AddMonoidAlgebra.single (e11RawSparseLocalExponent v) 1) =
      ∏ i : Fin 4, MvPolynomial.X i ^ e11RawSparseLocalExponentVector v i := by
    change (e11EvenBaseAlgebraEquivFixed
      (AddMonoidAlgebra.single (e11RawSparseLocalExponent v) 1)).val = _
    rw [e11EvenBaseAlgebraEquivFixed_single, MvPolynomial.monic_monomial_eq,
      Finsupp.prod_fintype _ _ (by simp)]
    rfl
  change f (∑ v : DeltaVertex, AddMonoidAlgebra.single (e11RawSparseLocalExponent v) 1) = _
  refine (map_sum f _ _).trans ?_
  simp only [hm, Fin.sum_univ_succ, Fin.prod_univ_four, invariantSparse]
  simp [e11RawSparseLocalExponentVector] <;> ring

def invariantPresentation :
    E11RawAffinePencilAlgebra ≃ₐ[ℂ] InvariantPencilRing :=
  Ideal.quotientEquivAlg _ _ (Polynomial.mapAlgEquiv evenBaseToInvariant) (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change _ = (rawAffinePencilPolynomial (e11BaseQuarticMonomial ℂ) e11RawSparseLocalCoefficient).map _
    simp only [rawAffinePencilPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    change invariantPencilEquation =
      Polynomial.C (evenBaseToInvariant (e11BaseQuarticMonomial ℂ)) +
        Polynomial.X * Polynomial.C (evenBaseToInvariant e11RawSparseLocalCoefficient)
    rw [evenBaseToInvariant_sparse]
    exact congrArg (fun q => Polynomial.C q + Polynomial.X * Polynomial.C invariantSparse)
      invariantEquiv_quartic.symm)

/-- The exceptional affine chart is the stated invariant pencil before
localization at the distinguished point. -/
def exceptionalPresentation : ChartRing 0 ≃+* InvariantPencilRing :=
  originalE11PencilAlgebraEquiv.toRingEquiv.trans invariantPresentation.toRingEquiv

private theorem affineOrigin_constant (a : E11EvenBaseAlgebra ℂ) :
    e11RawAffinePencilOriginHom (Ideal.Quotient.mk _ (Polynomial.C a)) = e11RawOriginHom a := by
  change e11RawPencilOriginHom (e11RawAffinePencilOpenGraphEquiv
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
      (Ideal.Quotient.mk _ (Polynomial.C a)))) = _
  rw [e11RawAffinePencilOpenGraphEquiv_coeff]
  change e11RawOpenOriginHom (e11RawSparsePencilGraphEquiv
    (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart _)) = _
  rw [e11RawSparsePencilGraphEquiv.commutes]
  exact e11RawOpenOriginHom_coeff a

private theorem invariantPresentation_augmentation :
    invariantPencilAugmentation.comp invariantPresentation.toRingHom = e11RawAffinePencilOriginHom := by
  have h : (Polynomial.eval₂RingHom originAugmentation 0).comp
      (Polynomial.mapRingHom evenBaseToInvariant.toRingHom) =
        e11RawAffinePencilOriginHom.comp (Ideal.Quotient.mk _) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (affineOrigin_constant a).symm
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact e11RawAffinePencilOrigin_parameter.symm
  apply RingHom.ext
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun h f

theorem exceptionalPresentation_augmentation :
    invariantPencilAugmentation.comp exceptionalPresentation.toRingHom =
      e11RawAffinePencilOriginHom.comp originalE11PencilAlgebraEquiv.toRingHom := by
  exact (RingHom.comp_assoc _ _ _).symm.trans
    (congrArg (fun h => h.comp originalE11PencilAlgebraEquiv.toRingHom) invariantPresentation_augmentation)

private theorem invariantPresentation_mk (f : Polynomial (E11EvenBaseAlgebra ℂ)) :
    invariantPresentation (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map evenBaseToInvariant.toRingHom) := rfl

theorem exceptionalPresentation_quartic :
    exceptionalPresentation (Ideal.Quotient.mk _ (Polynomial.C (centralSection 0))) =
      Ideal.Quotient.mk _ (Polynomial.C invariantQuartic) := by
  change invariantPresentation
    (originalE11PencilAlgebraEquiv (Ideal.Quotient.mk _ (Polynomial.C (originalPencilCentralSection 0)))) = _
  rw [originalE11PencilAlgebraEquiv_coefficient, originalE11ConeAlgebraEquiv_central,
    invariantPresentation_mk, Polynomial.map_C]
  exact congrArg (fun a => Ideal.Quotient.mk _ (Polynomial.C a)) invariantEquiv_quartic

theorem exceptionalPresentation_sparse :
    exceptionalPresentation exceptionalSparseValue =
      Ideal.Quotient.mk _ (Polynomial.C invariantSparse) := by
  change invariantPresentation
    (originalE11PencilAlgebraEquiv (Ideal.Quotient.mk _ (Polynomial.C (originalPencilSparseSection 0)))) = _
  rw [originalE11PencilAlgebraEquiv_coefficient, originalE11ConeAlgebraEquiv_sparse,
    invariantPresentation_mk, Polynomial.map_C]
  exact congrArg (fun a => Ideal.Quotient.mk _ (Polynomial.C a)) evenBaseToInvariant_sparse

theorem exceptionalPresentation_parameter :
    exceptionalPresentation (chartParameterValue 0 Polynomial.X) = Ideal.Quotient.mk _ Polynomial.X := by
  rw [chartParameterValue, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
  change invariantPresentation (originalE11PencilAlgebraEquiv (originalPencilChartParameter 0)) = _
  rw [originalE11PencilAlgebraEquiv_parameter, invariantPresentation_mk, Polynomial.map_X]

private theorem distinguished_chart_prime :
    (distinguishedChartPoint exceptionalPresentation).asIdeal =
      e11RawAffinePencilOriginPrime.comap originalE11PencilAlgebraEquiv.toRingHom :=
  congrArg RingHom.ker exceptionalPresentation_augmentation

/-- The literal augmented exceptional point in the standalone statement is
the same point reached by the chart of the original global pencil. -/
theorem distinguished_global_point :
    originalPencil.chart 0 (distinguishedChartPoint exceptionalPresentation) =
      originalE11GlobalOriginPoint := by
  have h : originalE11PencilGraphOpen e11RawPencilGraphOriginPoint =
      distinguishedChartPoint exceptionalPresentation := by
    rw [originalE11PencilGraphOpen, Scheme.Hom.comp_apply, e11RawAffinePencilGraphOpen_origin]
    apply PrimeSpectrum.ext
    exact distinguished_chart_prime.symm
  change originalPencilGlobalFamilyChart 0 (distinguishedChartPoint exceptionalPresentation) =
    originalPencilGlobalFamilyChart 0 (originalE11PencilGraphOpen e11RawPencilGraphOriginPoint)
  exact congrArg (originalPencilGlobalFamilyChart 0) h.symm

def fixedOriginLocalEquiv : E11RawFixedOriginLocalRing ≃+* InvariantOriginLocalRing :=
  rawPointedRingEquiv invariantEquiv.toRingEquiv originPrime

def exceptionalChartLocalEquiv :
    Localization.AtPrime (distinguishedChartPoint exceptionalPresentation).asIdeal ≃+*
      E11RawAffinePencilOriginLocalRing :=
  IsLocalization.ringEquivOfRingEquiv
    (M := (distinguishedChartPoint exceptionalPresentation).asIdeal.primeCompl)
    (T := e11RawAffinePencilOriginPrime.primeCompl)
    _ _ originalE11PencilAlgebraEquiv.toRingEquiv (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact fun h => hx (distinguished_chart_prime.symm ▸ h)
      · intro hy
        refine ⟨originalE11PencilAlgebraEquiv.symm y, ?_, originalE11PencilAlgebraEquiv.apply_symm_apply y⟩
        intro h
        apply hy
        have hx : originalE11PencilAlgebraEquiv.symm y ∈
            e11RawAffinePencilOriginPrime.comap originalE11PencilAlgebraEquiv.toRingHom :=
          distinguished_chart_prime ▸ h
        change originalE11PencilAlgebraEquiv (originalE11PencilAlgebraEquiv.symm y) ∈ e11RawAffinePencilOriginPrime at hx
        rwa [AlgEquiv.apply_symm_apply] at hx)

abbrev exceptionalPoint := distinguishedChartPoint exceptionalPresentation

local instance exceptionalAtPrimeAlgebra :
    Algebra (ChartRing 0) (Localization.AtPrime exceptionalPoint.asIdeal) :=
  inferInstanceAs (Algebra (ChartRing 0) (Localization exceptionalPoint.asIdeal.primeCompl))

abbrev ExceptionalGlobalStalk :=
  originalPencil.scheme.presheaf.stalk (originalPencil.chart 0 exceptionalPoint)

def exceptionalGlobalStalkEquiv :
    ExceptionalGlobalStalk ≃+* Localization.AtPrime exceptionalPoint.asIdeal := by
  letI := originalPencil.stalkIso 0 exceptionalPoint
  exact (asIso ((originalPencil.chart 0).stalkMap exceptionalPoint) ≪≫
    Spec.stalkIso (CommRingCat.of (ChartRing 0)) exceptionalPoint).commRingCatIsoToRingEquiv

def exceptionalPointedLocalEquiv : ExceptionalGlobalStalk ≃+* InvariantOriginLocalRing :=
  exceptionalGlobalStalkEquiv.trans
    (exceptionalChartLocalEquiv.trans
      (e11RawAffinePencilOriginFixedLocalEquiv.trans fixedOriginLocalEquiv))

def exceptionalPointedCompletionEquiv :
    Completion ExceptionalGlobalStalk ≃+* InvariantOriginCompletion :=
  rawLocalCompletionEquiv exceptionalPointedLocalEquiv

private theorem exceptionalGlobalStalkEquiv_germ (a : ChartRing 0) :
    exceptionalGlobalStalkEquiv (chartGerm originalPencil exceptionalPoint a) =
      algebraMap (ChartRing 0) (Localization.AtPrime exceptionalPoint.asIdeal) a := by
  let R := CommRingCat.of (ChartRing 0)
  let k := (originalPencil.chart 0).stalkMap exceptionalPoint
  letI : IsIso k := originalPencil.stalkIso 0 exceptionalPoint
  let e := Spec.stalkIso R exceptionalPoint
  let g := (Spec R).presheaf.germ ⊤ exceptionalPoint trivial
  have h : ((Scheme.ΓSpecIso R).inv ≫ g ≫ inv k) ≫ k ≫ e.hom =
      CommRingCat.ofHom (algebraMap R (Localization.AtPrime exceptionalPoint.asIdeal)) := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  exact congrArg (fun m => m.hom a) h

theorem invariantSparse_augmentation : originAugmentation invariantSparse = 1 := by
  unfold originAugmentation
  rw [RingHom.comp_apply]
  change MvPolynomial.constantCoeff invariantSparse.val = 1
  simp [invariantSparse]

theorem invariantSparse_isUnit : IsUnit (invariantLocalImage invariantSparse) := by
  have h : invariantSparse ∈ originPrime.primeCompl := by
    change originAugmentation invariantSparse ≠ 0
    rw [invariantSparse_augmentation]
    exact one_ne_zero
  exact IsLocalization.map_units InvariantOriginLocalRing ⟨invariantSparse, h⟩

def invariantSparseUnit : InvariantOriginLocalRingˣ :=
  invariantSparse_isUnit.unit

theorem invariantSparseUnit_value :
    (invariantSparseUnit : InvariantOriginLocalRing) = invariantLocalImage invariantSparse :=
  invariantSparse_isUnit.unit_spec

private theorem exceptionalChartLocalEquiv_coeff (a : ChartRing 0) :
    exceptionalChartLocalEquiv
      (algebraMap (ChartRing 0) (Localization.AtPrime exceptionalPoint.asIdeal) a) =
    algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilOriginLocalRing
      (originalE11PencilAlgebraEquiv a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ a

private theorem affineOriginFixedLocalEquiv_coeff (a : E11EvenBaseAlgebra ℂ) :
    e11RawAffinePencilOriginFixedLocalEquiv
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilOriginLocalRing
        (Ideal.Quotient.mk _ (Polynomial.C a))) =
      algebraMap e11EvenPolynomialInvariantSubalgebra E11RawFixedOriginLocalRing
        (e11EvenBaseAlgebraEquivFixed a) := by
  change e11RawPencilOriginFixedLocalEquiv (e11RawAffinePencilOriginLocalToGraphEquiv _) = _
  rw [e11RawAffinePencilOriginLocalToGraphEquiv_coeff]
  change e11RawOriginFixedLocalEquiv (e11RawOpenOriginLocalEquiv
    (e11RawPencilPointedGraphEquiv (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
      (e11RawAffinePencilOpenGraphEquiv
        (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
          (Ideal.Quotient.mk _ (Polynomial.C a))))))) = _
  rw [e11RawAffinePencilOpenGraphEquiv_coeff, e11RawPencilPointedGraphEquiv_coeff,
    e11RawSparsePencilGraphEquiv.commutes]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [e11RawOpenOriginLocalEquiv_coeff, e11RawOriginFixedLocalEquiv_coeff]

def exceptionalLocalGerm : ChartRing 0 →+* InvariantOriginLocalRing :=
  exceptionalPointedLocalEquiv.toRingHom.comp (chartGerm originalPencil exceptionalPoint)

theorem exceptionalLocalGerm_coeff (a : Coefficients 0) :
    exceptionalLocalGerm (Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (Polynomial.C a)) =
      invariantLocalImage (evenBaseToInvariant (originalE11ConeAlgebraEquiv a)) := by
  change fixedOriginLocalEquiv (e11RawAffinePencilOriginFixedLocalEquiv
    (exceptionalChartLocalEquiv (exceptionalGlobalStalkEquiv
      (chartGerm originalPencil exceptionalPoint _)))) = _
  rw [exceptionalGlobalStalkEquiv_germ, exceptionalChartLocalEquiv_coeff]
  let a₀ : OriginalPencilConeAlgebra 0 := a
  have h := originalE11PencilAlgebraEquiv_coefficient a₀
  refine (congrArg (fun x => fixedOriginLocalEquiv (e11RawAffinePencilOriginFixedLocalEquiv
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilOriginLocalRing x))) h).trans ?_
  rw [affineOriginFixedLocalEquiv_coeff]
  exact rawPointedRingEquiv_coeff invariantEquiv.toRingEquiv originPrime _

theorem exceptionalLocalGerm_quartic :
    exceptionalLocalGerm (Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (Polynomial.C (centralSection 0))) =
      invariantLocalImage invariantQuartic := by
  rw [exceptionalLocalGerm_coeff]
  change invariantLocalImage (evenBaseToInvariant (originalE11ConeAlgebraEquiv (originalPencilCentralSection 0))) = _
  rw [originalE11ConeAlgebraEquiv_central]
  exact congrArg invariantLocalImage invariantEquiv_quartic

theorem exceptionalLocalGerm_sparse :
    exceptionalLocalGerm exceptionalSparseValue = invariantLocalImage invariantSparse := by
  change exceptionalLocalGerm (Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (Polynomial.C (sparseSection 0))) = _
  rw [exceptionalLocalGerm_coeff]
  change invariantLocalImage (evenBaseToInvariant (originalE11ConeAlgebraEquiv (originalPencilSparseSection 0))) = _
  rw [originalE11ConeAlgebraEquiv_sparse, evenBaseToInvariant_sparse]

theorem exceptionalLocalGerm_parameterX :
    exceptionalLocalGerm (chartParameterValue 0 Polynomial.X) =
      -(↑invariantSparseUnit⁻¹ * invariantLocalImage invariantQuartic) := by
  let t : ChartRing 0 := Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) Polynomial.X
  let q : ChartRing 0 := Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (Polynomial.C (centralSection 0))
  let b : ChartRing 0 := exceptionalSparseValue
  have h : q + t * b = 0 := originalPencilChart_equation 0
  have ht : chartParameterValue 0 Polynomial.X = t := by
    rw [chartParameterValue, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
  rw [ht]
  let x := exceptionalLocalGerm t
  let u := invariantSparseUnit
  let Q := invariantLocalImage invariantQuartic
  have he : Q + x * (u : InvariantOriginLocalRing) = 0 := by
    have h' := (map_add exceptionalLocalGerm q (t * b)).symm.trans
      ((congrArg (fun a : ChartRing 0 => exceptionalLocalGerm a) h).trans (map_zero exceptionalLocalGerm))
    rw [map_mul exceptionalLocalGerm t b] at h'
    change exceptionalLocalGerm q + x * exceptionalLocalGerm exceptionalSparseValue = 0 at h'
    change exceptionalLocalGerm (Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (Polynomial.C (centralSection 0))) +
      x * exceptionalLocalGerm exceptionalSparseValue = 0 at h'
    rw [exceptionalLocalGerm_quartic, exceptionalLocalGerm_sparse] at h'
    exact (congrArg (fun r => Q + x * r) invariantSparseUnit_value).trans h'
  have hx : x * (u : InvariantOriginLocalRing) = -Q :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
  calc
    x = (x * (u : InvariantOriginLocalRing)) * (↑u⁻¹ : InvariantOriginLocalRing) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [hx]; change -Q * (↑u⁻¹ : InvariantOriginLocalRing) = -((↑u⁻¹ : InvariantOriginLocalRing) * Q); ring

theorem exceptionalLocalGerm_parameter :
    exceptionalLocalGerm.comp (chartParameterValue 0) =
      Polynomial.eval₂RingHom (invariantLocalImage.comp (algebraMap ℂ invariantRing))
        (-(↑invariantSparseUnit⁻¹ * invariantLocalImage invariantQuartic)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, chartParameterValue, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [exceptionalLocalGerm_coeff]
    exact congrArg invariantLocalImage
      ((congrArg evenBaseToInvariant (originalE11ConeAlgebraEquiv.commutes c)).trans (evenBaseToInvariant.commutes c))
  · simpa only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using
      exceptionalLocalGerm_parameterX

theorem exceptionalPointedCompletionEquiv_germ (a : ChartRing 0) :
    exceptionalPointedCompletionEquiv (completeGerm originalPencil exceptionalPoint a) =
      invariantCompleteImage (exceptionalLocalGerm a) :=
  rawLocalCompletionEquiv_of exceptionalPointedLocalEquiv (chartGerm originalPencil exceptionalPoint a)

/-- The pointed completion and parameter statement for the independently
specified exceptional chart, with the original global chart inclusion. -/
def pointedGerm : PointedGerm originalPencil where
  chartEquiv := exceptionalPresentation
  chartQuartic := exceptionalPresentation_quartic
  chartSparse := exceptionalPresentation_sparse
  chartParameter := exceptionalPresentation_parameter
  completionEquiv := exceptionalPointedCompletionEquiv
  sparseUnit := invariantSparseUnit
  sparseUnit_value := invariantSparseUnit_value
  quartic := (exceptionalPointedCompletionEquiv_germ _).trans
    (congrArg invariantCompleteImage exceptionalLocalGerm_quartic)
  parameter f := (exceptionalPointedCompletionEquiv_germ _).trans
    (congrArg invariantCompleteImage (RingHom.congr_fun exceptionalLocalGerm_parameter f))

end
end E11Palomar

#print axioms E11Palomar.pointedGerm
#print axioms E11Palomar.exceptionalLocalGerm_parameter
