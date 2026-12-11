module

public import E11Paper1.OriginalPencilGlobalSourceConsumer
public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section

namespace E11Paper1
open CategoryTheory AlgebraicGeometry
noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- Ring equivalences identify each actual infinitesimal neighbourhood. -/
def rawAdicLevelEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : J = I.map e.toRingHom) (n : ℕ) :
    R ⧸ (I ^ n • ⊤ : Ideal R) ≃+* S ⧸ (J ^ n • ⊤ : Ideal S) :=
  Ideal.quotientEquiv _ _ e (by simp [Ideal.map_pow, h])

theorem rawAdicLevelEquiv_transition {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : J = I.map e.toRingHom) {m n : ℕ} (hmn : m ≤ n)
    (x : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    AdicCompletion.transitionMap J S hmn (rawAdicLevelEquiv e I J h n x) =
      rawAdicLevelEquiv e I J h m (AdicCompletion.transitionMap I R hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem rawAdicLevelEquiv_symm_transition {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : J = I.map e.toRingHom) {m n : ℕ} (hmn : m ≤ n)
    (x : S ⧸ (J ^ n • ⊤ : Ideal S)) :
    AdicCompletion.transitionMap I R hmn ((rawAdicLevelEquiv e I J h n).symm x) =
      (rawAdicLevelEquiv e I J h m).symm (AdicCompletion.transitionMap J S hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The inverse limit of those ring equivalences, not a module-only comparison. -/
def rawAdicRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : J = I.map e.toRingHom) :
    AdicCompletion I R ≃+* AdicCompletion J S where
  toFun x := ⟨fun n => rawAdicLevelEquiv e I J h n (x.val n), by
    intro m n hmn
    rw [rawAdicLevelEquiv_transition, x.property hmn]⟩
  invFun x := ⟨fun n => (rawAdicLevelEquiv e I J h n).symm (x.val n), by
    intro m n hmn
    rw [rawAdicLevelEquiv_symm_transition, x.property hmn]⟩
  left_inv x := Subtype.ext (funext fun n => (rawAdicLevelEquiv e I J h n).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun n => (rawAdicLevelEquiv e I J h n).apply_symm_apply _)
  map_mul' x y := Subtype.ext (funext fun n => (rawAdicLevelEquiv e I J h n).map_mul _ _)
  map_add' x y := Subtype.ext (funext fun n => (rawAdicLevelEquiv e I J h n).map_add _ _)

theorem rawAdicRingEquiv_of {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : J = I.map e.toRingHom) (a : R) :
    rawAdicRingEquiv e I J h (AdicCompletion.of I R a) =
      AdicCompletion.of J S (e a) := by
  apply Subtype.ext
  funext n
  rfl

theorem rawLocalRingEquiv_maximalIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map e.toRingHom := by
  ext a
  rw [show (IsLocalRing.maximalIdeal R).map e.toRingHom =
    (IsLocalRing.maximalIdeal R).comap e.symm.toRingHom from
      Ideal.map_comap_of_equiv e, Ideal.mem_comap]
  change ¬ IsUnit a ↔ ¬ IsUnit (e.symm a)
  exact not_congr (isUnit_map_iff e.symm a).symm

def rawLocalCompletionEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal S) S :=
  rawAdicRingEquiv e _ _ (rawLocalRingEquiv_maximalIdeal e)

theorem rawLocalCompletionEquiv_of {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (a : R) :
    rawLocalCompletionEquiv e (AdicCompletion.of (IsLocalRing.maximalIdeal R) R a) =
      AdicCompletion.of (IsLocalRing.maximalIdeal S) S (e a) :=
  rawAdicRingEquiv_of e _ _ _ a

/-- The point is in the ACTUAL eleven-chart global original pencil. -/
def originalE11GlobalOriginPoint : OriginalPencilGlobalFamily :=
  originalE11GlobalGraphOpen e11RawPencilGraphOriginPoint

abbrev E11GlobalOriginStalk :=
  OriginalPencilGlobalFamily.presheaf.stalk originalE11GlobalOriginPoint

/-- The actual open immersion identifies the global stalk with the graph stalk. -/
def originalE11GlobalOriginStalkEquiv :
    E11GlobalOriginStalk ≃+* E11RawPencilOriginLocalRing :=
  (asIso (originalE11GlobalGraphOpen.stalkMap e11RawPencilGraphOriginPoint)).commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso (CommRingCat.of E11RawSparsePencilChart)
      e11RawPencilGraphOriginPoint).commRingCatIsoToRingEquiv

def originalE11GlobalOriginFixedStalkEquiv :
    E11GlobalOriginStalk ≃+* E11RawFixedOriginLocalRing :=
  originalE11GlobalOriginStalkEquiv.trans e11RawPencilOriginFixedLocalEquiv

abbrev E11GlobalOriginCompletion :=
  AdicCompletion (R := E11GlobalOriginStalk)
    (IsLocalRing.maximalIdeal E11GlobalOriginStalk) E11GlobalOriginStalk

abbrev E11FixedOriginCompletion :=
  AdicCompletion (R := E11RawFixedOriginLocalRing)
    (IsLocalRing.maximalIdeal E11RawFixedOriginLocalRing)
    E11RawFixedOriginLocalRing

/-- Formal germ comparison in the maximal-ideal-adic completed local-ring category. -/
def originalE11GlobalOriginCompletionEquiv :
    E11GlobalOriginCompletion ≃+* E11FixedOriginCompletion :=
  rawLocalCompletionEquiv originalE11GlobalOriginFixedStalkEquiv

/-- Every graph coefficient is retained, hence this is more than an abstract ring isomorphism. -/
theorem originalE11GlobalOriginCompletionEquiv_coeff (a : E11RawPencilOriginLocalRing) :
    originalE11GlobalOriginCompletionEquiv
      (AdicCompletion.of _ E11GlobalOriginStalk
        (originalE11GlobalOriginStalkEquiv.symm a)) =
      AdicCompletion.of _ E11RawFixedOriginLocalRing
        (e11RawPencilOriginFixedLocalEquiv a) := by
  rw [originalE11GlobalOriginCompletionEquiv, rawLocalCompletionEquiv_of]
  simp [originalE11GlobalOriginFixedStalkEquiv]

def originalE11GraphParameterHom : Polynomial ℂ →+* E11RawSparsePencilChart :=
  e11RawAffinePencilToGraphHom.comp
    (originalE11PencilAlgebraEquiv.toRingHom.comp (originalPencilChartToParameterHom 0))

theorem originalE11GraphParameterHom_X :
    originalE11GraphParameterHom Polynomial.X = Ideal.Quotient.mk _ Polynomial.X := by
  unfold originalE11GraphParameterHom
  simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
    Polynomial.coe_mapRingHom, Polynomial.map_X]
  change e11RawAffinePencilToGraphHom
    (originalE11PencilAlgebraEquiv (originalPencilChartParameter 0)) = _
  rw [originalE11PencilAlgebraEquiv_parameter]
  exact e11RawAffinePencilOpenGraphEquiv_parameter

/-- Compatibility with the FULL parameter map of the actual global source. -/
theorem originalE11GlobalGraphOpen_over_originalParameter :
    originalE11GlobalGraphOpen ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom originalE11GraphParameterHom) := by
  unfold originalE11GlobalGraphOpen originalE11PencilGraphOpen
  rw [Category.assoc, Category.assoc,
    originalPencilGlobalFamilyChart_over_complex_parameter]
  rw [e11RawAffinePencilGraphOpen_eq]
  change Spec.map (CommRingCat.ofHom e11RawAffinePencilToGraphHom) ≫
    Spec.map (CommRingCat.ofHom originalE11PencilAlgebraEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (originalPencilChartToParameterHom 0)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem originalE11GlobalOriginCompletionEquiv_quartic :
    originalE11GlobalOriginCompletionEquiv
      (AdicCompletion.of _ E11GlobalOriginStalk
        (originalE11GlobalOriginStalkEquiv.symm
          (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
            (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart
              e11RawLocalizedQuartic)))) =
      AdicCompletion.of _ E11RawFixedOriginLocalRing
        (algebraMap e11EvenPolynomialInvariantSubalgebra E11RawFixedOriginLocalRing
          (e11EvenBaseAlgebraEquivFixed (e11BaseQuarticMonomial ℂ))) := by
  rw [originalE11GlobalOriginCompletionEquiv_coeff,
    e11RawPencilOriginFixedLocalEquiv_quartic]

theorem originalE11GlobalOriginCompletionEquiv_parameter :
    originalE11GlobalOriginCompletionEquiv
      (AdicCompletion.of _ E11GlobalOriginStalk
        (originalE11GlobalOriginStalkEquiv.symm
          (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
            (originalE11GraphParameterHom Polynomial.X)))) =
      AdicCompletion.of _ E11RawFixedOriginLocalRing
        (e11RawOriginFixedLocalEquiv
          (-((↑e11RawOriginParameterUnit⁻¹ : E11RawOriginLocalRing) *
            algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing
              (e11BaseQuarticMonomial ℂ)))) := by
  rw [originalE11GlobalOriginCompletionEquiv_coeff, originalE11GraphParameterHom_X]
  change AdicCompletion.of _ E11RawFixedOriginLocalRing
    (e11RawOriginFixedLocalEquiv (e11RawPencilOriginLocalEquiv _)) = _
  rw [e11RawPencilOriginLocalEquiv_parameter]

/-- The same comparison preserves ALL polynomials in the original parameter. -/
theorem originalE11GlobalOriginCompletionEquiv_fullParameter (f : Polynomial ℂ) :
    originalE11GlobalOriginCompletionEquiv
      (AdicCompletion.of _ E11GlobalOriginStalk
        (originalE11GlobalOriginStalkEquiv.symm
          (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
            (originalE11GraphParameterHom f)))) =
      AdicCompletion.of _ E11RawFixedOriginLocalRing
        (e11RawPencilOriginFixedLocalEquiv
          (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
            (originalE11GraphParameterHom f))) :=
  originalE11GlobalOriginCompletionEquiv_coeff _

/-- Concrete pointed formal occurrence preserving every graph coefficient. -/
def E11DegreeOneConcreteFormalOccurrence : Prop :=
  ∃ p : OriginalPencilGlobalFamily,
    ∃ e : OriginalPencilGlobalFamily.presheaf.stalk p ≃+* E11RawPencilOriginLocalRing,
    ∃ E : AdicCompletion (R := OriginalPencilGlobalFamily.presheaf.stalk p)
        (IsLocalRing.maximalIdeal (OriginalPencilGlobalFamily.presheaf.stalk p))
        (OriginalPencilGlobalFamily.presheaf.stalk p) ≃+* E11FixedOriginCompletion,
      ∀ a : E11RawPencilOriginLocalRing,
        E (AdicCompletion.of _ _ (e.symm a)) =
          AdicCompletion.of _ E11RawFixedOriginLocalRing
            (e11RawPencilOriginFixedLocalEquiv a)

theorem originalE11Global_concreteFormalOccurrence :
    E11DegreeOneConcreteFormalOccurrence :=
  ⟨originalE11GlobalOriginPoint, originalE11GlobalOriginStalkEquiv,
    originalE11GlobalOriginCompletionEquiv, originalE11GlobalOriginCompletionEquiv_coeff⟩

end
end E11Paper1
