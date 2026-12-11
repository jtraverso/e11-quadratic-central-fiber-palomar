module

public import E11Paper1.Chart4.BZeroSaturationTask

@[expose] public section

/-!
# Proofs of the B-zero saturation / ratio-ring gate (T1-F subgate, revision 51)

All exact propositions of `E11Paper1.Chart4.BZeroSaturationTask` are proved here, for the two
UNLOCALIZED incidence quotients of `C[x0,x1,x2,x3,t,h]`:

* x0-side ideal `(B - x0*h, x1*x2*x3 + t*h)`, denominator `x0`;
* B-side ideal `(x0 - B*h, h*x1*x2*x3 + t)`, denominator `B`.

Cancellation is proved directly in the polynomial ring, without inverting `x0` or `B`
in the incidence chart and without any comaximality of `x0` and `B` (they vanish
simultaneously at the B-zero point).

* x0-side: reduce modulo `x0` (substitution `x0 ↦ 0`); there `B` becomes
  `B0 = x3^2 + x1^4 + 1 + x2^4`, which is relatively prime to `x1*x2*x3 + t*h`
  (a common divisor of both is independent of `t,h` by a degree count, and then
  `∂_t ∂_h (x1*x2*x3 + t*h) = 1` forces it to be a unit).
* B-side: eliminate `t` (substitution `t ↦ -h*x1*x2*x3`) and use that `x0` is prime
  and does not divide `B`.

The graph presentation uses the actual ambient map `aeval` sending the coordinates and
`t` to the original ones and `h` to the actual slope `B/x0` (resp. `x0/B`) in the
localization of the ORIGINAL source. The kernel is computed by building the inverse map
from the localized source into the localized incidence quotient and then saturating.
-/

namespace E11Paper1.Chart4.BZeroSaturationTask
noncomputable section
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

/-! ## Polynomial algebra in `C[x0,x1,x2,x3,t,h]` -/

/-- Substitution of a single variable. -/
def substVar (i : Fin 6) (v : BZeroIncidenceAmbient) :
    BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient :=
  aeval (Function.update X i v)

theorem sub_substVar_mem (i : Fin 6) (v f : BZeroIncidenceAmbient) :
    f - substVar i v f ∈ Ideal.span {X i - v} := by
  rw [← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ ℂ (Ideal.span {X i - v})).comp (substVar i v) =
      Ideal.Quotient.mkₐ ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [substVar, AlgHom.comp_apply, aeval_X, Function.update_self,
        Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      have : v - X j = -(X j - v) := by ring
      rw [this]
      exact (Ideal.span {X j - v}).neg_mem (Ideal.mem_span_singleton_self _)
    · simp [substVar, hj]
  exact (congrArg (fun F => F f) this).symm

theorem exists_X_mul_of_substVar (i : Fin 6) (f : BZeroIncidenceAmbient) :
    ∃ q, f = substVar i 0 f + X i * q := by
  have := sub_substVar_mem i 0 f
  rw [sub_zero, Ideal.mem_span_singleton'] at this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by rw [mul_comm, hq]; ring⟩

/-- The original sparse section `B` in the incidence ambient, explicitly. -/
theorem ambientSparse_explicit :
    bZeroIncidenceAmbientSparse =
      X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 := by
  rw [bZeroIncidenceAmbientSparse, bZeroIncidenceSparse_explicit]
  simp [bZeroIncidenceAmbientCoordinates]

/-- `B` restricted to `x0 = 0`. -/
def sparseAtZero : BZeroIncidenceAmbient := X 3 ^ 2 + X 1 ^ 4 + 1 + X 2 ^ 4

/-- The second x0-side relation `x1*x2*x3 + t*h`. -/
def x0SecondRelation : BZeroIncidenceAmbient := X 1 * X 2 * X 3 + X 4 * X 5

theorem notMem_vars_of_degreeOf_eq_zero (i : Fin 6) (p : BZeroIncidenceAmbient)
    (h : degreeOf i p = 0) : i ∉ p.vars := by
  intro hi
  rw [mem_vars] at hi
  obtain ⟨m, hm, hmi⟩ := hi
  have := monomial_le_degreeOf i hm
  rw [Finsupp.mem_support_iff] at hmi
  omega

theorem degreeOf_sparseAtZero (i : Fin 6) (hi : i = 4 ∨ i = 5) :
    degreeOf i sparseAtZero = 0 := by
  have h1 : ∀ j : Fin 6, j ≠ i → degreeOf i (X j : BZeroIncidenceAmbient) = 0 := by
    intro j hj; classical rw [degreeOf_X]; simp [Ne.symm hj]
  have := degreeOf_add_le i (X 3 ^ 2 + X 1 ^ 4 + 1 : BZeroIncidenceAmbient) (X 2 ^ 4)
  have := degreeOf_add_le i (X 3 ^ 2 + X 1 ^ 4 : BZeroIncidenceAmbient) 1
  have := degreeOf_add_le i (X 3 ^ 2 : BZeroIncidenceAmbient) (X 1 ^ 4)
  have := degreeOf_pow_le i (X 3 : BZeroIncidenceAmbient) 2
  have := degreeOf_pow_le i (X 1 : BZeroIncidenceAmbient) 4
  have := degreeOf_pow_le i (X 2 : BZeroIncidenceAmbient) 4
  have := degreeOf_one (R := ℂ) (σ := Fin 6) i
  have := h1 3 (by omega)
  have := h1 2 (by omega)
  have := h1 1 (by omega)
  unfold sparseAtZero
  omega

theorem sparseAtZero_ne_zero : sparseAtZero ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (0 : Fin 6 → ℂ)) h
  simp [sparseAtZero] at this

theorem pderiv_eq_zero_of_dvd_sparseAtZero (d : BZeroIncidenceAmbient)
    (hd : d ∣ sparseAtZero) (i : Fin 6) (hi : i = 4 ∨ i = 5) : pderiv i d = 0 := by
  obtain ⟨c, hc⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; exact sparseAtZero_ne_zero (by simpa using hc)
  have hc0 : c ≠ 0 := by rintro rfl; exact sparseAtZero_ne_zero (by simpa using hc)
  have h := degreeOf_mul_eq (n := i) hd0 hc0
  rw [← hc, degreeOf_sparseAtZero i hi] at h
  exact pderiv_eq_zero_of_notMem_vars (notMem_vars_of_degreeOf_eq_zero i d (by omega))

/-- UFD relative primality (NOT ring comaximality) of `B0` and `x1*x2*x3 + t*h`. -/
theorem isRelPrime_sparseAtZero_x0SecondRelation :
    IsRelPrime sparseAtZero x0SecondRelation := by
  intro d hd1 hd2
  obtain ⟨e, he⟩ := hd2
  have h5 := pderiv_eq_zero_of_dvd_sparseAtZero d hd1 5 (by simp)
  have h4 := pderiv_eq_zero_of_dvd_sparseAtZero d hd1 4 (by simp)
  have key := congrArg (fun p => pderiv 4 (pderiv 5 p)) he
  simp only [x0SecondRelation, Derivation.leibniz, h5, h4, smul_eq_mul, mul_zero,
    add_zero] at key
  simp [pderiv_X] at key
  exact IsUnit.of_mul_eq_one _ key.symm

/-- Core x0-cancellation in the polynomial ring. -/
theorem x0_cancel_core (f a b : BZeroIncidenceAmbient)
    (h : X 0 * f = a * (bZeroIncidenceAmbientSparse - X 0 * X 5) + b * x0SecondRelation) :
    ∃ a' b' : BZeroIncidenceAmbient,
      f = a' * (bZeroIncidenceAmbientSparse - X 0 * X 5) + b' * x0SecondRelation := by
  have hπ0 : substVar 0 0 (X 0) = 0 := by simp [substVar]
  have hπS : substVar 0 0 bZeroIncidenceAmbientSparse = sparseAtZero := by
    simp [substVar, ambientSparse_explicit, sparseAtZero, Function.update]
  have hπG : substVar 0 0 x0SecondRelation = x0SecondRelation := by
    simp [substVar, x0SecondRelation, Function.update]
  have hπ5 : substVar 0 0 (X 5) = X 5 := by simp [substVar, Function.update]
  have h' := congrArg (substVar 0 0) h
  simp only [map_mul, map_add, map_sub, hπ0, hπS, hπG, hπ5, zero_mul, sub_zero] at h'
  have hdvd : sparseAtZero ∣ x0SecondRelation * substVar 0 0 b := by
    refine ⟨-substVar 0 0 a, ?_⟩
    linear_combination -h'
  obtain ⟨c, hc⟩ := isRelPrime_sparseAtZero_x0SecondRelation.dvd_of_dvd_mul_left hdvd
  have hpa : substVar 0 0 a = -(c * x0SecondRelation) := by
    apply mul_left_cancel₀ sparseAtZero_ne_zero
    linear_combination -h' - x0SecondRelation * hc
  obtain ⟨a', ha'⟩ := exists_X_mul_of_substVar 0 a
  obtain ⟨b', hb'⟩ := exists_X_mul_of_substVar 0 b
  obtain ⟨k, hk⟩ := exists_X_mul_of_substVar 0 bZeroIncidenceAmbientSparse
  rw [hπS] at hk
  rw [hpa] at ha'
  rw [hc] at hb'
  refine ⟨a', b' + c * (X 5 - k), ?_⟩
  apply mul_left_cancel₀ (X_ne_zero (0 : Fin 6) : (X 0 : BZeroIncidenceAmbient) ≠ 0)
  rw [h, ha', hb']
  linear_combination (-(c * x0SecondRelation)) * hk

theorem not_X0_dvd_ambientSparse : ¬ (X 0 : BZeroIncidenceAmbient) ∣ bZeroIncidenceAmbientSparse := by
  rintro ⟨w, hw⟩
  have := congrArg (MvPolynomial.eval (0 : Fin 6 → ℂ)) hw
  simp [ambientSparse_explicit] at this

/-- Core B-cancellation in the polynomial ring. -/
theorem sparse_cancel_core (f a b : BZeroIncidenceAmbient)
    (h : bZeroIncidenceAmbientSparse * f =
      a * (X 0 - bZeroIncidenceAmbientSparse * X 5) + b * (X 5 * X 1 * X 2 * X 3 + X 4)) :
    ∃ a' b' : BZeroIncidenceAmbient,
      f = a' * (X 0 - bZeroIncidenceAmbientSparse * X 5) +
        b' * (X 5 * X 1 * X 2 * X 3 + X 4) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = substVar 4 (-(X 5 * X 1 * X 2 * X 3)) := ⟨_, rfl⟩
  have hσS : σ bZeroIncidenceAmbientSparse = bZeroIncidenceAmbientSparse := by
    simp [hσ, substVar, ambientSparse_explicit, Function.update]
  have hσ0 : σ (X 0) = X 0 := by simp [hσ, substVar, Function.update]
  have hσ5 : σ (X 5) = X 5 := by simp [hσ, substVar, Function.update]
  have hσr : σ (X 5 * X 1 * X 2 * X 3 + X 4) = 0 := by
    simp [hσ, substVar, Function.update]
  have h' := congrArg σ h
  rw [map_mul, map_add, map_mul, map_mul, map_sub, map_mul, hσS, hσ0, hσ5, hσr,
    mul_zero, add_zero] at h'
  have hdvd : (X 0 : BZeroIncidenceAmbient) ∣
      bZeroIncidenceAmbientSparse * (σ f + X 5 * σ a) :=
    ⟨σ a, by linear_combination h'⟩
  obtain ⟨r, hr⟩ := ((X_prime (R := ℂ) (σ := Fin 6) (i := 0)).dvd_or_dvd hdvd).resolve_left
    not_X0_dvd_ambientSparse
  have hv : σ a = bZeroIncidenceAmbientSparse * r := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 6) : (X 0 : BZeroIncidenceAmbient) ≠ 0)
    linear_combination -h' + bZeroIncidenceAmbientSparse * hr
  have hm := sub_substVar_mem 4 (-(X 5 * X 1 * X 2 * X 3)) f
  rw [← hσ, Ideal.mem_span_singleton'] at hm
  obtain ⟨q, hq⟩ := hm
  refine ⟨r, q, ?_⟩
  linear_combination -hq + hr - X 5 * hv

/-! ## Saturation and regularity in the unlocalized quotients -/

theorem bZeroIncidenceIdeal_eq_pair (side : BZeroIncidenceSide) :
    bZeroIncidenceIdeal side =
      Ideal.span {bZeroIncidenceRelations side 0, bZeroIncidenceRelations side 1} := by
  rw [bZeroIncidenceIdeal]
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

theorem saturation_step (side : BZeroIncidenceSide) (f : BZeroIncidenceAmbient)
    (h : ambientDenominator side * f ∈ bZeroIncidenceIdeal side) :
    f ∈ bZeroIncidenceIdeal side := by
  rw [bZeroIncidenceIdeal_eq_pair, Ideal.mem_span_pair] at h ⊢
  obtain ⟨a, b, hab⟩ := h
  cases side with
  | x0 =>
    obtain ⟨a', b', h'⟩ := x0_cancel_core f a b (by
      simpa [ambientDenominator, bZeroIncidenceRelations, x0SecondRelation] using hab.symm)
    exact ⟨a', b', by rw [h']; simp [bZeroIncidenceRelations, x0SecondRelation]⟩
  | sparse =>
    obtain ⟨a', b', h'⟩ := sparse_cancel_core f a b (by
      simpa [ambientDenominator, bZeroIncidenceRelations] using hab.symm)
    exact ⟨a', b', by rw [h']; simp [bZeroIncidenceRelations]⟩

/-- **SaturationGoal** for both sides: saturation by EVERY power of the denominator. -/
theorem saturationGoal (side : BZeroIncidenceSide) : SaturationGoal side := by
  intro n
  induction n with
  | zero => intro f h; simpa using h
  | succ n ih =>
    intro f h
    apply ih
    apply saturation_step side
    rw [← mul_assoc, ← pow_succ']
    exact h

theorem saturationGoal_x0 : SaturationGoal .x0 := saturationGoal .x0
theorem saturationGoal_sparse : SaturationGoal .sparse := saturationGoal .sparse

/-- **RegularGoal** for both sides: the denominator is a nonzerodivisor in the
UNLOCALIZED incidence quotient. -/
theorem regularGoal (side : BZeroIncidenceSide) : RegularGoal side := by
  intro y hy
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [chartDenominator, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (saturation_step side f hy)

theorem regularGoal_x0 : RegularGoal .x0 := regularGoal .x0
theorem regularGoal_sparse : RegularGoal .sparse := regularGoal .sparse

/-! ## The original source: coefficient evaluation and the literal pencil relation -/

theorem source_mk_C (P : MvPolynomial (Fin 4) ℂ) :
    (Ideal.Quotient.mk _ (Polynomial.C P) : Source) = aeval sourceCoordinate P := by
  have : ((Ideal.Quotient.mk _).comp Polynomial.C : MvPolynomial (Fin 4) ℂ →+* Source) =
      (aeval sourceCoordinate : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Source).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rfl
    · intro i
      simp [sourceCoordinate]
  exact RingHom.congr_fun this P

theorem sourceSparse_eq_aeval :
    sourceSparse = aeval sourceCoordinate (originalPencilSmoothSparsePolynomial 3) :=
  source_mk_C _

/-- The literal original pencil relation `x0*x1*x2*x3 + t*B = 0` in the source. -/
theorem source_relation :
    sourceCoordinate 0 * sourceCoordinate 1 * sourceCoordinate 2 * sourceCoordinate 3 +
      sourceParameter * sourceSparse = 0 := by
  have hx : Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 *
        MvPolynomial.X 2 * MvPolynomial.X 3) +
      Polynomial.X * Polynomial.C (originalPencilSmoothSparsePolynomial 3) =
      rawAffinePencilPolynomial (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3) := by
    simp [rawAffinePencilPolynomial, Fin.prod_univ_four]
  simp only [sourceCoordinate, sourceParameter, sourceSparse, ← map_mul, ← map_add]
  rw [hx]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-! ## The actual ambient graph map -/

def graphGenerators (side : BZeroIncidenceSide) : Fin 6 → GraphAmbient side :=
  ![graphCoordinate side 0, graphCoordinate side 1, graphCoordinate side 2,
    graphCoordinate side 3, graphParameter side, graphSlope side]

def graphAlgHom (side : BZeroIncidenceSide) :
    BZeroIncidenceAmbient →ₐ[ℂ] GraphAmbient side :=
  aeval (graphGenerators side)

/-- The ambient map as a ring homomorphism. -/
def graphRingHom (side : BZeroIncidenceSide) : BZeroIncidenceAmbient →+* GraphAmbient side :=
  (graphAlgHom side).toRingHom

theorem graphRingHom_X (side : BZeroIncidenceSide) (i : Fin 6) :
    graphRingHom side (X i) = graphGenerators side i := aeval_X _ _

theorem graphRingHom_coordinates (side : BZeroIncidenceSide) (k : Fin 4) :
    graphRingHom side (bZeroIncidenceAmbientCoordinates k) = graphCoordinate side k := by
  fin_cases k
  · exact graphRingHom_X side 0
  · exact graphRingHom_X side 1
  · exact graphRingHom_X side 2
  · exact graphRingHom_X side 3

/-- Coefficient polynomials in the original coordinates go to the same polynomials in
the original source coordinates. -/
theorem graphRingHom_aeval (side : BZeroIncidenceSide) (a : MvPolynomial (Fin 4) ℂ) :
    graphRingHom side (aeval bZeroIncidenceAmbientCoordinates a) =
      algebraMap Source (GraphAmbient side) (aeval sourceCoordinate a) := by
  have h1 := MvPolynomial.comp_aeval_apply bZeroIncidenceAmbientCoordinates (graphAlgHom side) a
  have h2 := MvPolynomial.comp_aeval_apply sourceCoordinate
    (IsScalarTower.toAlgHom ℂ Source (GraphAmbient side)) a
  rw [IsScalarTower.coe_toAlgHom'] at h2
  refine h1.trans (h2.trans ?_).symm
  refine congrArg (fun v => aeval v a) (funext fun k => ?_)
  exact (graphRingHom_coordinates side k).symm

theorem graphRingHom_sparse (side : BZeroIncidenceSide) :
    graphRingHom side bZeroIncidenceAmbientSparse =
      algebraMap Source (GraphAmbient side) sourceSparse := by
  rw [sourceSparse_eq_aeval]
  exact graphRingHom_aeval side _

theorem ringHom_relation {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L)
    (a b c d p s : R) (h : a * b * c * d + p * s = 0) :
    φ a * φ b * φ c * φ d + φ p * φ s = 0 := by
  simpa only [map_add, map_mul, map_zero] using congrArg φ h

theorem graph_relation (side : BZeroIncidenceSide) :
    graphCoordinate side 0 * graphCoordinate side 1 * graphCoordinate side 2 *
        graphCoordinate side 3 +
      graphParameter side * algebraMap Source (GraphAmbient side) sourceSparse = 0 :=
  ringHom_relation (algebraMap Source (GraphAmbient side)) _ _ _ _ _ _ source_relation

theorem kill_x0_first {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)
    (S x0 h : A) (u : L) (hh : φ h = φ S * u) (hu : φ x0 * u = 1) :
    φ (S - x0 * h) = 0 := by
  rw [map_sub, map_mul, hh]; linear_combination (-φ S) * hu

theorem kill_x0_second {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)
    (x0 x1 x2 x3 t h S : A) (u : L) (hh : φ h = φ S * u) (hu : φ x0 * u = 1)
    (hrel : φ x0 * φ x1 * φ x2 * φ x3 + φ t * φ S = 0) :
    φ (x1 * x2 * x3 + t * h) = 0 := by
  simp only [map_add, map_mul]
  rw [hh]
  linear_combination u * hrel - φ x1 * φ x2 * φ x3 * hu

theorem kill_sparse_first {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)
    (S x0 h : A) (u : L) (hh : φ h = φ x0 * u) (hu : φ S * u = 1) :
    φ (x0 - S * h) = 0 := by
  rw [map_sub, map_mul, hh]; linear_combination (-φ x0) * hu

theorem kill_sparse_second {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)
    (x0 x1 x2 x3 t h S : A) (u : L) (hh : φ h = φ x0 * u) (hu : φ S * u = 1)
    (hrel : φ x0 * φ x1 * φ x2 * φ x3 + φ t * φ S = 0) :
    φ (h * x1 * x2 * x3 + t) = 0 := by
  simp only [map_add, map_mul]
  rw [hh]
  linear_combination u * hrel - φ t * hu

theorem ideal_le_ker (side : BZeroIncidenceSide) :
    bZeroIncidenceIdeal side ≤ RingHom.ker (graphRingHom side) := by
  rw [bZeroIncidenceIdeal, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  have hu := IsLocalization.Away.mul_invSelf (S := GraphAmbient side) (sourceDenominator side)
  have hrel := graph_relation side
  have hc0 : graphRingHom side (X 0) = graphCoordinate side 0 := graphRingHom_X side 0
  have hc1 : graphRingHom side (X 1) = graphCoordinate side 1 := graphRingHom_X side 1
  have hc2 : graphRingHom side (X 2) = graphCoordinate side 2 := graphRingHom_X side 2
  have hc3 : graphRingHom side (X 3) = graphCoordinate side 3 := graphRingHom_X side 3
  have hp : graphRingHom side (X 4) = graphParameter side := graphRingHom_X side 4
  have hs : graphRingHom side (X 5) = graphSlope side := graphRingHom_X side 5
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hp, ← graphRingHom_sparse] at hrel
  cases side <;> fin_cases k
  · refine kill_x0_first (graphRingHom .x0) _ _ _
      (IsLocalization.Away.invSelf (sourceDenominator .x0)) ?_ ?_
    · rw [hs, graphRingHom_sparse]; rfl
    · rw [hc0]; exact hu
  · refine kill_x0_second (graphRingHom .x0) (X 0) _ _ _ _ _ bZeroIncidenceAmbientSparse
      (IsLocalization.Away.invSelf (sourceDenominator .x0)) ?_ ?_ hrel
    · rw [hs, graphRingHom_sparse]; rfl
    · rw [hc0]; exact hu
  · refine kill_sparse_first (graphRingHom .sparse) _ _ _
      (IsLocalization.Away.invSelf (sourceDenominator .sparse)) ?_ ?_
    · rw [hs, hc0]; rfl
    · rw [graphRingHom_sparse]; exact hu
  · refine kill_sparse_second (graphRingHom .sparse) _ _ _ _ _ _ _
      (IsLocalization.Away.invSelf (sourceDenominator .sparse)) ?_ ?_ hrel
    · rw [hs, hc0]; rfl
    · rw [graphRingHom_sparse]; exact hu

/-! ## The inverse map from the localized source to the localized incidence quotient -/

/-- The incidence quotient localized at its own denominator (used only in the proof). -/
abbrev ChartLoc (side : BZeroIncidenceSide) := Localization.Away (chartDenominator side)

theorem chartPencilHom_coordinate (side : BZeroIncidenceSide) (k : Fin 4) :
    bZeroIncidenceChartPencilHom side (sourceCoordinate k) =
      bZeroIncidenceChartCoordinates side k := by
  rw [sourceCoordinate, bZeroIncidenceChartPencilHom_coefficient, eval₂_X]

theorem chartPencilHom_sparse (side : BZeroIncidenceSide) :
    bZeroIncidenceChartPencilHom side sourceSparse =
      Ideal.Quotient.mk _ bZeroIncidenceAmbientSparse := by
  rw [sourceSparse, bZeroIncidenceChartPencilHom_coefficient]
  exact bZeroIncidenceChart_sparse side

theorem chartPencilHom_denominator (side : BZeroIncidenceSide) :
    bZeroIncidenceChartPencilHom side (sourceDenominator side) = chartDenominator side := by
  cases side
  · exact chartPencilHom_coordinate _ 0
  · exact chartPencilHom_sparse _

def chartToLoc (side : BZeroIncidenceSide) : Source →+* ChartLoc side :=
  (algebraMap (BZeroIncidenceChartRing side) (ChartLoc side)).comp
    (bZeroIncidenceChartPencilHom side)

theorem chartToLoc_denominator_isUnit (side : BZeroIncidenceSide) :
    IsUnit (chartToLoc side (sourceDenominator side)) := by
  rw [chartToLoc, RingHom.comp_apply, chartPencilHom_denominator]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The comparison map `Source[1/den] → (incidence quotient)[1/den]`. -/
def graphToChartLoc (side : BZeroIncidenceSide) : GraphAmbient side →+* ChartLoc side :=
  IsLocalization.Away.lift (sourceDenominator side) (chartToLoc_denominator_isUnit side)

theorem graphToChartLoc_algebraMap (side : BZeroIncidenceSide) (x : Source) :
    graphToChartLoc side (algebraMap Source (GraphAmbient side) x) =
      algebraMap (BZeroIncidenceChartRing side) (ChartLoc side)
        (bZeroIncidenceChartPencilHom side x) :=
  IsLocalization.Away.lift_eq _ _ x

theorem ringHom_mul_eq_one {L M : Type*} [CommRing L] [CommRing M] (ψ : L →+* M) (a b : L)
    (h : a * b = 1) : ψ a * ψ b = 1 := by
  rw [← map_mul, h, map_one]

theorem graphToChartLoc_inv (side : BZeroIncidenceSide) :
    algebraMap (BZeroIncidenceChartRing side) (ChartLoc side) (chartDenominator side) *
      graphToChartLoc side (IsLocalization.Away.invSelf (sourceDenominator side)) = 1 := by
  have := ringHom_mul_eq_one (graphToChartLoc side) _ _
    (IsLocalization.Away.mul_invSelf (S := GraphAmbient side) (sourceDenominator side))
  rw [graphToChartLoc_algebraMap, chartPencilHom_denominator] at this
  exact this

theorem quot_rel_mul {A Q M : Type*} [CommRing A] [CommRing Q] [CommRing M] (q : A →+* Q)
    (j : Q →+* M) (a b c : A) (h : q (a - b * c) = 0) : j (q a) = j (q b) * j (q c) := by
  rw [map_sub, map_mul, sub_eq_zero] at h
  rw [h, map_mul]

theorem slope_lemma {L M : Type*} [CommRing L] [CommRing M] (ψ : L →+* M) (a v : L)
    (D x : M) (hA : ψ a = D * x) (hu : D * ψ v = 1) : ψ (a * v) = x := by
  rw [map_mul, hA]
  linear_combination x * hu

theorem graphToChartLoc_slope (side : BZeroIncidenceSide) :
    graphToChartLoc side (graphSlope side) =
      algebraMap (BZeroIncidenceChartRing side) (ChartLoc side) (Ideal.Quotient.mk _ (X 5)) := by
  refine slope_lemma (graphToChartLoc side) _ _ _ _ ?_ (graphToChartLoc_inv side)
  rw [graphToChartLoc_algebraMap]
  cases side
  · rw [show sourceNumerator .x0 = sourceSparse from rfl, chartPencilHom_sparse]
    have hv : Ideal.Quotient.mk (bZeroIncidenceIdeal .x0)
        (bZeroIncidenceAmbientSparse - X 0 * X 5) = 0 := bZeroIncidenceRelation_vanish .x0 0
    exact quot_rel_mul (Ideal.Quotient.mk (bZeroIncidenceIdeal .x0))
      (algebraMap (BZeroIncidenceChartRing .x0) (ChartLoc .x0)) _ _ _ hv
  · rw [show sourceNumerator .sparse = sourceCoordinate 0 from rfl,
      chartPencilHom_coordinate]
    have hv : Ideal.Quotient.mk (bZeroIncidenceIdeal .sparse)
        (X 0 - bZeroIncidenceAmbientSparse * X 5) = 0 := bZeroIncidenceRelation_vanish .sparse 0
    exact quot_rel_mul (Ideal.Quotient.mk (bZeroIncidenceIdeal .sparse))
      (algebraMap (BZeroIncidenceChartRing .sparse) (ChartLoc .sparse)) _ _ _ hv

theorem graphToChartLoc_comp (side : BZeroIncidenceSide) (f : BZeroIncidenceAmbient) :
    graphToChartLoc side (graphRingHom side f) =
      algebraMap (BZeroIncidenceChartRing side) (ChartLoc side) (Ideal.Quotient.mk _ f) := by
  have : (graphToChartLoc side).comp (graphRingHom side) =
      (algebraMap (BZeroIncidenceChartRing side) (ChartLoc side)).comp (Ideal.Quotient.mk _) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply]
      have h1 : graphRingHom side (C c) =
          algebraMap Source (GraphAmbient side) (algebraMap ℂ Source c) := by
        rw [← IsScalarTower.algebraMap_apply]
        exact aeval_C _ _
      rw [h1, graphToChartLoc_algebraMap]
      congr 1
      have := bZeroIncidenceChartPencilHom_coefficient side (MvPolynomial.C c)
      rw [eval₂_C] at this
      exact this
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, graphRingHom_X]
      fin_cases i
      · exact (graphToChartLoc_algebraMap side _).trans
          (congrArg _ (chartPencilHom_coordinate side 0))
      · exact (graphToChartLoc_algebraMap side _).trans
          (congrArg _ (chartPencilHom_coordinate side 1))
      · exact (graphToChartLoc_algebraMap side _).trans
          (congrArg _ (chartPencilHom_coordinate side 2))
      · exact (graphToChartLoc_algebraMap side _).trans
          (congrArg _ (chartPencilHom_coordinate side 3))
      · exact (graphToChartLoc_algebraMap side _).trans
          (congrArg _ (bZeroIncidenceChartPencilHom_parameter side))
      · exact graphToChartLoc_slope side
  exact RingHom.congr_fun this f

theorem ker_le_ideal (side : BZeroIncidenceSide) :
    RingHom.ker (graphRingHom side) ≤ bZeroIncidenceIdeal side := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  have h0 : algebraMap (BZeroIncidenceChartRing side) (ChartLoc side)
      (Ideal.Quotient.mk _ f) = 0 := by
    rw [← graphToChartLoc_comp, hf, map_zero]
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (chartDenominator side)) (ChartLoc side) _).mp h0
  apply saturationGoal side n
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
  exact hm

/-- EXACT kernel of the actual ambient map. -/
theorem graphRingHom_ker (side : BZeroIncidenceSide) :
    RingHom.ker (graphRingHom side) = bZeroIncidenceIdeal side :=
  le_antisymm (ker_le_ideal side) (ideal_le_ker side)

/-! ## The image is the FIXED ratio subalgebra, and the presentation -/

theorem range_graphGenerators (side : BZeroIncidenceSide) :
    Set.range (graphGenerators side) =
      Set.range (graphCoordinate side) ∪ {graphParameter side, graphSlope side} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨k, rfl⟩ | rfl | rfl)
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

/-- The FIXED ratio subalgebra is exactly the image of the actual ambient map. -/
theorem graphRing_eq_range (side : BZeroIncidenceSide) :
    GraphRing side = (graphAlgHom side).range := by
  rw [GraphRing, ← range_graphGenerators, Algebra.adjoin_range_eq_range_aeval]
  rfl

theorem mem_graphRing_iff (side : BZeroIncidenceSide) (y : GraphAmbient side) :
    y ∈ GraphRing side ↔ ∃ f, graphRingHom side f = y := by
  rw [graphRing_eq_range, AlgHom.mem_range]
  rfl

/-- The ambient map with codomain restricted to the fixed ratio subalgebra. -/
def graphToRing (side : BZeroIncidenceSide) : BZeroIncidenceAmbient →+* GraphRing side :=
  (graphRingHom side).codRestrict (GraphRing side)
    (fun f => (mem_graphRing_iff side _).2 ⟨f, rfl⟩)

/-- The induced map from the UNLOCALIZED incidence quotient to the ratio subalgebra. -/
def chartToGraphRing (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing side →+* GraphRing side :=
  Ideal.Quotient.lift _ (graphToRing side) (fun _ hf =>
    Subtype.ext (RingHom.mem_ker.mp (ideal_le_ker side hf)))

theorem chartToGraphRing_mk (side : BZeroIncidenceSide) (f : BZeroIncidenceAmbient) :
    (chartToGraphRing side (Ideal.Quotient.mk _ f) : GraphAmbient side) =
      graphRingHom side f := rfl

theorem chartToGraphRing_injective (side : BZeroIncidenceSide) :
    Function.Injective (chartToGraphRing side) := by
  intro y z hyz
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h : graphRingHom side f = graphRingHom side g := by
    rw [← chartToGraphRing_mk, ← chartToGraphRing_mk, hyz]
  rw [Ideal.Quotient.eq]
  apply ker_le_ideal side
  rw [RingHom.mem_ker, map_sub, h, sub_self]

theorem chartToGraphRing_surjective (side : BZeroIncidenceSide) :
    Function.Surjective (chartToGraphRing side) := by
  rintro ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := (mem_graphRing_iff side y).1 hy
  exact ⟨Ideal.Quotient.mk _ f, rfl⟩

/-- The actual ring equivalence of the unlocalized incidence quotient with the fixed
ratio subalgebra of the localized ORIGINAL source. -/
def chartGraphEquiv (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing side ≃+* GraphRing side :=
  RingEquiv.ofBijective (chartToGraphRing side)
    ⟨chartToGraphRing_injective side, chartToGraphRing_surjective side⟩

/-- The explicit `ChartGraphPresentation` witness, for either side. -/
def chartGraphPresentation (side : BZeroIncidenceSide) : ChartGraphPresentation side where
  ambientMap := graphRingHom side
  on_scalars c := aeval_C _ c
  on_coordinates := graphRingHom_coordinates side
  on_parameter := graphRingHom_X side 4
  on_slope := graphRingHom_X side 5
  kernel_eq := graphRingHom_ker side
  equiv := chartGraphEquiv side
  equiv_mk _ := rfl

/-! ## The six targets, the gate, and the two-chart consumer -/

/-- **GraphGoal** for both sides. -/
theorem graphGoal (side : BZeroIncidenceSide) : GraphGoal side := ⟨chartGraphPresentation side⟩

theorem graphGoal_x0 : GraphGoal .x0 := graphGoal .x0
theorem graphGoal_sparse : GraphGoal .sparse := graphGoal .sparse

/-- **CompleteGate**. -/
theorem completeGate : CompleteGate := ⟨regularGoal, saturationGoal, graphGoal⟩

/-- Any `ChartGraphPresentation` has the actual ambient map (it is pinned down by its
scalar, coordinate, parameter and slope fields). -/
theorem ChartGraphPresentation.ambientMap_eq {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) : P.ambientMap = graphRingHom side := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (P.on_scalars c).trans (aeval_C _ c).symm
  · intro i
    fin_cases i
    · exact (P.on_coordinates 0).trans (graphRingHom_X side 0).symm
    · exact (P.on_coordinates 1).trans (graphRingHom_X side 1).symm
    · exact (P.on_coordinates 2).trans (graphRingHom_X side 2).symm
    · exact (P.on_coordinates 3).trans (graphRingHom_X side 3).symm
    · exact P.on_parameter.trans (graphRingHom_X side 4).symm
    · exact P.on_slope.trans (graphRingHom_X side 5).symm

theorem ChartGraphPresentation.denominator_isUnit {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) :
    IsUnit (P.equiv (chartDenominator side) : GraphAmbient side) := by
  have h : graphRingHom side (ambientDenominator side) =
      algebraMap Source (GraphAmbient side) (sourceDenominator side) := by
    cases side
    · exact graphRingHom_X _ 0
    · exact graphRingHom_sparse _
  rw [chartDenominator, P.equiv_mk, P.ambientMap_eq, h]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem ChartGraphPresentation.slope_eq {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) :
    (P.equiv (bZeroIncidenceChartSlope side) : GraphAmbient side) = graphSlope side := by
  rw [bZeroIncidenceChartSlope, P.equiv_mk, P.on_slope]

theorem ChartGraphPresentation.embedding_injective {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) :
    Function.Injective (fun y => (P.equiv y : GraphAmbient side)) :=
  Subtype.val_injective.comp P.equiv.injective

theorem ChartGraphPresentation.embedding_range {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) :
    Set.range (fun y => (P.equiv y : GraphAmbient side)) = (GraphRing side : Set _) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact (P.equiv z).2
  · intro hy
    exact ⟨P.equiv.symm ⟨y, hy⟩, by simp⟩

theorem ChartGraphPresentation.mem_ideal_iff {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) (f : BZeroIncidenceAmbient) :
    f ∈ bZeroIncidenceIdeal side ↔ P.ambientMap f = 0 := by
  rw [← P.kernel_eq, RingHom.mem_ker]

theorem chartCoefficient_eq_mk (side : BZeroIncidenceSide) (a : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.eval₂ (algebraMap ℂ (BZeroIncidenceChartRing side))
        (bZeroIncidenceChartCoordinates side) a =
      Ideal.Quotient.mk _ (aeval bZeroIncidenceAmbientCoordinates a) :=
  (MvPolynomial.comp_aeval_apply bZeroIncidenceAmbientCoordinates
    (Ideal.Quotient.mkₐ ℂ (bZeroIncidenceIdeal side)) a).symm

/-- Compatibility with the ORIGINAL pencil: under any presentation, the concrete map from the
original pencil to the incidence chart becomes the localization map of the original source. -/
theorem ChartGraphPresentation.pencil_compat {side : BZeroIncidenceSide}
    (P : ChartGraphPresentation side) (s : Source) :
    (P.equiv (bZeroIncidenceChartPencilHom side s) : GraphAmbient side) =
      algebraMap Source (GraphAmbient side) s := by
  have key : ((GraphRing side).val.toRingHom.comp
      ((P.equiv : BZeroIncidenceChartRing side →+* GraphRing side).comp
        ((bZeroIncidenceChartPencilHom side).comp (Ideal.Quotient.mk _)))) =
      (algebraMap Source (GraphAmbient side)).comp (Ideal.Quotient.mk _) := by
    apply Polynomial.ringHom_ext
    · intro a
      change (P.equiv (bZeroIncidenceChartPencilHom side
          (Ideal.Quotient.mk _ (Polynomial.C a))) : GraphAmbient side) =
        algebraMap Source (GraphAmbient side) (Ideal.Quotient.mk _ (Polynomial.C a))
      rw [bZeroIncidenceChartPencilHom_coefficient, chartCoefficient_eq_mk, P.equiv_mk,
        P.ambientMap_eq, graphRingHom_aeval, source_mk_C]
    · change (P.equiv (bZeroIncidenceChartPencilHom side
          (Ideal.Quotient.mk _ Polynomial.X)) : GraphAmbient side) =
        algebraMap Source (GraphAmbient side) (Ideal.Quotient.mk _ Polynomial.X)
      rw [bZeroIncidenceChartPencilHom_parameter, bZeroIncidenceChartParameter, P.equiv_mk,
        P.on_parameter]
      rfl
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact RingHom.congr_fun key g

/-- Combined consumer: CHOOSES the two actual `ChartGraphPresentation` witnesses (from
`graphGoal`) and derives, from their fields alone, that both unlocalized incidence charts
embed into the localized ORIGINAL source with image the fixed ratio subalgebra, with exact
kernels, the actual ambient map, invertible denominator, the actual slope, and compatibility
with the concrete maps from the original pencil. -/
theorem bZeroSaturation_twoChart_consumer :
    CompleteGate ∧
      ∃ (Px : ChartGraphPresentation .x0) (Pb : ChartGraphPresentation .sparse),
        Px.ambientMap = graphRingHom .x0 ∧ Pb.ambientMap = graphRingHom .sparse ∧
        (∀ f, f ∈ bZeroIncidenceIdeal .x0 ↔ Px.ambientMap f = 0) ∧
        (∀ f, f ∈ bZeroIncidenceIdeal .sparse ↔ Pb.ambientMap f = 0) ∧
        Function.Injective (fun y => (Px.equiv y : GraphAmbient .x0)) ∧
        Function.Injective (fun y => (Pb.equiv y : GraphAmbient .sparse)) ∧
        Set.range (fun y => (Px.equiv y : GraphAmbient .x0)) = (GraphRing .x0 : Set _) ∧
        Set.range (fun y => (Pb.equiv y : GraphAmbient .sparse)) =
          (GraphRing .sparse : Set _) ∧
        IsUnit (Px.equiv (chartDenominator .x0) : GraphAmbient .x0) ∧
        IsUnit (Pb.equiv (chartDenominator .sparse) : GraphAmbient .sparse) ∧
        (Px.equiv (bZeroIncidenceChartSlope .x0) : GraphAmbient .x0) = graphSlope .x0 ∧
        (Pb.equiv (bZeroIncidenceChartSlope .sparse) : GraphAmbient .sparse) =
          graphSlope .sparse ∧
        (∀ s : Source, (Px.equiv (bZeroIncidenceChartPencilHom .x0 s) : GraphAmbient .x0) =
          algebraMap Source (GraphAmbient .x0) s) ∧
        (∀ s : Source,
          (Pb.equiv (bZeroIncidenceChartPencilHom .sparse s) : GraphAmbient .sparse) =
            algebraMap Source (GraphAmbient .sparse) s) := by
  obtain ⟨Px⟩ := graphGoal_x0
  obtain ⟨Pb⟩ := graphGoal_sparse
  exact ⟨completeGate, Px, Pb, Px.ambientMap_eq, Pb.ambientMap_eq, Px.mem_ideal_iff,
    Pb.mem_ideal_iff, Px.embedding_injective, Pb.embedding_injective, Px.embedding_range,
    Pb.embedding_range, Px.denominator_isUnit, Pb.denominator_isUnit, Px.slope_eq,
    Pb.slope_eq, Px.pencil_compat, Pb.pencil_compat⟩

end
end E11Paper1.Chart4.BZeroSaturationTask
