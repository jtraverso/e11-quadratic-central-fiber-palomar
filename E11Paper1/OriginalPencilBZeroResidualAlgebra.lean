module

public import E11Paper1.BZeroSaturationProof
public import E11Paper1.OriginalPencilBZeroQuadraticGluing
public import E11Paper1.SingularRegularPairPoint

@[expose] public section

/-!
# Residual singularity of the R54 B-zero incidence charts: ring level

The x0-side incidence chart is `C[x0,x1,x2,x3,t,h] ⧸ (B - x0*h, x1*x2*x3 + t*h)`.
At its slope-zero lift `x0 = x1 = x3 = t = h = 0`, `x2 = ζ` (`ζ⁴ = -1`) of the original
B-zero point, the second relation has vanishing differential, while the first relation
`B - x0*h` is PRIME in the polynomial ring.  Hence no basic open neighbourhood of this
point in the actual chart is formally smooth over `ℂ`.  The same holds on the actual
literal quadratic chart `AdjoinRoot (s² - t)` of the same incidence chart, which we
identify with `C[x0,x1,x2,x3,s,h] ⧸ (B - x0*h, x1*x2*x3 + s²*h)` by an explicit
`ℂ`-algebra isomorphism.

Nothing is localized at `x0` or `B`: the localizations below are at arbitrary elements
not vanishing at the point.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- First x0-side incidence relation `B - x0*h`. -/
abbrev bZeroX0FirstRelation : BZeroIncidenceAmbient :=
  bZeroIncidenceAmbientSparse - X 0 * X 5

/-- Second x0-side incidence relation `x1*x2*x3 + t*h`. -/
abbrev bZeroX0SecondRelation : BZeroIncidenceAmbient :=
  X 1 * X 2 * X 3 + X 4 * X 5

/-- Second relation after the literal substitution `t = s²` (coordinate 4 is now `s`). -/
abbrev bZeroX0QuadraticSecondRelation : BZeroIncidenceAmbient :=
  X 1 * X 2 * X 3 + X 4 ^ 2 * X 5

/-- The slope-zero lift of the original B-zero point, `(x0,x1,x2,x3,t,h) = (0,0,ζ,0,0,0)`. -/
abbrev bZeroSlopeZeroLift : Fin 6 → ℂ := bZeroIncidenceLiftCoordinates 0

theorem bZeroIncidenceIdeal_x0_eq_sup :
    bZeroIncidenceIdeal .x0 =
      Ideal.span {bZeroX0FirstRelation} ⊔ Ideal.span {bZeroX0SecondRelation} := by
  rw [BZeroSaturationTask.bZeroIncidenceIdeal_eq_pair, Ideal.span_insert]
  rfl

theorem degreeOf_five_ambientSparse :
    degreeOf 5 bZeroIncidenceAmbientSparse = 0 := by
  have h1 : ∀ j : Fin 6, j ≠ 5 → degreeOf 5 (X j : BZeroIncidenceAmbient) = 0 := by
    intro j hj; classical rw [degreeOf_X]; simp [Ne.symm hj]
  rw [BZeroSaturationTask.ambientSparse_explicit]
  have := degreeOf_add_le 5 (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 :
    BZeroIncidenceAmbient) (X 0 ^ 4 * X 3 ^ 4)
  have := degreeOf_add_le 5 (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 + X 1 ^ 4 + 1 :
    BZeroIncidenceAmbient) (X 2 ^ 4)
  have := degreeOf_add_le 5 (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 + X 1 ^ 4 :
    BZeroIncidenceAmbient) 1
  have := degreeOf_add_le 5 (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4 : BZeroIncidenceAmbient)
    (X 1 ^ 4)
  have := degreeOf_add_le 5 (X 3 ^ 2 : BZeroIncidenceAmbient) (X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 4)
  have := degreeOf_mul_le 5 (X 0 ^ 4 * X 1 ^ 4 : BZeroIncidenceAmbient) (X 2 ^ 4)
  have := degreeOf_mul_le 5 (X 0 ^ 4 : BZeroIncidenceAmbient) (X 1 ^ 4)
  have := degreeOf_mul_le 5 (X 0 ^ 4 : BZeroIncidenceAmbient) (X 3 ^ 4)
  have := degreeOf_pow_le 5 (X 0 : BZeroIncidenceAmbient) 4
  have := degreeOf_pow_le 5 (X 1 : BZeroIncidenceAmbient) 4
  have := degreeOf_pow_le 5 (X 2 : BZeroIncidenceAmbient) 4
  have := degreeOf_pow_le 5 (X 3 : BZeroIncidenceAmbient) 4
  have := degreeOf_pow_le 5 (X 3 : BZeroIncidenceAmbient) 2
  have := degreeOf_one (R := ℂ) (σ := Fin 6) 5
  have := h1 0 (by decide)
  have := h1 1 (by decide)
  have := h1 2 (by decide)
  have := h1 3 (by decide)
  omega

theorem degreeOf_five_firstRelation_le : degreeOf 5 bZeroX0FirstRelation ≤ 1 := by
  show degreeOf 5 (bZeroIncidenceAmbientSparse - X 0 * X 5) ≤ 1
  have h1 : ∀ j : Fin 6, j ≠ 5 → degreeOf 5 (X j : BZeroIncidenceAmbient) = 0 := by
    intro j hj; classical rw [degreeOf_X]; simp [Ne.symm hj]
  have h5 : degreeOf 5 (X 5 : BZeroIncidenceAmbient) = 1 := by
    classical rw [degreeOf_X]; simp
  have := degreeOf_sub_le 5 bZeroIncidenceAmbientSparse (X 0 * X 5)
  have := degreeOf_mul_le 5 (X 0 : BZeroIncidenceAmbient) (X 5)
  have := degreeOf_five_ambientSparse
  have := h1 0 (by decide)
  omega

theorem pderiv_five_ambientSparse : pderiv 5 bZeroIncidenceAmbientSparse = 0 :=
  pderiv_eq_zero_of_notMem_vars
    (BZeroSaturationTask.notMem_vars_of_degreeOf_eq_zero 5 _ degreeOf_five_ambientSparse)

theorem pderiv_five_firstRelation : pderiv 5 bZeroX0FirstRelation = -X 0 := by
  simp [bZeroX0FirstRelation, pderiv_five_ambientSparse, pderiv_X]

theorem eval_slopeZero_firstRelation :
    MvPolynomial.eval bZeroSlopeZeroLift bZeroX0FirstRelation = 0 := by
  show MvPolynomial.eval (bZeroIncidenceLiftCoordinates 0)
    (bZeroIncidenceAmbientSparse - X 0 * X 5) = 0
  rw [map_sub, bZeroIncidenceLift_sparse]
  simp [bZeroIncidenceLiftCoordinates]

theorem firstRelation_ne_zero : bZeroX0FirstRelation ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (0 : Fin 6 → ℂ)) h
  simp [bZeroX0FirstRelation, BZeroSaturationTask.ambientSparse_explicit] at this

/-- A factor of `B - x0*h` not involving `h` is a unit. -/
theorem isUnit_of_firstRelation_factor (u v : BZeroIncidenceAmbient)
    (huv : bZeroX0FirstRelation = u * v) (hu : degreeOf 5 u = 0) : IsUnit u := by
  have hpu : pderiv 5 u = 0 :=
    pderiv_eq_zero_of_notMem_vars (BZeroSaturationTask.notMem_vars_of_degreeOf_eq_zero 5 u hu)
  have hd := congrArg (pderiv 5) huv
  rw [pderiv_five_firstRelation, Derivation.leibniz, hpu, smul_zero, add_zero,
    smul_eq_mul] at hd
  -- `x0 = u * (-(∂v/∂h))`
  have hX : (X 0 : BZeroIncidenceAmbient) = u * (-(pderiv 5 v)) := by
    linear_combination -hd
  rcases (X_prime (R := ℂ) (σ := Fin 6) (i := 0)).irreducible.isUnit_or_isUnit hX with h | h
  · exact h
  · exfalso
    obtain ⟨w, hw⟩ := h.exists_right_inv
    have hdvd : (X 0 : BZeroIncidenceAmbient) ∣ u := ⟨w, by rw [hX, mul_assoc, hw, mul_one]⟩
    apply BZeroSaturationTask.not_X0_dvd_ambientSparse
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c * v + X 5, by linear_combination huv + v * hc⟩

/-- **`B - x0*h` is irreducible** in `C[x0,x1,x2,x3,t,h]`. -/
theorem firstRelation_irreducible : Irreducible bZeroX0FirstRelation := by
  refine ⟨fun hunit => ?_, fun u v huv => ?_⟩
  · have := (hunit.map (MvPolynomial.eval bZeroSlopeZeroLift)).ne_zero
    exact this eval_slopeZero_firstRelation
  · have hu0 : u ≠ 0 := by rintro rfl; exact firstRelation_ne_zero (by simpa using huv)
    have hv0 : v ≠ 0 := by rintro rfl; exact firstRelation_ne_zero (by simpa using huv)
    have hdeg := degreeOf_mul_eq (n := 5) hu0 hv0
    rw [← huv] at hdeg
    have hle := degreeOf_five_firstRelation_le
    by_cases hu : degreeOf 5 u = 0
    · exact Or.inl (isUnit_of_firstRelation_factor u v huv hu)
    · exact Or.inr (isUnit_of_firstRelation_factor v u (by rw [huv, mul_comm])
        (by omega))

theorem firstRelation_prime : Prime bZeroX0FirstRelation :=
  firstRelation_irreducible.prime

theorem span_firstRelation_isPrime : (Ideal.span {bZeroX0FirstRelation}).IsPrime :=
  (Ideal.span_singleton_prime firstRelation_ne_zero).mpr firstRelation_prime

/-- The test point `(1,1,1,1,1,6)` lies on `B = x0*h` but not on the second relation. -/
theorem secondRelation_not_mem_span_first (F : BZeroIncidenceAmbient)
    (hF : MvPolynomial.eval ![1, 1, 1, 1, 1, 6] F ≠ 0) :
    F ∉ Ideal.span {bZeroX0FirstRelation} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hF
  rw [← hc, map_mul]
  have : MvPolynomial.eval ![1, 1, 1, 1, 1, 6] bZeroX0FirstRelation = 0 := by
    simp [bZeroX0FirstRelation, BZeroSaturationTask.ambientSparse_explicit]
    norm_num
  rw [this, mul_zero]

theorem secondRelation_not_mem : bZeroX0SecondRelation ∉ Ideal.span {bZeroX0FirstRelation} :=
  secondRelation_not_mem_span_first _ (by simp; norm_num)

theorem quadraticSecondRelation_not_mem :
    bZeroX0QuadraticSecondRelation ∉ Ideal.span {bZeroX0FirstRelation} :=
  secondRelation_not_mem_span_first _ (by simp; norm_num)

/-! ## Localized criterion at the slope-zero lift -/

instance bZeroIncidenceAmbient_formallySmooth :
    Algebra.FormallySmooth ℂ BZeroIncidenceAmbient := inferInstance

/-- Generic form: `f₁` generates a PRIME ideal of `C[6 variables]` and vanishes at the
point `pt`; `F = y0*y1*y2*y3 + t*b` is not divisible by `f₁` and `y1 = y3 = t = b = 0` at
`pt`.  Then no localization at an element `g` with `g(pt) ≠ 0` of `C[..] ⧸ (f₁, F)` is
formally smooth over `ℂ`. -/
theorem not_formallySmooth_localized_prime_pair
    (f₁ : BZeroIncidenceAmbient) (pt : Fin 6 → ℂ)
    (hprime : (Ideal.span {f₁}).IsPrime) (hf₁ : MvPolynomial.eval pt f₁ = 0)
    (F y0 y1 y2 y3 t b g : BZeroIncidenceAmbient)
    (hFdef : F = y0 * y1 * y2 * y3 + t * b)
    (hFnot : F ∉ Ideal.span {f₁})
    (h1 : MvPolynomial.eval pt y1 = 0)
    (h3 : MvPolynomial.eval pt y3 = 0)
    (ht : MvPolynomial.eval pt t = 0)
    (hb : MvPolynomial.eval pt b = 0)
    (hg : MvPolynomial.eval pt g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away (Ideal.Quotient.mk
      (Ideal.span {f₁} ⊔ Ideal.span {F}) g)) := by
  intro hsmooth
  set e := MvPolynomial.eval pt with he
  set S := Localization.Away g
  haveI : Algebra.FormallySmooth BZeroIncidenceAmbient S :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers g)
  haveI : Algebra.FormallySmooth ℂ S :=
    Algebra.FormallySmooth.comp ℂ BZeroIncidenceAmbient S
  letI : Algebra S ℂ :=
    (IsLocalization.Away.lift g (S := S) (g := e) (isUnit_iff_ne_zero.mpr hg)).toAlgebra
  have hlift : ∀ a : BZeroIncidenceAmbient, algebraMap S ℂ (algebraMap _ S a) = e a :=
    fun a => IsLocalization.Away.lift_eq g (isUnit_iff_ne_zero.mpr hg) a
  set J : Ideal S := (Ideal.span {f₁}).map (algebraMap _ S) with hJdef
  set f : S := algebraMap _ S F
  have hFpt : e F = 0 := by
    rw [hFdef, map_add, map_mul, map_mul, map_mul, map_mul, h1, ht]; simp
  -- the point kills `J`
  have hJ : ∀ j ∈ J, algebraMap S ℂ j = 0 := by
    intro j hj
    have hle : J ≤ RingHom.ker (algebraMap S ℂ) := by
      rw [hJdef, Ideal.map_le_iff_le_comap, Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change algebraMap S ℂ (algebraMap _ S _) = 0
      rw [hlift]
      exact hf₁
    exact hle hj
  have hf : algebraMap S ℂ f = 0 := by rw [hlift]; exact hFpt
  -- `J` is prime and does not contain `f`
  have hdisj : Disjoint (Submonoid.powers g : Set BZeroIncidenceAmbient)
      (Ideal.span {f₁} : Set BZeroIncidenceAmbient) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have := congrArg e hc
    rw [map_mul, hf₁, mul_zero, map_pow] at this
    exact hg (pow_eq_zero_iff'.mp this.symm).1
  have hJprime : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) S _ hprime hdisj
  have hfJ : f ∉ J := by
    intro hfm
    apply hFnot
    have hcomap := IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers g) S
      (I := Ideal.span {f₁}) hprime hdisj
    rw [← hcomap]
    exact hfm
  have hreg : ∀ a : S, a * f ∈ J → a ∈ J := fun a ha =>
    (hJprime.mem_or_mem ha).resolve_right hfJ
  have hdiff : ∀ φ : Ω[S⁄ℂ] →ₗ[S] ℂ, φ (KaehlerDifferential.D ℂ S f) = 0 := by
    intro φ
    have hfdef : f = algebraMap _ S y0 * algebraMap _ S y1 * algebraMap _ S y2 *
        algebraMap _ S y3 + algebraMap _ S t * algebraMap _ S b := by
      simp [f, hFdef]
    rw [hfdef]
    exact differential_vanishes_of_two_coordinates_and_pencil φ _ _ _ _ _ _
      (by rw [hlift, h1]) (by rw [hlift, h3]) (by rw [hlift, ht]) (by rw [hlift, hb])
  have hcrit := not_formallySmooth_quotient_of_singular_regular_pair ℂ (K := ℂ)
    J f hJ hf hreg hdiff
  apply hcrit
  set I := Ideal.span {f₁} ⊔ Ideal.span ({F} : Set BZeroIncidenceAmbient)
  have hideal : I.map (algebraMap BZeroIncidenceAmbient S) = J ⊔ Ideal.span ({f} : Set S) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, hJdef, Ideal.map_span, Set.image_singleton]
  let eqv := localizationQuotientRingEquiv BZeroIncidenceAmbient I g
  let eqv' : QuotientOfLocalizedAmbient BZeroIncidenceAmbient I g ≃+*
      (S ⧸ (J ⊔ Ideal.span ({f} : Set S))) := Ideal.quotEquivOfEq hideal
  let E : LocalizedOriginalQuotient BZeroIncidenceAmbient I g ≃ₐ[ℂ]
      (S ⧸ (J ⊔ Ideal.span ({f} : Set S))) :=
    AlgEquiv.ofRingEquiv (f := eqv.trans eqv') (fun r => by
      have h0 : algebraMap ℂ (LocalizedOriginalQuotient BZeroIncidenceAmbient I g) r =
          algebraMap (BZeroIncidenceAmbient ⧸ I)
            (LocalizedOriginalQuotient BZeroIncidenceAmbient I g)
            (Ideal.Quotient.mk _ (algebraMap ℂ BZeroIncidenceAmbient r)) := rfl
      rw [RingEquiv.trans_apply, h0, localizationQuotientRingEquiv_mk]
      rfl)
  exact Algebra.FormallySmooth.of_equiv E

/-- For any second relation `F = y0*y1*y2*y3 + t*b` (in `C[x0,x1,x2,x3,t,h]`) not divisible
by `B - x0*h` and with `y1 = y3 = t = b = 0` at the slope-zero lift, no localization at an
element `g` not vanishing at the lift of `C[x,t,h] ⧸ (B - x0*h, F)` is formally smooth. -/
theorem not_formallySmooth_localized_firstRelation_pair
    (F y0 y1 y2 y3 t b g : BZeroIncidenceAmbient)
    (hFdef : F = y0 * y1 * y2 * y3 + t * b)
    (hFnot : F ∉ Ideal.span {bZeroX0FirstRelation})
    (h1 : MvPolynomial.eval bZeroSlopeZeroLift y1 = 0)
    (h3 : MvPolynomial.eval bZeroSlopeZeroLift y3 = 0)
    (ht : MvPolynomial.eval bZeroSlopeZeroLift t = 0)
    (hb : MvPolynomial.eval bZeroSlopeZeroLift b = 0)
    (hg : MvPolynomial.eval bZeroSlopeZeroLift g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away (Ideal.Quotient.mk
      (Ideal.span {bZeroX0FirstRelation} ⊔ Ideal.span {F}) g)) :=
  not_formallySmooth_localized_prime_pair bZeroX0FirstRelation bZeroSlopeZeroLift
    span_firstRelation_isPrime eval_slopeZero_firstRelation F y0 y1 y2 y3 t b g
    hFdef hFnot h1 h3 ht hb hg

/-- **The actual x0-side incidence chart is singular at the slope-zero lift.**  For every
`g` not vanishing at the lift, the localization of the literal unlocalized incidence
quotient `C[x,t,h] ⧸ (B - x0*h, x1*x2*x3 + t*h)` at `g` is not formally smooth over `ℂ`. -/
theorem bZeroX0Chart_not_formallySmooth_near_slopeZero (g : BZeroIncidenceAmbient)
    (hg : MvPolynomial.eval bZeroSlopeZeroLift g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away
      (Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) g)) := by
  rw [bZeroIncidenceIdeal_x0_eq_sup]
  exact not_formallySmooth_localized_firstRelation_pair bZeroX0SecondRelation
    1 (X 1) (X 2) (X 3) (X 4) (X 5) g (by ring) secondRelation_not_mem
    (by simp [bZeroIncidenceLiftCoordinates]) (by simp [bZeroIncidenceLiftCoordinates])
    (by simp [bZeroIncidenceLiftCoordinates]) (by simp [bZeroIncidenceLiftCoordinates]) hg

/-- The quadratic model ideal `(B - x0*h, x1*x2*x3 + s²*h)` with `s` as coordinate 4. -/
def bZeroX0QuadraticModelIdeal : Ideal BZeroIncidenceAmbient :=
  Ideal.span {bZeroX0FirstRelation} ⊔ Ideal.span {bZeroX0QuadraticSecondRelation}

theorem bZeroX0QuadraticModel_not_formallySmooth_near_slopeZero (g : BZeroIncidenceAmbient)
    (hg : MvPolynomial.eval bZeroSlopeZeroLift g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away
      (Ideal.Quotient.mk bZeroX0QuadraticModelIdeal g)) :=
  not_formallySmooth_localized_firstRelation_pair bZeroX0QuadraticSecondRelation
    1 (X 1) (X 2) (X 3) (X 4) (X 4 * X 5) g (by ring) quadraticSecondRelation_not_mem
    (by simp [bZeroIncidenceLiftCoordinates]) (by simp [bZeroIncidenceLiftCoordinates])
    (by simp [bZeroIncidenceLiftCoordinates]) (by simp [bZeroIncidenceLiftCoordinates]) hg

/-! ## The actual quadratic chart is the quadratic model -/

/-- Literal substitution `t ↦ s²` (coordinate 4). -/
abbrev bZeroSquareSubst : BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient :=
  BZeroSaturationTask.substVar 4 (X 4 ^ 2)

theorem bZeroSquareSubst_X (i : Fin 6) (hi : i ≠ 4) :
    bZeroSquareSubst (X i) = X i := by
  simp [BZeroSaturationTask.substVar, Function.update, hi]

theorem bZeroSquareSubst_X4 : bZeroSquareSubst (X 4) = X 4 ^ 2 := by
  simp [BZeroSaturationTask.substVar]

theorem bZeroSquareSubst_firstRelation :
    bZeroSquareSubst bZeroX0FirstRelation = bZeroX0FirstRelation := by
  simp [bZeroX0FirstRelation, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update]

theorem bZeroSquareSubst_secondRelation :
    bZeroSquareSubst bZeroX0SecondRelation = bZeroX0QuadraticSecondRelation := by
  simp [bZeroX0SecondRelation, bZeroX0QuadraticSecondRelation,
    BZeroSaturationTask.substVar, Function.update]

abbrev BZeroX0QuadraticModelRing := BZeroIncidenceAmbient ⧸ bZeroX0QuadraticModelIdeal

abbrev BZeroX0QuadRing := BZeroIncidenceQuadraticChartRing .x0

/-- Coordinates of the actual quadratic chart: original coordinates, the root `s`, slope. -/
def bZeroX0QuadCoordinates : Fin 6 → BZeroX0QuadRing := fun i =>
  if i = 4 then AdjoinRoot.root _ else
    AdjoinRoot.of _ (Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) (X i))

def bZeroX0QuadAeval : BZeroIncidenceAmbient →ₐ[ℂ] BZeroX0QuadRing :=
  MvPolynomial.aeval bZeroX0QuadCoordinates

def bZeroX0ChartToQuad : BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroX0QuadRing :=
  IsScalarTower.toAlgHom ℂ (BZeroIncidenceChartRing .x0) BZeroX0QuadRing

theorem bZeroX0QuadAeval_comp_subst :
    bZeroX0QuadAeval.comp bZeroSquareSubst =
      bZeroX0ChartToQuad.comp (Ideal.Quotient.mkₐ ℂ (bZeroIncidenceIdeal .x0)) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 4
  · subst hi
    rw [AlgHom.comp_apply, bZeroSquareSubst_X4, map_pow, bZeroX0QuadAeval,
      MvPolynomial.aeval_X, bZeroX0QuadCoordinates, if_pos rfl, quadraticEquation_root_sq]
    rfl
  · simp only [AlgHom.comp_apply, bZeroSquareSubst_X i hi, bZeroX0QuadAeval,
      MvPolynomial.aeval_X, bZeroX0QuadCoordinates, if_neg hi]
    rfl

theorem bZeroX0QuadAeval_subst (p : BZeroIncidenceAmbient) :
    bZeroX0QuadAeval (bZeroSquareSubst p) =
      AdjoinRoot.of _ (Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) p) :=
  congrArg (fun F => F p) bZeroX0QuadAeval_comp_subst

theorem mk_firstRelation_eq_zero :
    Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) bZeroX0FirstRelation = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, bZeroIncidenceIdeal_x0_eq_sup]
  exact Ideal.mem_sup_left (Ideal.subset_span rfl)

theorem mk_secondRelation_eq_zero :
    Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) bZeroX0SecondRelation = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, bZeroIncidenceIdeal_x0_eq_sup]
  exact Ideal.mem_sup_right (Ideal.subset_span rfl)

def bZeroX0ModelToQuad : BZeroX0QuadraticModelRing →ₐ[ℂ] BZeroX0QuadRing :=
  Ideal.Quotient.liftₐ _ bZeroX0QuadAeval (by
    intro a ha
    have hle : bZeroX0QuadraticModelIdeal ≤ RingHom.ker bZeroX0QuadAeval := by
      apply sup_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change bZeroX0QuadAeval bZeroX0FirstRelation = 0
        rw [← bZeroSquareSubst_firstRelation, bZeroX0QuadAeval_subst,
          mk_firstRelation_eq_zero, map_zero]
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change bZeroX0QuadAeval bZeroX0QuadraticSecondRelation = 0
        rw [← bZeroSquareSubst_secondRelation, bZeroX0QuadAeval_subst,
          mk_secondRelation_eq_zero, map_zero]
    exact hle ha)

def bZeroX0ChartToModel : BZeroIncidenceChartRing .x0 →+* BZeroX0QuadraticModelRing :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk bZeroX0QuadraticModelIdeal).comp
    bZeroSquareSubst.toRingHom) (by
    intro a ha
    have hle : bZeroIncidenceIdeal .x0 ≤ RingHom.ker ((Ideal.Quotient.mk
        bZeroX0QuadraticModelIdeal).comp bZeroSquareSubst.toRingHom) := by
      rw [bZeroIncidenceIdeal_x0_eq_sup]
      apply sup_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Ideal.Quotient.mk _ (bZeroSquareSubst bZeroX0FirstRelation) = 0
        rw [bZeroSquareSubst_firstRelation, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Ideal.Quotient.mk _ (bZeroSquareSubst bZeroX0SecondRelation) = 0
        rw [bZeroSquareSubst_secondRelation, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    exact hle ha)

theorem bZeroX0ChartToModel_mk (p : BZeroIncidenceAmbient) :
    bZeroX0ChartToModel (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (bZeroSquareSubst p) := rfl

def bZeroX0QuadToModel : BZeroX0QuadRing →+* BZeroX0QuadraticModelRing :=
  AdjoinRoot.lift bZeroX0ChartToModel (Ideal.Quotient.mk _ (X 4)) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change Ideal.Quotient.mk _ (X 4) ^ 2 -
      bZeroX0ChartToModel (Ideal.Quotient.mk _ (X 4)) = 0
    rw [bZeroX0ChartToModel_mk, bZeroSquareSubst_X4, map_pow, sub_self])

theorem bZeroX0QuadToModel_comp_modelToQuad :
    bZeroX0QuadToModel.comp bZeroX0ModelToQuad.toRingHom = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change bZeroX0QuadToModel (bZeroX0QuadAeval (C c)) = Ideal.Quotient.mk _ (C c)
    rw [bZeroX0QuadAeval, MvPolynomial.aeval_C]
    change bZeroX0QuadToModel (AdjoinRoot.of _ (algebraMap ℂ _ c)) = _
    rw [bZeroX0QuadToModel, AdjoinRoot.lift_of]
    change bZeroX0ChartToModel (Ideal.Quotient.mk _ (C c)) = _
    rw [bZeroX0ChartToModel_mk, MvPolynomial.algHom_C]
    rfl
  · intro i
    change bZeroX0QuadToModel (bZeroX0QuadAeval (X i)) = Ideal.Quotient.mk _ (X i)
    rw [bZeroX0QuadAeval, MvPolynomial.aeval_X, bZeroX0QuadCoordinates]
    by_cases hi : i = 4
    · subst hi
      rw [if_pos rfl, bZeroX0QuadToModel, AdjoinRoot.lift_root]
    · rw [if_neg hi, bZeroX0QuadToModel, AdjoinRoot.lift_of, bZeroX0ChartToModel_mk,
        bZeroSquareSubst_X i hi]

theorem bZeroX0ModelToQuad_comp_quadToModel :
    bZeroX0ModelToQuad.toRingHom.comp bZeroX0QuadToModel = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    change bZeroX0ModelToQuad (bZeroX0QuadToModel (AdjoinRoot.of _ (Ideal.Quotient.mk _ p))) =
      AdjoinRoot.of _ (Ideal.Quotient.mk _ p)
    rw [bZeroX0QuadToModel, AdjoinRoot.lift_of, bZeroX0ChartToModel_mk]
    exact bZeroX0QuadAeval_subst p
  · change bZeroX0ModelToQuad (bZeroX0QuadToModel (AdjoinRoot.root _)) = AdjoinRoot.root _
    rw [bZeroX0QuadToModel, AdjoinRoot.lift_root]
    change bZeroX0QuadAeval (X 4) = _
    rw [bZeroX0QuadAeval, MvPolynomial.aeval_X, bZeroX0QuadCoordinates, if_pos rfl]

/-- **Explicit `ℂ`-algebra isomorphism** between the quadratic model
`C[x0,x1,x2,x3,s,h] ⧸ (B - x0*h, x1*x2*x3 + s²*h)` and the ACTUAL quadratic chart
`AdjoinRoot (s² - t)` of the x0-side incidence chart. -/
def bZeroX0QuadraticModelEquiv : BZeroX0QuadraticModelRing ≃ₐ[ℂ] BZeroX0QuadRing :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom bZeroX0ModelToQuad.toRingHom
    bZeroX0QuadToModel bZeroX0ModelToQuad_comp_quadToModel
    bZeroX0QuadToModel_comp_modelToQuad) (fun c => bZeroX0ModelToQuad.commutes c)

theorem bZeroX0QuadraticModelEquiv_mk (p : BZeroIncidenceAmbient) :
    bZeroX0QuadraticModelEquiv (Ideal.Quotient.mk _ p) = bZeroX0QuadAeval p := rfl

/-- Evaluation of the actual quadratic chart at the slope-zero lift (`s = 0`). -/
theorem bZeroX0QuadPoint_aeval (p : BZeroIncidenceAmbient) :
    bZeroIncidenceQuadraticChartPointHom .x0 0 (bZeroX0QuadAeval p) =
      MvPolynomial.eval bZeroSlopeZeroLift p := by
  have : (bZeroIncidenceQuadraticChartPointHom .x0 0).comp bZeroX0QuadAeval.toRingHom =
      MvPolynomial.eval bZeroSlopeZeroLift := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroX0QuadAeval,
        MvPolynomial.aeval_C, MvPolynomial.eval_C,
        IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceChartRing .x0) BZeroX0QuadRing,
        bZeroIncidenceQuadraticChartPointHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact RingHom.congr_fun (bZeroIncidenceChartPointHom_complex .x0 0) c
    · intro i
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroX0QuadAeval,
        MvPolynomial.aeval_X, bZeroX0QuadCoordinates]
      by_cases hi : i = 4
      · subst hi
        rw [if_pos rfl, bZeroIncidenceQuadraticChartPointHom, AdjoinRoot.lift_root]
        simp [bZeroIncidenceLiftCoordinates]
      · rw [if_neg hi, bZeroIncidenceQuadraticChartPointHom, AdjoinRoot.lift_of]
        simp [bZeroIncidenceChartPointHom]
  exact congrArg (fun F => F p) this

/-- **The ACTUAL literal quadratic chart of the x0-side incidence chart is singular at the
slope-zero lift.**  Every localization at an element not vanishing at that point fails to be
formally smooth over `ℂ`. -/
theorem bZeroX0QuadChart_not_formallySmooth_near_slopeZero (a : BZeroX0QuadRing)
    (ha : bZeroIncidenceQuadraticChartPointHom .x0 0 a ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away a) := by
  intro hsm
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (bZeroX0QuadraticModelEquiv.symm a)
  have hga : bZeroX0QuadraticModelEquiv (Ideal.Quotient.mk _ g) = a := by
    rw [hg, AlgEquiv.apply_symm_apply]
  have hgpt : MvPolynomial.eval bZeroSlopeZeroLift g ≠ 0 := by
    rw [← bZeroX0QuadPoint_aeval, ← bZeroX0QuadraticModelEquiv_mk, hga]
    exact ha
  apply bZeroX0QuadraticModel_not_formallySmooth_near_slopeZero g hgpt
  let h := bZeroX0QuadraticModelEquiv.toRingEquiv
  have hM : (Submonoid.powers (Ideal.Quotient.mk bZeroX0QuadraticModelIdeal g)).map
      h.toMonoidHom = Submonoid.powers a := by
    rw [Submonoid.map_powers]
    congr 1
  let E0 : Localization.Away (Ideal.Quotient.mk bZeroX0QuadraticModelIdeal g) ≃+*
      Localization.Away a :=
    IsLocalization.ringEquivOfRingEquiv _ _ h hM
  let E : Localization.Away (Ideal.Quotient.mk bZeroX0QuadraticModelIdeal g) ≃ₐ[ℂ]
      Localization.Away a :=
    AlgEquiv.ofRingEquiv (f := E0) (fun c => by
      have h0 : algebraMap ℂ (Localization.Away
          (Ideal.Quotient.mk bZeroX0QuadraticModelIdeal g)) c =
        algebraMap BZeroX0QuadraticModelRing _ (algebraMap ℂ _ c) := rfl
      rw [h0]
      change E0 _ = _
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      change algebraMap BZeroX0QuadRing _ (bZeroX0QuadraticModelEquiv (algebraMap ℂ _ c)) = _
      rw [AlgEquiv.commutes]
      rfl)
  exact Algebra.FormallySmooth.of_equiv E.symm

end
end E11Paper1
