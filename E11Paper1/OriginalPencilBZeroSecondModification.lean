module

public import E11Paper1.OriginalPencilBZeroResidualSingularity
public import E11Paper1.JacobianLocalizedSmooth

@[expose] public section

/-!
# The next ordered B-zero modification over the x0-side incidence chart

The residual singular point of the R54 patch (module `OriginalPencilBZeroResidualSingularity`)
lies on `x1 = h = 0` of the x0-side chart `C[x0,x1,x2,x3,t,h] ⧸ (B - x0*h, x1*x2*x3 + t*h)`.
Here we construct the two affine charts of the next ordered modification, the blow-up
along `(x1, h)`, as ACTUAL unlocalized quotient rings with ACTUAL ring maps from the
x0-side chart (hence scheme maps to the R54 patch and to `OriginalPencilGlobalFamily`):

* `x1`-chart, coordinates `(x0,x1,x2,x3,t,h₂)`, `h = x1*h₂`:
  relations `B - x0*x1*h₂`, `x2*x3 + t*h₂` (strict transform: `x1*x2*x3 + t*h = x1*(x2*x3 + t*h₂)`);
* slope chart, coordinates `(x0,h₂,x2,x3,t,h)`, `x1 = h*h₂`:
  relations `B(x0, h*h₂, x2, x3) - x0*h`, `h₂*x2*x3 + t` (strict transform:
  `x1*x2*x3 + t*h = h*(h₂*x2*x3 + t)`).

We prove (Jacobian criterion, `jacobianLocalization_smooth`) that EVERY scheme point of either
chart lying over the residual singular point lies in an explicit basic open which is smooth
over `ℂ`, and that the closed points over it form the full line of slopes in each chart.

Scope: this is the second step of the ordered modification over the x0-side chart only.  The
gluing of these two charts with each other and with the sparse chart, the third ordered
centre (needed along `x2 = x3 = t = h₂ = 0` of the `x1`-chart), the base change `t = s²`,
normalization and toroidal refinement are NOT constructed here.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

inductive BZeroSecondSide
  | x1
  | slope
  deriving DecidableEq

/-- Relations of the two charts of the blow-up of the x0-side chart along `(x1, h)`. -/
def bZeroSecondRelations : BZeroSecondSide → Fin 2 → BZeroIncidenceAmbient
  | .x1 => ![bZeroIncidenceAmbientSparse - X 0 * X 1 * X 5, X 2 * X 3 + X 4 * X 5]
  | .slope => ![BZeroSaturationTask.substVar 1 (X 5 * X 1) bZeroIncidenceAmbientSparse -
      X 0 * X 5, X 1 * X 2 * X 3 + X 4]

abbrev bZeroSecondIdeal (side : BZeroSecondSide) : Ideal BZeroIncidenceAmbient :=
  Ideal.span (Set.range (bZeroSecondRelations side))

abbrev BZeroSecondChartRing (side : BZeroSecondSide) :=
  BZeroIncidenceAmbient ⧸ bZeroSecondIdeal side

/-- The blow-up substitution: `h ↦ x1*h₂` (x1-chart), `x1 ↦ h*h₂` (slope chart). -/
def bZeroSecondSubst : BZeroSecondSide → BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient
  | .x1 => BZeroSaturationTask.substVar 5 (X 1 * X 5)
  | .slope => BZeroSaturationTask.substVar 1 (X 5 * X 1)

theorem bZeroSecondRelation_mem (side : BZeroSecondSide) (j : Fin 2) :
    bZeroSecondRelations side j ∈ bZeroSecondIdeal side :=
  Ideal.subset_span ⟨j, rfl⟩

theorem bZeroSecondSubst_first (side : BZeroSecondSide) :
    bZeroSecondSubst side bZeroX0FirstRelation = bZeroSecondRelations side 0 := by
  cases side
  · simp [bZeroSecondSubst, bZeroSecondRelations, bZeroX0FirstRelation,
      BZeroSaturationTask.substVar, BZeroSaturationTask.ambientSparse_explicit,
      Function.update]
    ring
  · simp [bZeroSecondSubst, bZeroSecondRelations, bZeroX0FirstRelation,
      BZeroSaturationTask.substVar, Function.update]

/-- Strict transform of `x1*x2*x3 + t*h`: the exceptional factor times the new relation. -/
theorem bZeroSecondSubst_second (side : BZeroSecondSide) :
    bZeroSecondSubst side bZeroX0SecondRelation =
      (match side with | .x1 => X 1 | .slope => X 5) * bZeroSecondRelations side 1 := by
  cases side
  · simp [bZeroSecondSubst, bZeroSecondRelations, bZeroX0SecondRelation,
      BZeroSaturationTask.substVar, Function.update]
    ring
  · simp [bZeroSecondSubst, bZeroSecondRelations, bZeroX0SecondRelation,
      BZeroSaturationTask.substVar, Function.update]
    ring

/-- The actual ring map from the x0-side incidence chart to each new chart. -/
def bZeroSecondChartHom (side : BZeroSecondSide) :
    BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroSecondChartRing side :=
  Ideal.Quotient.liftₐ (bZeroIncidenceIdeal .x0)
    ((Ideal.Quotient.mkₐ ℂ (bZeroSecondIdeal side)).comp (bZeroSecondSubst side)) (by
    intro a ha
    have hle : bZeroIncidenceIdeal .x0 ≤ RingHom.ker ((Ideal.Quotient.mkₐ ℂ
        (bZeroSecondIdeal side)).comp (bZeroSecondSubst side)).toRingHom := by
      rw [bZeroIncidenceIdeal_x0_eq_sup]
      apply sup_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Ideal.Quotient.mk _ (bZeroSecondSubst side bZeroX0FirstRelation) = 0
        rw [bZeroSecondSubst_first, Ideal.Quotient.eq_zero_iff_mem]
        exact bZeroSecondRelation_mem side 0
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change Ideal.Quotient.mk _ (bZeroSecondSubst side bZeroX0SecondRelation) = 0
        rw [bZeroSecondSubst_second, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_left _ _ (bZeroSecondRelation_mem side 1)
    exact hle ha)

theorem bZeroSecondChartHom_mk (side : BZeroSecondSide) (p : BZeroIncidenceAmbient) :
    bZeroSecondChartHom side (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (bZeroSecondSubst side p) := rfl

abbrev BZeroSecondChartScheme (side : BZeroSecondSide) :=
  Spec (CommRingCat.of (BZeroSecondChartRing side))

/-- Actual scheme map of each new chart to the R54 glued patch. -/
def bZeroSecondChartToPatch (side : BZeroSecondSide) :
    BZeroSecondChartScheme side ⟶ BZeroIncidenceGluedFamily :=
  Spec.map (CommRingCat.ofHom (bZeroSecondChartHom side).toRingHom) ≫
    bZeroIncidenceGlueData.ι .x0

/-- Actual scheme map of each new chart to the fixed ORIGINAL global family. -/
def bZeroSecondChartToGlobal (side : BZeroSecondSide) :
    BZeroSecondChartScheme side ⟶ OriginalPencilGlobalFamily :=
  bZeroSecondChartToPatch side ≫ bZeroIncidenceGluedToGlobal

/-- The ORIGINAL parameter `t` is retained: it is coordinate 4 in each new chart. -/
theorem bZeroSecondChartHom_parameter (side : BZeroSecondSide) :
    bZeroSecondChartHom side (bZeroIncidenceChartParameter .x0) =
      Ideal.Quotient.mk _ (X 4) := by
  cases side <;> simp [bZeroIncidenceChartParameter, bZeroSecondChartHom_mk, bZeroSecondSubst,
    BZeroSaturationTask.substVar, Function.update]

/-! ## Points over the residual singular point -/

/-- Lift coordinates: slope `c` in each chart. -/
def bZeroSecondLift : BZeroSecondSide → ℂ → Fin 6 → ℂ
  | .x1, c => ![0, 0, bZeroRoot, 0, 0, c]
  | .slope, c => ![0, c, bZeroRoot, 0, 0, 0]

theorem bZeroSecondLift_relations (side : BZeroSecondSide) (c : ℂ) (j : Fin 2) :
    MvPolynomial.eval (bZeroSecondLift side c) (bZeroSecondRelations side j) = 0 := by
  have hz := bZeroRoot_pow_four
  cases side <;> fin_cases j <;>
    simp [bZeroSecondLift, bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
      BZeroSaturationTask.substVar, Function.update, hz]

def bZeroSecondPointHom (side : BZeroSecondSide) (c : ℂ) :
    BZeroSecondChartRing side →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (bZeroSecondLift side c)) (by
    intro a ha
    have hle : bZeroSecondIdeal side ≤ RingHom.ker (MvPolynomial.eval (bZeroSecondLift side c)) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact bZeroSecondLift_relations side c j
    exact hle ha)

def bZeroSecondPoint (side : BZeroSecondSide) (c : ℂ) : PrimeSpectrum (BZeroSecondChartRing side) :=
  ⟨RingHom.ker (bZeroSecondPointHom side c), RingHom.ker_isPrime _⟩

theorem bZeroSecondPointHom_comp (side : BZeroSecondSide) (c : ℂ) :
    (bZeroSecondPointHom side c).comp (bZeroSecondChartHom side).toRingHom =
      bZeroIncidenceChartPointHom .x0 0 := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [bZeroSecondPointHom, bZeroIncidenceChartPointHom, bZeroSecondChartHom_mk]
  · intro i
    change MvPolynomial.eval (bZeroSecondLift side c) (bZeroSecondSubst side (X i)) =
      MvPolynomial.eval (bZeroIncidenceLiftCoordinates 0) (X i)
    cases side <;> fin_cases i <;>
      simp [bZeroSecondLift, bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update,
        bZeroIncidenceLiftCoordinates]

/-- Every slope-`c` point of each new chart lies over the residual singular point. -/
theorem bZeroSecondPoint_over_residual (side : BZeroSecondSide) (c : ℂ) :
    PrimeSpectrum.comap (bZeroSecondChartHom side).toRingHom (bZeroSecondPoint side c) =
      bZeroIncidenceChartPoint .x0 0 := by
  apply PrimeSpectrum.ext
  change RingHom.ker ((bZeroSecondPointHom side c).comp (bZeroSecondChartHom side).toRingHom) =
    RingHom.ker (bZeroIncidenceChartPointHom .x0 0)
  rw [bZeroSecondPointHom_comp]

theorem bZeroSecondPoint_global (side : BZeroSecondSide) (c : ℂ) :
    bZeroSecondChartToGlobal side (bZeroSecondPoint side c) = bZeroGlobalPoint := by
  let q := Spec.map (CommRingCat.ofHom (bZeroSecondChartHom side).toRingHom)
  let j := bZeroIncidenceGlueData.ι .x0
  let g := bZeroIncidenceGluedToGlobal
  let x := bZeroSecondPoint side c
  have hx : q x = bZeroIncidenceChartPoint .x0 0 := bZeroSecondPoint_over_residual side c
  exact (Scheme.Hom.comp_apply (q ≫ j) g x).trans <|
    (congrArg g (Scheme.Hom.comp_apply q j x)).trans <|
    (congrArg (fun y => g (j y)) hx).trans <|
    bZeroIncidenceGluedPoint_global .x0 0

/-! ## Smooth basic opens around the whole fibre over the residual point -/

/-- The Jacobian variables: `(x2, x3)` on the x1-chart, `(x2, t)` on the slope chart. -/
def bZeroSecondJacobianVars : BZeroSecondSide → Fin 2 → Fin 6
  | .x1 => ![2, 3]
  | .slope => ![2, 4]

theorem bZeroSecondJacobianVars_injective (side : BZeroSecondSide) :
    Function.Injective (bZeroSecondJacobianVars side) := by
  cases side <;> decide

abbrev bZeroSecondJacobian (side : BZeroSecondSide) : BZeroIncidenceAmbient :=
  jacobianMinor (bZeroSecondRelations side) (bZeroSecondJacobianVars side)

theorem bZeroSecondJacobian_x1 :
    bZeroSecondJacobian .x1 = (4 * X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 3 + 4 * X 2 ^ 3) * X 2 -
      X 3 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3) := by
  rw [bZeroSecondJacobian, jacobianMinor, Matrix.det_fin_two]
  simp [bZeroSecondRelations, bZeroSecondJacobianVars,
    BZeroSaturationTask.ambientSparse_explicit, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X]
  ring

theorem bZeroSecondJacobian_slope :
    bZeroSecondJacobian .slope = 4 * X 2 ^ 3 * (X 0 ^ 4 * X 5 ^ 4 * X 1 ^ 4 + 1) := by
  rw [bZeroSecondJacobian, jacobianMinor, Matrix.det_fin_two]
  simp [bZeroSecondRelations, bZeroSecondJacobianVars,
    BZeroSaturationTask.ambientSparse_explicit, BZeroSaturationTask.substVar, Function.update,
    Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  ring

/-- The Jacobian minor comes from an explicit function on the x0-side chart. -/
def bZeroSecondJacobianSource : BZeroSecondSide → BZeroIncidenceAmbient
  | .x1 => (4 * X 0 ^ 4 * X 1 ^ 4 * X 2 ^ 3 + 4 * X 2 ^ 3) * X 2 -
      X 3 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3)
  | .slope => 4 * X 2 ^ 3 * (X 0 ^ 4 * X 1 ^ 4 + 1)

theorem bZeroSecondJacobian_eq_subst (side : BZeroSecondSide) :
    bZeroSecondSubst side (bZeroSecondJacobianSource side) = bZeroSecondJacobian side := by
  cases side
  · rw [bZeroSecondJacobian_x1]
    simp [bZeroSecondSubst, bZeroSecondJacobianSource, BZeroSaturationTask.substVar,
      Function.update, map_ofNat]
  · rw [bZeroSecondJacobian_slope]
    simp [bZeroSecondSubst, bZeroSecondJacobianSource, BZeroSaturationTask.substVar,
      Function.update, map_ofNat]
    ring

theorem bZeroSecondJacobianSource_residual_ne_zero (side : BZeroSecondSide) :
    MvPolynomial.eval bZeroSlopeZeroLift (bZeroSecondJacobianSource side) ≠ 0 := by
  have hz := bZeroRoot_pow_four
  have hz0 := bZeroRoot_ne_zero
  cases side
  · have : MvPolynomial.eval bZeroSlopeZeroLift (bZeroSecondJacobianSource .x1) = -4 := by
      simp [bZeroSecondJacobianSource, bZeroIncidenceLiftCoordinates]
      linear_combination 4 * hz
    rw [this]; norm_num
  · simp [bZeroSecondJacobianSource, bZeroIncidenceLiftCoordinates, hz0]

/-- **Smoothness of the explicit basic opens.**  The localization of each new chart at its
Jacobian minor is smooth over `ℂ`. -/
theorem bZeroSecondChart_jacobianOpen_smooth (side : BZeroSecondSide) :
    Algebra.Smooth ℂ (Localization.Away
      (Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side))) :=
  jacobianLocalization_smooth _ _ (bZeroSecondJacobianVars_injective side)

/-- **Every scheme point** of either new chart lying over the residual singular point of the
R54 patch lies in the smooth basic open of its Jacobian minor. -/
theorem bZeroSecondChart_fibre_in_jacobianOpen (side : BZeroSecondSide)
    (q : PrimeSpectrum (BZeroSecondChartRing side))
    (hq : PrimeSpectrum.comap (bZeroSecondChartHom side).toRingHom q =
      bZeroIncidenceChartPoint .x0 0) :
    Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side) ∉ q.asIdeal := by
  intro hmem
  rw [← bZeroSecondJacobian_eq_subst, ← bZeroSecondChartHom_mk] at hmem
  have hmem' : Ideal.Quotient.mk (bZeroIncidenceIdeal .x0) (bZeroSecondJacobianSource side) ∈
      (PrimeSpectrum.comap (bZeroSecondChartHom side).toRingHom q).asIdeal := hmem
  rw [hq] at hmem'
  apply bZeroSecondJacobianSource_residual_ne_zero side
  have := hmem'
  change bZeroIncidenceChartPointHom .x0 0 (Ideal.Quotient.mk _ _) = 0 at this
  simpa [bZeroIncidenceChartPointHom] using this

theorem bZeroSecondPoint_in_jacobianOpen (side : BZeroSecondSide) (c : ℂ) :
    Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side) ∉
      (bZeroSecondPoint side c).asIdeal :=
  bZeroSecondChart_fibre_in_jacobianOpen side _ (bZeroSecondPoint_over_residual side c)

/-- Consumer for the second ordered modification step over the x0-side chart. -/
theorem bZeroSecondModification_consumer :
    (∀ side, bZeroSecondSubst side bZeroX0FirstRelation = bZeroSecondRelations side 0) ∧
    (∀ side, bZeroSecondSubst side bZeroX0SecondRelation =
      (match side with | .x1 => X 1 | .slope => X 5) * bZeroSecondRelations side 1) ∧
    (∀ side c, bZeroSecondChartToGlobal side (bZeroSecondPoint side c) = bZeroGlobalPoint) ∧
    (∀ side, Algebra.Smooth ℂ (Localization.Away
      (Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side)))) ∧
    (∀ side (q : PrimeSpectrum (BZeroSecondChartRing side)),
      PrimeSpectrum.comap (bZeroSecondChartHom side).toRingHom q =
        bZeroIncidenceChartPoint .x0 0 →
      Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side) ∉ q.asIdeal) :=
  ⟨bZeroSecondSubst_first, bZeroSecondSubst_second, bZeroSecondPoint_global,
    bZeroSecondChart_jacobianOpen_smooth, bZeroSecondChart_fibre_in_jacobianOpen⟩

/-! ## The x1-chart still needs the third ordered centre `(x2, h₂)` -/

/-- The point `(x0,x1,x2,x3,t,h₂) = (0,ζ,0,0,0,0)` of the x1-chart. -/
abbrev bZeroThirdCentrePoint : Fin 6 → ℂ := ![0, bZeroRoot, 0, 0, 0, 0]

theorem not_X1_dvd_ambientSparse :
    ¬ (X 1 : BZeroIncidenceAmbient) ∣ bZeroIncidenceAmbientSparse := by
  rintro ⟨w, hw⟩
  have := congrArg (MvPolynomial.eval (0 : Fin 6 → ℂ)) hw
  simp [BZeroSaturationTask.ambientSparse_explicit] at this

abbrev bZeroX1FirstRelation : BZeroIncidenceAmbient := bZeroSecondRelations .x1 0

theorem bZeroX1FirstRelation_eq :
    bZeroX1FirstRelation = bZeroIncidenceAmbientSparse - X 0 * X 1 * X 5 := rfl

theorem bZeroX1FirstRelation_ne_zero : bZeroX1FirstRelation ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (0 : Fin 6 → ℂ)) h
  simp [bZeroX1FirstRelation_eq, BZeroSaturationTask.ambientSparse_explicit] at this

theorem eval_thirdCentre_x1FirstRelation :
    MvPolynomial.eval bZeroThirdCentrePoint bZeroX1FirstRelation = 0 := by
  have hz := bZeroRoot_pow_four
  rw [bZeroX1FirstRelation_eq]
  simp [BZeroSaturationTask.ambientSparse_explicit, hz]

theorem degreeOf_five_x1FirstRelation_le : degreeOf 5 bZeroX1FirstRelation ≤ 1 := by
  rw [bZeroX1FirstRelation_eq]
  have h1 : ∀ j : Fin 6, j ≠ 5 → degreeOf 5 (X j : BZeroIncidenceAmbient) = 0 := by
    intro j hj; classical rw [degreeOf_X]; simp [Ne.symm hj]
  have h5 : degreeOf 5 (X 5 : BZeroIncidenceAmbient) = 1 := by
    classical rw [degreeOf_X]; simp
  have := degreeOf_sub_le 5 bZeroIncidenceAmbientSparse (X 0 * X 1 * X 5)
  have := degreeOf_mul_le 5 (X 0 * X 1 : BZeroIncidenceAmbient) (X 5)
  have := degreeOf_mul_le 5 (X 0 : BZeroIncidenceAmbient) (X 1)
  have := degreeOf_five_ambientSparse
  have := h1 0 (by decide)
  have := h1 1 (by decide)
  omega

theorem isUnit_of_x1FirstRelation_factor (u v : BZeroIncidenceAmbient)
    (huv : bZeroX1FirstRelation = u * v) (hu : degreeOf 5 u = 0) : IsUnit u := by
  have hpu : pderiv 5 u = 0 :=
    pderiv_eq_zero_of_notMem_vars (BZeroSaturationTask.notMem_vars_of_degreeOf_eq_zero 5 u hu)
  have hd := congrArg (pderiv 5) huv
  rw [Derivation.leibniz, hpu, smul_zero, add_zero, smul_eq_mul, bZeroX1FirstRelation_eq] at hd
  simp [pderiv_five_ambientSparse, pderiv_X] at hd
  have hdvd : u ∣ (X 0 * X 1 : BZeroIncidenceAmbient) :=
    ⟨-(pderiv 5 v), by linear_combination -hd⟩
  have hu0 : u ≠ 0 := by
    rintro rfl; exact bZeroX1FirstRelation_ne_zero (by simpa using huv)
  by_contra hnu
  obtain ⟨p, hp, hpu'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu0
  have hpX : p ∣ (X 0 : BZeroIncidenceAmbient) ∨ p ∣ (X 1 : BZeroIncidenceAmbient) :=
    hp.prime.dvd_or_dvd (hpu'.trans hdvd)
  have hXdvd : ∀ i : Fin 6, p ∣ (X i : BZeroIncidenceAmbient) →
      (X i : BZeroIncidenceAmbient) ∣ u := by
    intro i hpi
    obtain ⟨w, hw⟩ := hpi
    have hwu : IsUnit w := ((X_prime (R := ℂ) (σ := Fin 6) (i := i)).irreducible.isUnit_or_isUnit
      hw).resolve_left hp.not_isUnit
    obtain ⟨w', hw'⟩ := hwu.exists_right_inv
    exact (show (X i : BZeroIncidenceAmbient) ∣ p from
      ⟨w', by rw [hw, mul_assoc, hw', mul_one]⟩).trans hpu'
  have hB : bZeroIncidenceAmbientSparse = u * v + X 0 * X 1 * X 5 := by
    rw [← huv, bZeroX1FirstRelation_eq]; ring
  rcases hpX with h | h
  · obtain ⟨c, hc⟩ := hXdvd 0 h
    exact BZeroSaturationTask.not_X0_dvd_ambientSparse ⟨c * v + X 1 * X 5, by rw [hB, hc]; ring⟩
  · obtain ⟨c, hc⟩ := hXdvd 1 h
    exact not_X1_dvd_ambientSparse ⟨c * v + X 0 * X 5, by rw [hB, hc]; ring⟩

theorem bZeroX1FirstRelation_irreducible : Irreducible bZeroX1FirstRelation := by
  refine ⟨fun hunit => ?_, fun u v huv => ?_⟩
  · exact (hunit.map (MvPolynomial.eval bZeroThirdCentrePoint)).ne_zero
      eval_thirdCentre_x1FirstRelation
  · have hu0 : u ≠ 0 := by rintro rfl; exact bZeroX1FirstRelation_ne_zero (by simpa using huv)
    have hv0 : v ≠ 0 := by rintro rfl; exact bZeroX1FirstRelation_ne_zero (by simpa using huv)
    have hdeg := degreeOf_mul_eq (n := 5) hu0 hv0
    rw [← huv] at hdeg
    have hle := degreeOf_five_x1FirstRelation_le
    by_cases hu : degreeOf 5 u = 0
    · exact Or.inl (isUnit_of_x1FirstRelation_factor u v huv hu)
    · exact Or.inr (isUnit_of_x1FirstRelation_factor v u (by rw [huv, mul_comm]) (by omega))

theorem span_x1FirstRelation_isPrime : (Ideal.span {bZeroX1FirstRelation}).IsPrime :=
  (Ideal.span_singleton_prime bZeroX1FirstRelation_ne_zero).mpr
    bZeroX1FirstRelation_irreducible.prime

theorem bZeroSecondIdeal_x1_eq_sup :
    bZeroSecondIdeal .x1 = Ideal.span {bZeroX1FirstRelation} ⊔
      Ideal.span {bZeroSecondRelations .x1 1} := by
  rw [bZeroSecondIdeal, ← Ideal.span_union, Set.singleton_union]
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- **The x1-chart of the second modification is still singular** at `(0,ζ,0,0,0,0)`
(where `x2 = x3 = t = h₂ = 0`): every localization at an element not vanishing there fails to
be formally smooth over `ℂ`.  Hence the third ordered centre `(x2, h₂)` is required. -/
theorem bZeroX1Chart_not_formallySmooth_near_thirdCentre (g : BZeroIncidenceAmbient)
    (hg : MvPolynomial.eval bZeroThirdCentrePoint g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away
      (Ideal.Quotient.mk (bZeroSecondIdeal .x1) g)) := by
  rw [bZeroSecondIdeal_x1_eq_sup]
  refine not_formallySmooth_localized_prime_pair bZeroX1FirstRelation bZeroThirdCentrePoint
    span_x1FirstRelation_isPrime eval_thirdCentre_x1FirstRelation
    (bZeroSecondRelations .x1 1) 1 (X 2) 1 (X 3) (X 4) (X 5) g
    (by simp [bZeroSecondRelations]) ?_ (by simp) (by simp) (by simp) (by simp) hg
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have := congrArg (MvPolynomial.eval ![1, 1, 1, 1, 1, 6]) hc
  simp [bZeroSecondRelations, bZeroX1FirstRelation_eq,
    BZeroSaturationTask.ambientSparse_explicit] at this
  norm_num at this

/-- The third-centre point lies over the point `(x0,x1,x2,x3,t,h) = (0,ζ,0,0,0,0)` of the
x0-side chart, which lies over the ORIGINAL B-zero point `x = (0,ζ,0,0)`, `t = 0`. -/
theorem bZeroThirdCentrePoint_image (p : BZeroIncidenceAmbient) :
    MvPolynomial.eval bZeroThirdCentrePoint (bZeroSecondSubst .x1 p) =
      MvPolynomial.eval ![0, bZeroRoot, 0, 0, 0, 0] p := by
  have : (MvPolynomial.eval bZeroThirdCentrePoint).comp (bZeroSecondSubst .x1).toRingHom =
      MvPolynomial.eval ![0, bZeroRoot, 0, 0, 0, 0] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      fin_cases i <;> simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]
  exact congrArg (fun F => F p) this

/-- Status of the ordered B-zero modification over the x0-side chart after two centres:
the fibre over the R54 residual point is resolved, but the x1-chart is still singular at a
point over another original B-zero point, so the third ordered centre is required. -/
theorem bZeroSecondModification_status :
    (∀ side (q : PrimeSpectrum (BZeroSecondChartRing side)),
      PrimeSpectrum.comap (bZeroSecondChartHom side).toRingHom q =
        bZeroIncidenceChartPoint .x0 0 →
      Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side) ∉ q.asIdeal) ∧
    (∀ side, Algebra.Smooth ℂ (Localization.Away
      (Ideal.Quotient.mk (bZeroSecondIdeal side) (bZeroSecondJacobian side)))) ∧
    (∀ g : BZeroIncidenceAmbient, MvPolynomial.eval bZeroThirdCentrePoint g ≠ 0 →
      ¬ Algebra.FormallySmooth ℂ (Localization.Away
        (Ideal.Quotient.mk (bZeroSecondIdeal .x1) g))) :=
  ⟨bZeroSecondChart_fibre_in_jacobianOpen, bZeroSecondChart_jacobianOpen_smooth,
    bZeroX1Chart_not_formallySmooth_near_thirdCentre⟩

end
end E11Paper1
