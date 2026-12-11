module

public import E11Paper1.Chart4.BZeroSecondSlopeResolutionCharts

@[expose] public section

/-!
# BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION, part 2: the reciprocal overlap isomorphisms

All three required overlaps are with the central conifold chart `U3 = (x0,v,p,r,h)`:

* `U1[1/q] ≃ U3[1/v]`:  `v = 1/q`, `p = a q`, `r = b q`;
* `U2[1/p] ≃ U3[1/p]`:  `p₃ = 1/p₂`, `v = a p₂`, `r = -p₂ c`;
* `U4[1/v] ≃ U3[1/r]`:  `r = 1/v₄`, `v = b v₄`, `p = -c v₄`.

Each is a genuine reciprocal localization ring isomorphism, built from mutually inverse lifts,
compatible with the actual chart maps from `S` (hence from the actual second-slope quadratic
chart `T`), and preserving the new parameter `s`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic tools for the chart quotients -/

/-- Lift of an explicit substitution to a resolution chart. -/
def ssLift (c : BZeroSSChart) {T' : Type} [CommRing T'] [Algebra ℂ T'] (vals : Fin 5 → T')
    (h : aeval vals (bZeroSSRelation c) = 0) : BZeroSSChartRing c →ₐ[ℂ] T' :=
  Ideal.Quotient.liftₐ _ (aeval vals) (by
    intro a ha
    have hle : Ideal.span {bZeroSSRelation c} ≤ RingHom.ker (aeval vals).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact h
    exact hle ha)

theorem ssLift_mk (c : BZeroSSChart) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') (h : aeval vals (bZeroSSRelation c) = 0) (p : HypAmbient) :
    ssLift c vals h (Ideal.Quotient.mk _ p) = aeval vals p := rfl

theorem ssLift_X (c : BZeroSSChart) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') (h : aeval vals (bZeroSSRelation c) = 0) (k : Fin 5) :
    ssLift c vals h (ssX k) = vals k := by
  rw [ssLift_mk, aeval_X]

/-- Ring homs out of a hypersurface chart agree once they agree on constants and coordinates. -/
theorem hypQuot_ringHom_ext {F : HypAmbient} {T' : Type} [CommRing T']
    {φ ψ : HypChartRing F →+* T'}
    (hC : ∀ r : ℂ, φ (algebraMap ℂ _ r) = ψ (algebraMap ℂ _ r))
    (hX : ∀ k, φ (hypX k) = ψ (hypX k)) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro k; exact hX k

theorem bZeroSSRelation_aeval (c : BZeroSSChart) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') :
    aeval vals (bZeroSSRelation c) =
      aeval (fun k => aeval vals (bZeroSSSubst c k))
        (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 0) := by
  rw [bZeroSSRelation]
  have : (aeval vals).comp (aeval (bZeroSSSubst c)) =
      aeval (fun k => aeval vals (bZeroSSSubst c k)) := by
    apply MvPolynomial.algHom_ext; intro k; simp
  rw [← AlgHom.comp_apply, this]

/-- If the chart substitution evaluated at `vals` reproduces the coordinates of an algebra map
out of `S`, the chart relation vanishes at `vals`. -/
theorem ssRelation_vanish_of_coords (c : BZeroSSChart) {T' : Type} [CommRing T']
    [Algebra ℂ T'] (ρ : BZeroSecondSlopeSubstRing →ₐ[ℂ] T') (vals : Fin 5 → T')
    (hv : ∀ k, aeval vals (bZeroSSSubst c k) = ρ (chartX k)) :
    aeval vals (bZeroSSRelation c) = 0 := by
  rw [bZeroSSRelation_aeval, show (fun k => aeval vals (bZeroSSSubst c k)) =
    fun k => ρ (chartX k) from funext hv]
  exact chart_relation_apply ρ 0

/-- The images of the coordinates of `S` under an algebra map out of a chart. -/
theorem ssFromSubst_comp_X (c : BZeroSSChart) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (ρ : BZeroSSChartRing c →ₐ[ℂ] T') (k : Fin 6) :
    ρ (bZeroSSFromSubst c (chartX k)) = aeval (fun j => ρ (ssX j)) (bZeroSSSubst c k) := by
  rw [bZeroSSFromSubst_X]
  have : ρ.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSSRelation c})) =
      aeval (fun j => ρ (ssX j)) := by
    apply MvPolynomial.algHom_ext; intro j; simp
  exact congrArg (fun f => f (bZeroSSSubst c k)) this

/-! ## Localizations of the charts at a coordinate -/

/-- The chart `c` with coordinate `k` inverted. -/
abbrev SSAway (c : BZeroSSChart) (k : Fin 5) := Localization.Away (ssX k : BZeroSSChartRing c)

abbrev ssLocX (c : BZeroSSChart) (k : Fin 5) (j : Fin 5) : SSAway c k :=
  algebraMap _ _ (ssX (c := c) j)

abbrev ssLocInv (c : BZeroSSChart) (k : Fin 5) : SSAway c k :=
  IsLocalization.Away.invSelf (ssX (c := c) k)

theorem ssLoc_mul_inv (c : BZeroSSChart) (k : Fin 5) : ssLocX c k k * ssLocInv c k = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- A transition map `U_c → U_{c'}[1/k']` given by explicit values reproducing the
`S`-coordinates. -/
def ssTrans (c : BZeroSSChart) {c' : BZeroSSChart} {k' : Fin 5} (vals : Fin 5 → SSAway c' k')
    (hv : ∀ j, aeval vals (bZeroSSSubst c j) =
      algebraMap _ (SSAway c' k') (bZeroSSFromSubst c' (chartX j))) :
    BZeroSSChartRing c →ₐ[ℂ] SSAway c' k' :=
  ssLift c vals (ssRelation_vanish_of_coords c
    ((IsScalarTower.toAlgHom ℂ _ _).comp (bZeroSSFromSubst c')) vals hv)

theorem ssTrans_X (c : BZeroSSChart) {c' : BZeroSSChart} {k' : Fin 5}
    (vals : Fin 5 → SSAway c' k') (hv) (j : Fin 5) : ssTrans c vals hv (ssX j) = vals j :=
  ssLift_X _ _ _ j

/-- Compatibility of a transition map with the chart maps from `S`. -/
theorem ssTrans_compat (c : BZeroSSChart) {c' : BZeroSSChart} {k' : Fin 5}
    (vals : Fin 5 → SSAway c' k') (hv) :
    (ssTrans c vals hv).toRingHom.comp (bZeroSSFromSubst c).toRingHom =
      (algebraMap (BZeroSSChartRing c') (SSAway c' k')).comp (bZeroSSFromSubst c').toRingHom := by
  apply chartQuot_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing c') (SSAway c' k') r
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [ssFromSubst_comp_X, show (fun j => ssTrans c vals hv (ssX j)) = vals from
      funext (ssTrans_X c vals hv), hv]

theorem ssAway_lift_algebraMap {c c' : BZeroSSChart} {k k' : Fin 5}
    (G : BZeroSSChartRing c →ₐ[ℂ] SSAway c' k') (hG : IsUnit (G (ssX k))) (r : ℂ) :
    IsLocalization.Away.lift (ssX k : BZeroSSChartRing c) (g := G.toRingHom) hG
      (algebraMap ℂ (SSAway c k) r) = algebraMap ℂ (SSAway c' k') r := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing c) (SSAway c k) r,
    IsLocalization.Away.lift_eq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

/-- Reduction of the round-trip identity to the chart coordinates. -/
theorem ssAway_roundTrip {c c' : BZeroSSChart} {k k' : Fin 5}
    (F : BZeroSSChartRing c →ₐ[ℂ] SSAway c' k') (G : BZeroSSChartRing c' →ₐ[ℂ] SSAway c k)
    (hG : IsUnit (G (ssX k')))
    (h : ∀ j, IsLocalization.Away.lift (ssX k' : BZeroSSChartRing c') (g := G.toRingHom) hG
      (F (ssX j)) = ssLocX c k j) :
    (IsLocalization.Away.lift (ssX k' : BZeroSSChartRing c') (g := G.toRingHom) hG).comp
      F.toRingHom = algebraMap _ (SSAway c k) := by
  apply hypQuot_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    erw [ssAway_lift_algebraMap]
    exact (IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing c) (SSAway c k) r).symm
  · intro j
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact h j

theorem ssAway_lift_locX {c c' : BZeroSSChart} {k k' : Fin 5}
    (G : BZeroSSChartRing c' →ₐ[ℂ] SSAway c k) (hG : IsUnit (G (ssX k'))) (j : Fin 5) :
    IsLocalization.Away.lift (ssX k' : BZeroSSChartRing c') (g := G.toRingHom) hG
      (ssLocX c' k' j) = G (ssX j) :=
  IsLocalization.Away.lift_eq _ hG _

/-! ## The three arms `U1, U2, U4` glued to the central chart `U3` -/

/-- The three outer charts, each glued to `U3`. -/
inductive BZeroSSArm
  | u1
  | u2
  | u4
  deriving DecidableEq

/-- The chart of an arm. -/
abbrev BZeroSSArm.chart (e : BZeroSSArm) : BZeroSSChart :=
  BZeroSSArm.casesOn (motive := fun _ => BZeroSSChart) e .u1 .u2 .u4

/-- The reciprocal slope on the arm chart: `q`, `p`, `v` respectively. -/
abbrev BZeroSSArm.slope (e : BZeroSSArm) : Fin 5 :=
  BZeroSSArm.casesOn (motive := fun _ => Fin 5) e 3 2 2

/-- The reciprocal slope on `U3`: `v`, `p`, `r` respectively. -/
abbrev BZeroSSArm.slope3 (e : BZeroSSArm) : Fin 5 :=
  BZeroSSArm.casesOn (motive := fun _ => Fin 5) e 1 2 3

example : BZeroSSArm.slope3 .u1 = 1 := by with_reducible rfl

/-- The actual open `U_arm ∩ U3 ⊆ U_arm`. -/
abbrev SSArmAway (e : BZeroSSArm) := SSAway e.chart e.slope

/-- The actual open `U_arm ∩ U3 ⊆ U3`. -/
abbrev SSArmAway3 (e : BZeroSSArm) := SSAway .u3 e.slope3

/-- `U_arm → U3[1/·]`. -/
def bZeroSSArmToU3Vals : (e : BZeroSSArm) → Fin 5 → SSArmAway3 e
  | .u1 => ![ssLocX .u3 1 0, ssLocX .u3 1 1 * ssLocX .u3 1 2, ssLocX .u3 1 3 * ssLocX .u3 1 1,
      ssLocInv .u3 1, ssLocX .u3 1 4]
  | .u2 => ![ssLocX .u3 2 0, ssLocX .u3 2 1 * ssLocX .u3 2 2, ssLocInv .u3 2,
      -(ssLocX .u3 2 2 * ssLocX .u3 2 3), ssLocX .u3 2 4]
  | .u4 => ![ssLocX .u3 3 0, ssLocX .u3 3 3 * ssLocX .u3 3 1, ssLocInv .u3 3,
      -(ssLocX .u3 3 2 * ssLocX .u3 3 3), ssLocX .u3 3 4]

/-- `U3 → U_arm[1/·]`. -/
def bZeroSSU3ToArmVals : (e : BZeroSSArm) → Fin 5 → SSArmAway e
  | .u1 => ![ssLocX .u1 3 0, ssLocInv .u1 3, ssLocX .u1 3 1 * ssLocX .u1 3 3,
      ssLocX .u1 3 2 * ssLocX .u1 3 3, ssLocX .u1 3 4]
  | .u2 => ![ssLocX .u2 2 0, ssLocX .u2 2 1 * ssLocX .u2 2 2, ssLocInv .u2 2,
      -(ssLocX .u2 2 2 * ssLocX .u2 2 3), ssLocX .u2 2 4]
  | .u4 => ![ssLocX .u4 2 0, ssLocX .u4 2 1 * ssLocX .u4 2 2, -(ssLocX .u4 2 3 * ssLocX .u4 2 2),
      ssLocInv .u4 2, ssLocX .u4 2 4]

theorem bZeroSSArmToU3_coords (e : BZeroSSArm) (k : Fin 6) :
    aeval (bZeroSSArmToU3Vals e) (bZeroSSSubst e.chart k) =
      algebraMap _ (SSArmAway3 e) (bZeroSSFromSubst .u3 (chartX k)) := by
  rw [bZeroSSFromSubst_X]
  cases e
  · have hi := ssLoc_mul_inv .u3 1
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSArmToU3Vals, BZeroSSArm.chart,
        BZeroSSArm.slope3, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (-(ssLocX .u3 1 2 * ssLocX .u3 1 3 *
            (ssLocX .u3 1 1 * ssLocInv .u3 1 + 1))) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 1 1 * ssLocX .u3 1 2 * ssLocX .u3 1 3) * hi
  · have hi := ssLoc_mul_inv .u3 2
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSArmToU3Vals, BZeroSSArm.chart,
        BZeroSSArm.slope3, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (-(ssLocX .u3 2 1 * ssLocX .u3 2 3 *
            (ssLocX .u3 2 2 * ssLocInv .u3 2 + 1))) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 2 1 * ssLocX .u3 2 3 *
            (ssLocX .u3 2 2 * ssLocInv .u3 2 + 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 2 1 * ssLocX .u3 2 2 * ssLocX .u3 2 3) * hi
  · have hi := ssLoc_mul_inv .u3 3
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSArmToU3Vals, BZeroSSArm.chart,
        BZeroSSArm.slope3, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (-(ssLocX .u3 3 1 * ssLocX .u3 3 2 *
            (ssLocX .u3 3 3 * ssLocInv .u3 3 + 1))) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 3 1 * ssLocX .u3 3 2 *
            (ssLocX .u3 3 3 * ssLocInv .u3 3 + 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 3 1 * ssLocX .u3 3 2 * ssLocX .u3 3 3) * hi

theorem bZeroSSU3ToArm_coords (e : BZeroSSArm) (k : Fin 6) :
    aeval (bZeroSSU3ToArmVals e) (bZeroSSSubst .u3 k) =
      algebraMap _ (SSArmAway e) (bZeroSSFromSubst e.chart (chartX k)) := by
  rw [bZeroSSFromSubst_X]
  cases e
  · have hi := ssLoc_mul_inv .u1 3
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSU3ToArmVals, BZeroSSArm.chart,
        BZeroSSArm.slope, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u1 3 2) * hi
        | linear_combination (norm := ring1!) (ssLocX .u1 3 1) * hi
        | linear_combination (norm := ring1!) (ssLocX .u1 3 1 * ssLocX .u1 3 2 * ssLocX .u1 3 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u1 3 1 * ssLocX .u1 3 2 * ssLocX .u1 3 3)) * hi
  · have hi := ssLoc_mul_inv .u2 2
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSU3ToArmVals, BZeroSSArm.chart,
        BZeroSSArm.slope, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u2 2 1) * hi
        | linear_combination (norm := ring1!) (ssLocX .u2 2 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u2 2 3)) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u2 2 1 * ssLocX .u2 2 2 * ssLocX .u2 2 3)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u2 2 1 * ssLocX .u2 2 2 * ssLocX .u2 2 3) * hi
  · have hi := ssLoc_mul_inv .u4 2
    fin_cases k <;>
      simp only [bZeroSSSubst, bZeroSSToric, bZeroSSU3ToArmVals, BZeroSSArm.chart,
        BZeroSSArm.slope, map_mul, map_neg, map_pow, aeval_X, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u4 2 1) * hi
        | linear_combination (norm := ring1!) (ssLocX .u4 2 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u4 2 3)) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u4 2 1 * ssLocX .u4 2 2 * ssLocX .u4 2 3)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u4 2 1 * ssLocX .u4 2 2 * ssLocX .u4 2 3) * hi

/-- The transition `U_arm → U3[1/·]`. -/
def bZeroSSArmToU3 (e : BZeroSSArm) : BZeroSSChartRing e.chart →ₐ[ℂ] SSArmAway3 e :=
  ssTrans e.chart (bZeroSSArmToU3Vals e) (bZeroSSArmToU3_coords e)

/-- The transition `U3 → U_arm[1/·]`. -/
def bZeroSSU3ToArm (e : BZeroSSArm) : BZeroSSChartRing .u3 →ₐ[ℂ] SSArmAway e :=
  ssTrans .u3 (bZeroSSU3ToArmVals e) (bZeroSSU3ToArm_coords e)

theorem bZeroSSArmToU3_X (e : BZeroSSArm) (j : Fin 5) :
    bZeroSSArmToU3 e (ssX j) = bZeroSSArmToU3Vals e j := ssTrans_X _ _ _ j

theorem bZeroSSU3ToArm_X (e : BZeroSSArm) (j : Fin 5) :
    bZeroSSU3ToArm e (ssX j) = bZeroSSU3ToArmVals e j := ssTrans_X _ _ _ j

theorem bZeroSSArmToU3_unit (e : BZeroSSArm) : IsUnit (bZeroSSArmToU3 e (ssX e.slope)) := by
  rw [bZeroSSArmToU3_X]
  cases e <;> exact isUnit_invSelf _

theorem bZeroSSU3ToArm_unit (e : BZeroSSArm) : IsUnit (bZeroSSU3ToArm e (ssX e.slope3)) := by
  rw [bZeroSSU3ToArm_X]
  cases e <;> exact isUnit_invSelf _

/-- Image of the inverted `U3`-slope under the lift of `U3 → U_arm[1/·]`. -/
theorem bZeroSSU3ToArm_lift_inv (e : BZeroSSArm) :
    IsLocalization.Away.lift (ssX e.slope3 : BZeroSSChartRing .u3)
      (g := (bZeroSSU3ToArm e).toRingHom) (bZeroSSU3ToArm_unit e) (ssLocInv .u3 e.slope3) =
      ssLocX e.chart e.slope e.slope := by
  apply lift_invSelf_eq
  change bZeroSSU3ToArm e (ssX e.slope3) * _ = 1
  rw [bZeroSSU3ToArm_X]
  cases e
  · simpa [bZeroSSU3ToArmVals, BZeroSSArm.slope3, mul_comm] using ssLoc_mul_inv .u1 3
  · simpa [bZeroSSU3ToArmVals, BZeroSSArm.slope3, mul_comm] using ssLoc_mul_inv .u2 2
  · simpa [bZeroSSU3ToArmVals, BZeroSSArm.slope3, mul_comm] using ssLoc_mul_inv .u4 2

/-- Image of the inverted arm-slope under the lift of `U_arm → U3[1/·]`. -/
theorem bZeroSSArmToU3_lift_inv (e : BZeroSSArm) :
    IsLocalization.Away.lift (ssX e.slope : BZeroSSChartRing e.chart)
      (g := (bZeroSSArmToU3 e).toRingHom) (bZeroSSArmToU3_unit e) (ssLocInv e.chart e.slope) =
      ssLocX .u3 e.slope3 e.slope3 := by
  apply lift_invSelf_eq
  change bZeroSSArmToU3 e (ssX e.slope) * _ = 1
  rw [bZeroSSArmToU3_X]
  cases e
  · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, mul_comm] using ssLoc_mul_inv .u3 1
  · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, mul_comm] using ssLoc_mul_inv .u3 2
  · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, mul_comm] using ssLoc_mul_inv .u3 3

theorem bZeroSSArm_h1 (e : BZeroSSArm) :
    (IsLocalization.Away.lift (ssX e.slope3 : BZeroSSChartRing .u3)
      (g := (bZeroSSU3ToArm e).toRingHom) (bZeroSSU3ToArm_unit e)).comp
        (bZeroSSArmToU3 e).toRingHom = algebraMap _ (SSArmAway e) := by
  apply ssAway_roundTrip
  intro j
  have hinv := bZeroSSU3ToArm_lift_inv e
  have hG : ∀ k, IsLocalization.Away.lift (ssX e.slope3 : BZeroSSChartRing .u3)
      (g := (bZeroSSU3ToArm e).toRingHom) (bZeroSSU3ToArm_unit e) (ssLocX .u3 e.slope3 k) =
        bZeroSSU3ToArmVals e k := fun k => by rw [ssAway_lift_locX, bZeroSSU3ToArm_X]
  rw [bZeroSSArmToU3_X]
  cases e
  · have hi := ssLoc_mul_inv .u1 3
    fin_cases j <;>
      simp only [bZeroSSArmToU3Vals, map_mul, map_neg, hG, bZeroSSU3ToArmVals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u1 3 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u1 3 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u1 3 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u1 3 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u1 3 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u1 3 3)) * hi
  · have hi := ssLoc_mul_inv .u2 2
    fin_cases j <;>
      simp only [bZeroSSArmToU3Vals, map_mul, map_neg, hG, bZeroSSU3ToArmVals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u2 2 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u2 2 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u2 2 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u2 2 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u2 2 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u2 2 3)) * hi
  · have hi := ssLoc_mul_inv .u4 2
    fin_cases j <;>
      simp only [bZeroSSArmToU3Vals, map_mul, map_neg, hG, bZeroSSU3ToArmVals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u4 2 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u4 2 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u4 2 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u4 2 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u4 2 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u4 2 3)) * hi

theorem bZeroSSArm_h2 (e : BZeroSSArm) :
    (IsLocalization.Away.lift (ssX e.slope : BZeroSSChartRing e.chart)
      (g := (bZeroSSArmToU3 e).toRingHom) (bZeroSSArmToU3_unit e)).comp
        (bZeroSSU3ToArm e).toRingHom = algebraMap _ (SSArmAway3 e) := by
  apply ssAway_roundTrip
  intro j
  have hinv := bZeroSSArmToU3_lift_inv e
  have hG : ∀ k, IsLocalization.Away.lift (ssX e.slope : BZeroSSChartRing e.chart)
      (g := (bZeroSSArmToU3 e).toRingHom) (bZeroSSArmToU3_unit e) (ssLocX e.chart e.slope k) =
        bZeroSSArmToU3Vals e k := fun k => by rw [ssAway_lift_locX, bZeroSSArmToU3_X]
  rw [bZeroSSU3ToArm_X]
  cases e
  · have hi := ssLoc_mul_inv .u3 1
    fin_cases j <;>
      simp only [bZeroSSU3ToArmVals, map_mul, map_neg, hG, bZeroSSArmToU3Vals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u3 1 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 1 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 1 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 1 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 1 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 1 3)) * hi
  · have hi := ssLoc_mul_inv .u3 2
    fin_cases j <;>
      simp only [bZeroSSU3ToArmVals, map_mul, map_neg, hG, bZeroSSArmToU3Vals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u3 2 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 2 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 2 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 2 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 2 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 2 3)) * hi
  · have hi := ssLoc_mul_inv .u3 3
    fin_cases j <;>
      simp only [bZeroSSU3ToArmVals, map_mul, map_neg, hG, bZeroSSArmToU3Vals, hinv, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      first
        | rfl
        | ring1!
        | linear_combination (norm := ring1!) (ssLocX .u3 3 1) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 3 1)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 3 2) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 3 2)) * hi
        | linear_combination (norm := ring1!) (ssLocX .u3 3 3) * hi
        | linear_combination (norm := ring1!) (-(ssLocX .u3 3 3)) * hi

/-- **The three reciprocal overlap isomorphisms** `U_arm[1/·] ≃ U3[1/·]`. -/
def bZeroSSArmOverlapEquiv (e : BZeroSSArm) : SSArmAway e ≃+* SSArmAway3 e :=
  awayRingEquivOfLifts _ _ (bZeroSSArmToU3 e).toRingHom (bZeroSSU3ToArm e).toRingHom
    (bZeroSSArmToU3_unit e) (bZeroSSU3ToArm_unit e) (bZeroSSArm_h1 e) (bZeroSSArm_h2 e)

theorem bZeroSSArmOverlapEquiv_algebraMap (e : BZeroSSArm) (x : BZeroSSChartRing e.chart) :
    bZeroSSArmOverlapEquiv e (algebraMap _ _ x) = bZeroSSArmToU3 e x :=
  awayRingEquivOfLifts_algebraMap _ _ _ _ _ _ _ _ x

theorem bZeroSSArmOverlapEquiv_symm_algebraMap (e : BZeroSSArm) (x : BZeroSSChartRing .u3) :
    (bZeroSSArmOverlapEquiv e).symm (algebraMap _ _ x) = bZeroSSU3ToArm e x :=
  awayRingEquivOfLifts_symm_algebraMap _ _ _ _ _ _ _ _ x

/-- **Compatibility with the chart maps from `S`** on each overlap. -/
theorem bZeroSSArm_compat (e : BZeroSSArm) :
    (algebraMap (BZeroSSChartRing e.chart) (SSArmAway e)).comp (bZeroSSFromSubst e.chart).toRingHom =
      (bZeroSSU3ToArm e).toRingHom.comp (bZeroSSFromSubst .u3).toRingHom :=
  (ssTrans_compat _ _ _).symm

/-- The reciprocal relation (slope times reciprocal slope is `1`) and agreement of `s`. -/
theorem bZeroSSArm_reciprocal (e : BZeroSSArm) :
    bZeroSSArmOverlapEquiv e (ssLocX e.chart e.slope e.slope) * ssLocX .u3 e.slope3 e.slope3 = 1 ∧
    bZeroSSArmOverlapEquiv e (algebraMap _ _ (bZeroSSFromQuad e.chart (AdjoinRoot.root _))) =
      algebraMap _ _ (bZeroSSFromQuad .u3 (AdjoinRoot.root _)) := by
  constructor
  · rw [bZeroSSArmOverlapEquiv_algebraMap, bZeroSSArmToU3_X]
    cases e
    · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, BZeroSSArm.slope3, mul_comm] using
        ssLoc_mul_inv .u3 1
    · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, BZeroSSArm.slope3, mul_comm] using
        ssLoc_mul_inv .u3 2
    · simpa [bZeroSSArmToU3Vals, BZeroSSArm.slope, BZeroSSArm.slope3, mul_comm] using
        ssLoc_mul_inv .u3 3
  · rw [bZeroSSArmOverlapEquiv_algebraMap]
    have h1 := congrArg (fun f => f (chartX 4)) (bZeroSSArm_compat e).symm
    have hA : bZeroSSFromQuad e.chart (AdjoinRoot.root _) = bZeroSSFromSubst e.chart (chartX 4) := by
      simp only [bZeroSSFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
      erw [show bZeroSecondSlopeSubstEquiv (AdjoinRoot.root _) = chartX 4 from
        bZeroQuadSubstEquiv_root _]
    have hB : bZeroSSFromQuad .u3 (AdjoinRoot.root _) = bZeroSSFromSubst .u3 (chartX 4) := by
      simp only [bZeroSSFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
      erw [show bZeroSecondSlopeSubstEquiv (AdjoinRoot.root _) = chartX 4 from
        bZeroQuadSubstEquiv_root _]
    rw [hA, hB]
    have := congrArg (fun f => f (chartX 4)) (ssTrans_compat e.chart (bZeroSSArmToU3Vals e)
      (bZeroSSArmToU3_coords e))
    exact this

end
end E11Paper1.Chart4
