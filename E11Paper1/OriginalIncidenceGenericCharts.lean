module

public import E11Paper1.OriginalPencilBZeroEffectiveGluing

@[expose] public section

/-!
# The first incidence modification of an arbitrary smooth ORIGINAL chart

For a smooth original cone `i.succ` (`i : Fin 10`) with its literal polynomial presentation
`OriginalPencilSmoothChartAlgebra i = ℂ[x₀,…,x₃][t]/(x₀x₁x₂x₃ + t·Bᵢ)`, where
`Bᵢ = originalPencilSmoothSparsePolynomial i`, we form the two polynomial incidence quotients

* `x0` side: `ℂ[x₀,…,x₃,t,h]/(Bᵢ - x₀h, x₁x₂x₃ + th)`,
* `sparse` side: `ℂ[x₀,…,x₃,t,h]/(x₀ - Bᵢh, hx₁x₂x₃ + t)`,

with coordinate `4` the ORIGINAL parameter `t` and coordinate `5` the incidence slope `h`.
These are exactly the relations of the old chart-1 incidence family, with `B₀` replaced by the
sparse section `Bᵢ` of chart `i.succ`; for `i = 0` the definitions below agree with the old ones.

This is an incidence modification. No blowup, strict-transform, resolution, smoothness or
normality claim is made.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- The sparse section of smooth chart `i` evaluated in any complex algebra. -/
def opIncSparse (i : Fin 10) {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin 4 → R) : R :=
  eval₂ (algebraMap ℂ R) x (originalPencilSmoothSparsePolynomial i)

theorem opIncSparse_zero {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin 4 → R) :
    opIncSparse 0 x = bZeroIncidenceSparse x := rfl

theorem opIncSparse_ringHom (i : Fin 10) {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S]
    [Algebra ℂ S] (φ : R →+* S) (hφ : φ.comp (algebraMap ℂ R) = algebraMap ℂ S)
    (x : Fin 4 → R) :
    φ (opIncSparse i x) = opIncSparse i (fun k => φ (x k)) := by
  unfold opIncSparse
  rw [MvPolynomial.eval₂_comp_left, hφ]
  rfl

theorem opIncSparse_map (i : Fin 10) {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S]
    [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (x : Fin 4 → R) :
    φ (opIncSparse i x) = opIncSparse i (fun k => φ (x k)) :=
  opIncSparse_ringHom i φ.toRingHom (by ext c; simp) x

def opIncAmbientSparse (i : Fin 10) : BZeroIncidenceAmbient :=
  opIncSparse i bZeroIncidenceAmbientCoordinates

/-- Coordinates 4 and 5 are the ORIGINAL parameter `t` and the incidence slope `h`. -/
def opIncRelations (i : Fin 10) (side : BZeroIncidenceSide) :
    Fin 2 → BZeroIncidenceAmbient :=
  match side with
  | .x0 => ![opIncAmbientSparse i - X 0 * X 5, X 1 * X 2 * X 3 + X 4 * X 5]
  | .sparse => ![X 0 - opIncAmbientSparse i * X 5, X 5 * X 1 * X 2 * X 3 + X 4]

def opIncIdeal (i : Fin 10) (side : BZeroIncidenceSide) : Ideal BZeroIncidenceAmbient :=
  Ideal.span (Set.range (opIncRelations i side))

abbrev OpIncChartRing (i : Fin 10) (side : BZeroIncidenceSide) :=
  BZeroIncidenceAmbient ⧸ opIncIdeal i side

theorem opIncChartRing_zero (side : BZeroIncidenceSide) :
    OpIncChartRing 0 side = BZeroIncidenceChartRing side := rfl

def opIncChartCoordinates (i : Fin 10) (side : BZeroIncidenceSide) :
    Fin 4 → OpIncChartRing i side :=
  fun k => Ideal.Quotient.mk _ (bZeroIncidenceAmbientCoordinates k)

def opIncChartParameter (i : Fin 10) (side : BZeroIncidenceSide) : OpIncChartRing i side :=
  Ideal.Quotient.mk _ (X 4)

def opIncChartSlope (i : Fin 10) (side : BZeroIncidenceSide) : OpIncChartRing i side :=
  Ideal.Quotient.mk _ (X 5)

theorem opIncRelation_vanish (i : Fin 10) (side : BZeroIncidenceSide) (k : Fin 2) :
    (Ideal.Quotient.mk _ (opIncRelations i side k) : OpIncChartRing i side) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))

theorem opIncChart_sparse (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncSparse i (opIncChartCoordinates i side) =
      (Ideal.Quotient.mk _ (opIncAmbientSparse i) : OpIncChartRing i side) :=
  (opIncSparse_map i (Ideal.Quotient.mkₐ ℂ (opIncIdeal i side))
    bZeroIncidenceAmbientCoordinates).symm

theorem opIncX0Chart_relations (i : Fin 10) :
    opIncSparse i (opIncChartCoordinates i .x0) -
        opIncChartCoordinates i .x0 0 * opIncChartSlope i .x0 = 0 ∧
      opIncChartCoordinates i .x0 1 * opIncChartCoordinates i .x0 2 *
        opIncChartCoordinates i .x0 3 + opIncChartParameter i .x0 * opIncChartSlope i .x0 = 0 := by
  constructor
  · rw [opIncChart_sparse]
    simpa [opIncRelations, opIncChartCoordinates, opIncChartSlope,
      bZeroIncidenceAmbientCoordinates, map_sub, map_mul] using opIncRelation_vanish i .x0 0
  · simpa [opIncRelations, opIncChartCoordinates, opIncChartParameter, opIncChartSlope,
      bZeroIncidenceAmbientCoordinates, map_add, map_mul] using opIncRelation_vanish i .x0 1

theorem opIncSparseChart_relations (i : Fin 10) :
    opIncChartCoordinates i .sparse 0 -
        opIncSparse i (opIncChartCoordinates i .sparse) * opIncChartSlope i .sparse = 0 ∧
      opIncChartSlope i .sparse * opIncChartCoordinates i .sparse 1 *
        opIncChartCoordinates i .sparse 2 * opIncChartCoordinates i .sparse 3 +
          opIncChartParameter i .sparse = 0 := by
  constructor
  · rw [opIncChart_sparse]
    simpa [opIncRelations, opIncChartCoordinates, opIncChartSlope,
      bZeroIncidenceAmbientCoordinates, map_sub, map_mul] using opIncRelation_vanish i .sparse 0
  · simpa [opIncRelations, opIncChartCoordinates, opIncChartParameter, opIncChartSlope,
      bZeroIncidenceAmbientCoordinates, map_add, map_mul] using opIncRelation_vanish i .sparse 1

/-- Both incidence presentations imply the LITERAL original equation (no division). -/
theorem opIncX0_equation {R : Type*} [CommRing R] (x : Fin 4 → R) (b t h : R)
    (h0 : b - x 0 * h = 0) (h1 : x 1 * x 2 * x 3 + t * h = 0) :
    x 0 * x 1 * x 2 * x 3 + t * b = 0 := by
  linear_combination t * h0 + x 0 * h1

theorem opIncB_equation {R : Type*} [CommRing R] (x : Fin 4 → R) (b t h : R)
    (h0 : x 0 - b * h = 0) (h1 : h * x 1 * x 2 * x 3 + t = 0) :
    x 0 * x 1 * x 2 * x 3 + t * b = 0 := by
  linear_combination (x 1 * x 2 * x 3) * h0 + b * h1

theorem opIncChart_equation (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncChartCoordinates i side 0 * opIncChartCoordinates i side 1 *
      opIncChartCoordinates i side 2 * opIncChartCoordinates i side 3 +
        opIncChartParameter i side * opIncSparse i (opIncChartCoordinates i side) = 0 :=
  match side with
  | .x0 => opIncX0_equation _ _ _ _ (opIncX0Chart_relations i).1 (opIncX0Chart_relations i).2
  | .sparse => opIncB_equation _ _ _ _ (opIncSparseChart_relations i).1
      (opIncSparseChart_relations i).2

/-- Universal map out of the literal smooth original chart. -/
def opIncPencilHom (i : Fin 10) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R) (heq : x 0 * x 1 * x 2 * x 3 + t * opIncSparse i x = 0) :
    OriginalPencilSmoothChartAlgebra i →+* R :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (algebraMap ℂ R) x) t) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      have hf : Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap ℂ R) x) t
          (rawAffinePencilPolynomial (∏ k : Fin 4, MvPolynomial.X k)
            (originalPencilSmoothSparsePolynomial i)) = 0 := by
        have heq' := heq
        rw [mul_comm t (opIncSparse i x)] at heq'
        simpa [rawAffinePencilPolynomial, Fin.prod_univ_four, opIncSparse] using heq'
      rw [hf, mul_zero])

theorem opIncPencilHom_parameter (i : Fin 10) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R) (heq : x 0 * x 1 * x 2 * x 3 + t * opIncSparse i x = 0) :
    opIncPencilHom i x t heq (Ideal.Quotient.mk _ Polynomial.X) = t := by
  simp [opIncPencilHom]

theorem opIncPencilHom_coefficient (i : Fin 10) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R) (heq : x 0 * x 1 * x 2 * x 3 + t * opIncSparse i x = 0)
    (f : MvPolynomial (Fin 4) ℂ) :
    opIncPencilHom i x t heq (Ideal.Quotient.mk _ (Polynomial.C f)) =
      MvPolynomial.eval₂ (algebraMap ℂ R) x f := by
  simp [opIncPencilHom]

/-- Two ring maps out of the smooth chart agreeing on coordinates, `t` and constants agree. -/
theorem opIncSmoothChart_hom_ext (i : Fin 10) {R : Type} [CommRing R]
    (φ ψ : OriginalPencilSmoothChartAlgebra i →+* R)
    (hc : ∀ c : ℂ, φ (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.C c))) =
      ψ (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.C c))))
    (hx : ∀ k : Fin 4, φ (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.X k))) =
      ψ (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.X k))))
    (ht : φ (Ideal.Quotient.mk _ Polynomial.X) = ψ (Ideal.Quotient.mk _ Polynomial.X)) :
    φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro f
    have := MvPolynomial.ringHom_ext (f := (φ.comp (Ideal.Quotient.mk _)).comp Polynomial.C)
      (g := (ψ.comp (Ideal.Quotient.mk _)).comp Polynomial.C) hc hx
    exact RingHom.congr_fun this f
  · exact ht

def opIncChartPencilHom (i : Fin 10) (side : BZeroIncidenceSide) :
    OriginalPencilSmoothChartAlgebra i →+* OpIncChartRing i side :=
  opIncPencilHom i (opIncChartCoordinates i side) (opIncChartParameter i side)
    (opIncChart_equation i side)

theorem opIncChartPencilHom_parameter (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncChartPencilHom i side (Ideal.Quotient.mk _ Polynomial.X) = opIncChartParameter i side :=
  opIncPencilHom_parameter i _ _ _

theorem opIncChartPencilHom_coefficient (i : Fin 10) (side : BZeroIncidenceSide)
    (f : MvPolynomial (Fin 4) ℂ) :
    opIncChartPencilHom i side (Ideal.Quotient.mk _ (Polynomial.C f)) =
      MvPolynomial.eval₂ (algebraMap ℂ (OpIncChartRing i side)) (opIncChartCoordinates i side) f :=
  opIncPencilHom_coefficient i _ _ _ f

theorem opIncChartPencilHom_X (i : Fin 10) (side : BZeroIncidenceSide) (k : Fin 4) :
    opIncChartPencilHom i side (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.X k))) =
      opIncChartCoordinates i side k := by
  rw [opIncChartPencilHom_coefficient, MvPolynomial.eval₂_X]

theorem opIncChartPencilHom_complex (i : Fin 10) (side : BZeroIncidenceSide) (c : ℂ) :
    opIncChartPencilHom i side (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.C c))) =
      algebraMap ℂ (OpIncChartRing i side) c := by
  rw [opIncChartPencilHom_coefficient, MvPolynomial.eval₂_C]

def opIncChartToOriginalHom (i : Fin 10) (side : BZeroIncidenceSide) :
    OriginalPencilChartAlgebra i.succ →+* OpIncChartRing i side :=
  (opIncChartPencilHom i side).comp (originalPencilSmoothChartEquiv i).toRingHom

theorem opIncChartToOriginalHom_over_complex_parameter (i : Fin 10)
    (side : BZeroIncidenceSide) :
    (opIncChartToOriginalHom i side).comp (originalPencilChartToParameterHom i.succ) =
      polynomialParameterValueHom (algebraMap ℂ (OpIncChartRing i side))
        (opIncChartParameter i side) := by
  rw [opIncChartToOriginalHom, RingHom.comp_assoc,
    originalPencilSmoothChartEquiv_over_complex_parameter]
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilSmoothToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [opIncChartPencilHom_coefficient]
    simp [polynomialParameterValueHom]
  · simp only [RingHom.comp_apply, originalPencilSmoothToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [opIncChartPencilHom_parameter]
    simp [polynomialParameterValueHom]

theorem opIncChartToOriginalHom_parameter (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncChartToOriginalHom i side (originalPencilChartParameter i.succ) =
      opIncChartParameter i side := by
  have h := RingHom.congr_fun (opIncChartToOriginalHom_over_complex_parameter i side)
    Polynomial.X
  simpa [originalPencilChartToParameterHom, polynomialParameterValueHom,
    originalPencilChartParameter] using h

abbrev OpIncChartScheme (i : Fin 10) (side : BZeroIncidenceSide) :=
  Spec (CommRingCat.of (OpIncChartRing i side))

def opIncChartToOriginalScheme (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncChartScheme i side ⟶ OriginalPencilSchemeChart i.succ :=
  Spec.map (CommRingCat.ofHom (opIncChartToOriginalHom i side))

def opIncChartToGlobal (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncChartScheme i side ⟶ OriginalPencilGlobalFamily :=
  opIncChartToOriginalScheme i side ≫ originalPencilGlobalFamilyChart i.succ

theorem opIncChartToGlobal_over_complex_parameter (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncChartToGlobal i side ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom
        (polynomialParameterValueHom (algebraMap ℂ (OpIncChartRing i side))
          (opIncChartParameter i side))) := by
  rw [opIncChartToGlobal, Category.assoc,
    originalPencilGlobalFamilyChart_over_complex_parameter]
  change Spec.map (CommRingCat.ofHom (opIncChartToOriginalHom i side)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilChartToParameterHom i.succ)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact opIncChartToOriginalHom_over_complex_parameter i side

/-! ## The reciprocal-slope overlaps -/

abbrev OpIncOverlapRing (i : Fin 10) (side : BZeroIncidenceSide) :=
  Localization.Away (opIncChartSlope i side)

def opIncOverlapMap (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncChartRing i side →+* OpIncOverlapRing i side :=
  algebraMap _ _

def opIncOverlapCoordinates (i : Fin 10) (side : BZeroIncidenceSide) :
    Fin 4 → OpIncOverlapRing i side :=
  fun k => opIncOverlapMap i side (opIncChartCoordinates i side k)

def opIncOverlapParameter (i : Fin 10) (side : BZeroIncidenceSide) : OpIncOverlapRing i side :=
  opIncOverlapMap i side (opIncChartParameter i side)

def opIncOverlapSlope (i : Fin 10) (side : BZeroIncidenceSide) : OpIncOverlapRing i side :=
  opIncOverlapMap i side (opIncChartSlope i side)

def opIncOverlapInverse (i : Fin 10) (side : BZeroIncidenceSide) : OpIncOverlapRing i side :=
  IsLocalization.Away.invSelf (opIncChartSlope i side)

theorem opIncOverlap_inverse (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncOverlapSlope i side * opIncOverlapInverse i side = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem opIncOverlap_inverse_isUnit (i : Fin 10) (side : BZeroIncidenceSide) :
    IsUnit (opIncOverlapInverse i side) := by
  have h := opIncOverlap_inverse i side
  exact isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one)

theorem opIncOverlap_sparse (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncSparse i (opIncOverlapCoordinates i side) =
      opIncOverlapMap i side (opIncSparse i (opIncChartCoordinates i side)) :=
  (opIncSparse_map i (IsScalarTower.toAlgHom ℂ (OpIncChartRing i side)
    (OpIncOverlapRing i side)) _).symm

def opIncAmbientTransition (i : Fin 10) (side : BZeroIncidenceSide) :
    BZeroIncidenceAmbient →+* OpIncOverlapRing i side :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (OpIncOverlapRing i side))
    ![opIncOverlapCoordinates i side 0, opIncOverlapCoordinates i side 1,
      opIncOverlapCoordinates i side 2, opIncOverlapCoordinates i side 3,
      opIncOverlapParameter i side, opIncOverlapInverse i side]

theorem opIncAmbientTransition_coordinate (i : Fin 10) (side : BZeroIncidenceSide) (k : Fin 4) :
    opIncAmbientTransition i side (bZeroIncidenceAmbientCoordinates k) =
      opIncOverlapCoordinates i side k := by
  fin_cases k <;> simp [opIncAmbientTransition, bZeroIncidenceAmbientCoordinates]

theorem opIncAmbientTransition_parameter (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncAmbientTransition i side (MvPolynomial.X 4) = opIncOverlapParameter i side := by
  simp [opIncAmbientTransition]

theorem opIncAmbientTransition_slope (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncAmbientTransition i side (MvPolynomial.X 5) = opIncOverlapInverse i side := by
  simp [opIncAmbientTransition]

theorem opIncAmbientTransition_sparse (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncAmbientTransition i side (opIncAmbientSparse i) =
      opIncSparse i (opIncOverlapCoordinates i side) := by
  rw [opIncAmbientSparse, opIncSparse_ringHom i (opIncAmbientTransition i side)]
  · congr 1
    funext k
    exact opIncAmbientTransition_coordinate i side k
  · ext c
    simp [opIncAmbientTransition]

theorem opIncAmbientTransition_relations (i : Fin 10) (side : BZeroIncidenceSide) :
    ∀ k : Fin 2, opIncAmbientTransition i side
      (opIncRelations i (bZeroIncidenceOpposite side) k) = 0 := by
  have hi := opIncOverlap_inverse i side
  cases side
  · have hB := congrArg (opIncOverlapMap i .x0) (opIncX0Chart_relations i).1
    have hP := congrArg (opIncOverlapMap i .x0) (opIncX0Chart_relations i).2
    simp only [map_sub, map_mul, map_add, map_zero] at hB hP
    rw [← opIncOverlap_sparse] at hB
    change opIncSparse i (opIncOverlapCoordinates i .x0) -
      opIncOverlapCoordinates i .x0 0 * opIncOverlapSlope i .x0 = 0 at hB
    change opIncOverlapCoordinates i .x0 1 * opIncOverlapCoordinates i .x0 2 *
      opIncOverlapCoordinates i .x0 3 + opIncOverlapParameter i .x0 * opIncOverlapSlope i .x0 = 0
      at hP
    intro k
    fin_cases k
    · change opIncAmbientTransition i .x0
        (bZeroIncidenceAmbientCoordinates 0 - opIncAmbientSparse i * X 5) = 0
      simp only [map_sub, map_mul, opIncAmbientTransition_coordinate,
        opIncAmbientTransition_sparse, opIncAmbientTransition_slope]
      linear_combination -opIncOverlapInverse i .x0 * hB -
        opIncOverlapCoordinates i .x0 0 * hi
    · change opIncAmbientTransition i .x0
        (X 5 * bZeroIncidenceAmbientCoordinates 1 * bZeroIncidenceAmbientCoordinates 2 *
          bZeroIncidenceAmbientCoordinates 3 + X 4) = 0
      simp only [map_add, map_mul, opIncAmbientTransition_coordinate,
        opIncAmbientTransition_slope, opIncAmbientTransition_parameter]
      linear_combination opIncOverlapInverse i .x0 * hP - opIncOverlapParameter i .x0 * hi
  · have hB := congrArg (opIncOverlapMap i .sparse) (opIncSparseChart_relations i).1
    have hP := congrArg (opIncOverlapMap i .sparse) (opIncSparseChart_relations i).2
    simp only [map_sub, map_mul, map_add, map_zero] at hB hP
    rw [← opIncOverlap_sparse] at hB
    change opIncOverlapCoordinates i .sparse 0 -
      opIncSparse i (opIncOverlapCoordinates i .sparse) * opIncOverlapSlope i .sparse = 0 at hB
    change opIncOverlapSlope i .sparse * opIncOverlapCoordinates i .sparse 1 *
      opIncOverlapCoordinates i .sparse 2 * opIncOverlapCoordinates i .sparse 3 +
        opIncOverlapParameter i .sparse = 0 at hP
    intro k
    fin_cases k
    · change opIncAmbientTransition i .sparse
        (opIncAmbientSparse i - bZeroIncidenceAmbientCoordinates 0 * X 5) = 0
      simp only [map_sub, map_mul, opIncAmbientTransition_sparse,
        opIncAmbientTransition_coordinate, opIncAmbientTransition_slope]
      linear_combination -opIncOverlapInverse i .sparse * hB -
        opIncSparse i (opIncOverlapCoordinates i .sparse) * hi
    · change opIncAmbientTransition i .sparse
        (bZeroIncidenceAmbientCoordinates 1 * bZeroIncidenceAmbientCoordinates 2 *
          bZeroIncidenceAmbientCoordinates 3 + X 4 * X 5) = 0
      simp only [map_add, map_mul, opIncAmbientTransition_coordinate,
        opIncAmbientTransition_parameter, opIncAmbientTransition_slope]
      linear_combination opIncOverlapInverse i .sparse * hP -
        (opIncOverlapCoordinates i .sparse 1 * opIncOverlapCoordinates i .sparse 2 *
          opIncOverlapCoordinates i .sparse 3) * hi

def opIncOppositeChartHom (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncChartRing i (bZeroIncidenceOpposite side) →+* OpIncOverlapRing i side :=
  Ideal.Quotient.lift _ (opIncAmbientTransition i side) (by
    change opIncIdeal i (bZeroIncidenceOpposite side) ≤
      RingHom.ker (opIncAmbientTransition i side)
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact opIncAmbientTransition_relations i side k)

theorem opIncOppositeChartHom_slope (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncOppositeChartHom i side (opIncChartSlope i (bZeroIncidenceOpposite side)) =
      opIncOverlapInverse i side := by
  exact opIncAmbientTransition_slope i side

def opIncOverlapTransition (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncOverlapRing i (bZeroIncidenceOpposite side) →+* OpIncOverlapRing i side :=
  IsLocalization.Away.lift (opIncChartSlope i (bZeroIncidenceOpposite side))
    (g := opIncOppositeChartHom i side) (by
      rw [opIncOppositeChartHom_slope]
      exact opIncOverlap_inverse_isUnit i side)

theorem opIncOverlapTransition_algebraMap (i : Fin 10) (side : BZeroIncidenceSide)
    (q : OpIncChartRing i (bZeroIncidenceOpposite side)) :
    opIncOverlapTransition i side
      (algebraMap _ (OpIncOverlapRing i (bZeroIncidenceOpposite side)) q) =
        opIncOppositeChartHom i side q :=
  IsLocalization.Away.lift_eq _ _ _

theorem opIncOverlapTransition_coordinate (i : Fin 10) (side : BZeroIncidenceSide) (k : Fin 4) :
    opIncOverlapTransition i side (opIncOverlapCoordinates i (bZeroIncidenceOpposite side) k) =
      opIncOverlapCoordinates i side k := by
  rw [opIncOverlapCoordinates, opIncOverlapMap, opIncOverlapTransition_algebraMap]
  simp [opIncOppositeChartHom, opIncChartCoordinates, opIncAmbientTransition_coordinate]

theorem opIncOverlapTransition_parameter (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncOverlapTransition i side (opIncOverlapParameter i (bZeroIncidenceOpposite side)) =
      opIncOverlapParameter i side := by
  rw [opIncOverlapParameter, opIncOverlapMap, opIncOverlapTransition_algebraMap]
  simp [opIncOppositeChartHom, opIncChartParameter, opIncAmbientTransition_parameter]

theorem opIncOverlapTransition_slope (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncOverlapTransition i side (opIncOverlapSlope i (bZeroIncidenceOpposite side)) =
      opIncOverlapInverse i side := by
  rw [opIncOverlapSlope, opIncOverlapMap, opIncOverlapTransition_algebraMap]
  exact opIncOppositeChartHom_slope i side

theorem opIncOverlapTransition_inverse (i : Fin 10) (side : BZeroIncidenceSide) :
    opIncOverlapTransition i side (opIncOverlapInverse i (bZeroIncidenceOpposite side)) =
      opIncOverlapSlope i side := by
  have h := congrArg (opIncOverlapTransition i side)
    (opIncOverlap_inverse i (bZeroIncidenceOpposite side))
  rw [map_mul, map_one, opIncOverlapTransition_slope] at h
  have hi := opIncOverlap_inverse i side
  linear_combination opIncOverlapSlope i side * h -
    opIncOverlapTransition i side (opIncOverlapInverse i (bZeroIncidenceOpposite side)) * hi

theorem opIncOverlapTransition_complex (i : Fin 10) (side : BZeroIncidenceSide) (c : ℂ) :
    opIncOverlapTransition i side
      (algebraMap ℂ (OpIncOverlapRing i (bZeroIncidenceOpposite side)) c) =
        algebraMap ℂ (OpIncOverlapRing i side) c := by
  change opIncOverlapTransition i side
    (algebraMap (OpIncChartRing i (bZeroIncidenceOpposite side))
      (OpIncOverlapRing i (bZeroIncidenceOpposite side))
      (Ideal.Quotient.mk (opIncIdeal i (bZeroIncidenceOpposite side))
        (MvPolynomial.C c))) = _
  rw [opIncOverlapTransition_algebraMap]
  simp [opIncOppositeChartHom, opIncAmbientTransition]

/-- Ring maps out of an overlap ring agreeing on the six generators agree. -/
theorem opIncOverlap_hom_ext (i : Fin 10) (side : BZeroIncidenceSide) {R : Type*} [CommRing R]
    (φ ψ : OpIncOverlapRing i side →+* R)
    (hc : ∀ c : ℂ, φ (algebraMap ℂ _ c) = ψ (algebraMap ℂ _ c))
    (hx : ∀ k : Fin 4, φ (opIncOverlapCoordinates i side k) =
      ψ (opIncOverlapCoordinates i side k))
    (ht : φ (opIncOverlapParameter i side) = ψ (opIncOverlapParameter i side))
    (hh : φ (opIncOverlapSlope i side) = ψ (opIncOverlapSlope i side)) : φ = ψ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (opIncChartSlope i side))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    exact hc c
  · intro k
    fin_cases k
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact hx 3
    · exact ht
    · exact hh

theorem opIncOverlapTransition_x0_sparse (i : Fin 10) :
    (opIncOverlapTransition i .x0).comp (opIncOverlapTransition i .sparse) = RingHom.id _ := by
  apply opIncOverlap_hom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_complex, opIncOverlapTransition_complex]
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_coordinate, opIncOverlapTransition_coordinate]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_parameter, opIncOverlapTransition_parameter]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_slope, opIncOverlapTransition_inverse]

theorem opIncOverlapTransition_sparse_x0 (i : Fin 10) :
    (opIncOverlapTransition i .sparse).comp (opIncOverlapTransition i .x0) = RingHom.id _ := by
  apply opIncOverlap_hom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_complex, opIncOverlapTransition_complex]
  · intro k
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_coordinate, opIncOverlapTransition_coordinate]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_parameter, opIncOverlapTransition_parameter]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [opIncOverlapTransition_slope, opIncOverlapTransition_inverse]

/-- Reciprocal slope transition on the two actual principal overlaps. -/
def opIncOverlapEquiv (i : Fin 10) :
    OpIncOverlapRing i .sparse ≃+* OpIncOverlapRing i .x0 :=
  RingEquiv.ofRingHom (opIncOverlapTransition i .x0) (opIncOverlapTransition i .sparse)
    (opIncOverlapTransition_x0_sparse i) (opIncOverlapTransition_sparse_x0 i)

/-- The transition is a map over the original chart. -/
theorem opIncOverlapTransition_over_original (i : Fin 10) (side : BZeroIncidenceSide) :
    (opIncOverlapTransition i side).comp
        ((opIncOverlapMap i (bZeroIncidenceOpposite side)).comp
          (opIncChartToOriginalHom i (bZeroIncidenceOpposite side))) =
      (opIncOverlapMap i side).comp (opIncChartToOriginalHom i side) := by
  have key : (opIncOverlapTransition i side).comp
        ((opIncOverlapMap i (bZeroIncidenceOpposite side)).comp
          (opIncChartPencilHom i (bZeroIncidenceOpposite side))) =
      (opIncOverlapMap i side).comp (opIncChartPencilHom i side) := by
    apply opIncSmoothChart_hom_ext
    · intro c
      simp only [RingHom.comp_apply, opIncChartPencilHom_complex]
      change opIncOverlapTransition i side
        (algebraMap _ (OpIncOverlapRing i _) (algebraMap ℂ _ c)) = _
      rw [← IsScalarTower.algebraMap_apply, opIncOverlapTransition_complex]
      exact IsScalarTower.algebraMap_apply ℂ _ _ c
    · intro k
      simp only [RingHom.comp_apply, opIncChartPencilHom_X]
      exact opIncOverlapTransition_coordinate i side k
    · simp only [RingHom.comp_apply, opIncChartPencilHom_parameter]
      exact opIncOverlapTransition_parameter i side
  have h := congrArg (fun f => f.comp (originalPencilSmoothChartEquiv i).toRingHom) key
  simpa only [opIncChartToOriginalHom, RingHom.comp_assoc] using h

/-! ## The glued first incidence modification -/

abbrev OpIncOverlapScheme (i : Fin 10) (side : BZeroIncidenceSide) :=
  Spec (CommRingCat.of (OpIncOverlapRing i side))

def opIncOverlapInclusion (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncOverlapScheme i side ⟶ OpIncChartScheme i side :=
  Spec.map (CommRingCat.ofHom (opIncOverlapMap i side))

instance opIncOverlapInclusion_isOpenImmersion (i : Fin 10) (side : BZeroIncidenceSide) :
    IsOpenImmersion (opIncOverlapInclusion i side) := by
  unfold opIncOverlapInclusion opIncOverlapMap
  infer_instance

def opIncOverlapSchemeTransition (i : Fin 10) (side : BZeroIncidenceSide) :
    OpIncOverlapScheme i side ⟶ OpIncOverlapScheme i (bZeroIncidenceOpposite side) :=
  Spec.map (CommRingCat.ofHom (opIncOverlapTransition i side))

def opIncOverlapSchemeIso (i : Fin 10) :
    OpIncOverlapScheme i .x0 ≅ OpIncOverlapScheme i .sparse :=
  Scheme.Spec.mapIso (opIncOverlapEquiv i).toCommRingCatIso.op

def opIncGluingTransition (i : Fin 10) (a b : BZeroIncidenceSide) (hab : a ≠ b) :
    OpIncOverlapScheme i a ⟶ OpIncOverlapScheme i b := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact (opIncOverlapSchemeIso i).hom
  · exact (opIncOverlapSchemeIso i).inv
  · exact (hab rfl).elim

theorem opIncGluingTransition_inverse (i : Fin 10) (a b : BZeroIncidenceSide) (hab : a ≠ b) :
    opIncGluingTransition i a b hab ≫ opIncGluingTransition i b a hab.symm = 𝟙 _ := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact (opIncOverlapSchemeIso i).hom_inv_id
  · exact (opIncOverlapSchemeIso i).inv_hom_id
  · exact (hab rfl).elim

def opIncCategoryGlueData' (i : Fin 10) : CategoryTheory.GlueData' Scheme.{0} where
  J := BZeroIncidenceSide
  U := OpIncChartScheme i
  V a _ _ := OpIncOverlapScheme i a
  f a _ _ := opIncOverlapInclusion i a
  f_mono _ _ _ := inferInstance
  f_hasPullback _ _ _ _ _ := inferInstance
  t := opIncGluingTransition i
  t' a b c hab hac hbc := (bZeroIncidence_no_three_distinct a b c hab hac hbc).elim
  t_fac a b c hab hac hbc := (bZeroIncidence_no_three_distinct a b c hab hac hbc).elim
  t_inv := opIncGluingTransition_inverse i
  cocycle a b c hab hac hbc := (bZeroIncidence_no_three_distinct a b c hab hac hbc).elim

def opIncGlueData (i : Fin 10) : Scheme.GlueData where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (opIncCategoryGlueData' i)
  f_open a b := by
    classical
    change IsOpenImmersion ((opIncCategoryGlueData' i).f' a b)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs with h
    · subst b
      infer_instance
    · haveI : IsOpenImmersion ((opIncCategoryGlueData' i).f a b h) :=
        opIncOverlapInclusion_isOpenImmersion i a
      exact IsOpenImmersion.comp _ _

/-- **The glued first incidence modification of smooth original chart `i.succ`.** -/
abbrev OpIncGluedFamily (i : Fin 10) : Scheme := (opIncGlueData i).glued

theorem opIncGlueData_compatible (i : Fin 10) {S : Scheme.{0}}
    (g : ∀ side, OpIncChartScheme i side ⟶ S)
    (h : ∀ side, opIncOverlapInclusion i side ≫ g side =
      opIncOverlapSchemeTransition i side ≫
        opIncOverlapInclusion i (bZeroIncidenceOpposite side) ≫
          g (bZeroIncidenceOpposite side)) (a b : BZeroIncidenceSide) :
    (opIncGlueData i).f a b ≫ g a = ((opIncGlueData i).t a b ≫ (opIncGlueData i).f b a) ≫ g b := by
  apply glueData'_ofGlueData'_compatible (opIncCategoryGlueData' i) g
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact h .x0
  · exact h .sparse
  · exact (hab rfl).elim

/-- Chart maps to an affine scheme `Spec R` given by ring maps compatible with the transition. -/
theorem opIncGlueData_compatible_spec (i : Fin 10) {R : Type} [CommRing R]
    (g : ∀ side, R →+* OpIncChartRing i side)
    (h : ∀ side, (opIncOverlapTransition i side).comp
        ((opIncOverlapMap i (bZeroIncidenceOpposite side)).comp
          (g (bZeroIncidenceOpposite side))) = (opIncOverlapMap i side).comp (g side))
    (a b : BZeroIncidenceSide) :
    (opIncGlueData i).f a b ≫ Spec.map (CommRingCat.ofHom (g a)) =
      ((opIncGlueData i).t a b ≫ (opIncGlueData i).f b a) ≫
        Spec.map (CommRingCat.ofHom (g b)) := by
  apply opIncGlueData_compatible i (fun side => Spec.map (CommRingCat.ofHom (g side)))
  intro side
  unfold opIncOverlapInclusion opIncOverlapSchemeTransition
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (h side).symm

/-- The structure map to the literal ORIGINAL chart `i.succ`. -/
def opIncGluedToChart (i : Fin 10) :
    OpIncGluedFamily i ⟶ OriginalPencilSchemeChart i.succ :=
  glueCompatibleMorphisms (opIncGlueData i) (opIncChartToOriginalScheme i)
    (opIncGlueData_compatible_spec i (opIncChartToOriginalHom i)
      (opIncOverlapTransition_over_original i))

@[reassoc]
theorem opIncGluedToChart_chart (i : Fin 10) (side : BZeroIncidenceSide) :
    (opIncGlueData i).ι side ≫ opIncGluedToChart i = opIncChartToOriginalScheme i side :=
  ι_glueCompatibleMorphisms (opIncGlueData i) (opIncChartToOriginalScheme i) _ side

/-- The morphism to the fixed `OriginalPencilGlobalFamily`. -/
def opIncGluedToGlobal (i : Fin 10) : OpIncGluedFamily i ⟶ OriginalPencilGlobalFamily :=
  opIncGluedToChart i ≫ originalPencilGlobalFamilyChart i.succ

@[reassoc]
theorem opIncGluedToGlobal_chart (i : Fin 10) (side : BZeroIncidenceSide) :
    (opIncGlueData i).ι side ≫ opIncGluedToGlobal i = opIncChartToGlobal i side := by
  rw [opIncGluedToGlobal, opIncGluedToChart_chart_assoc]
  rfl

/-- The ORIGINAL parameter `t` on the glued incidence family. -/
def opIncGluedParameter (i : Fin 10) :
    OpIncGluedFamily i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  opIncGluedToGlobal i ≫ originalPencilGlobalFamilyParameter

theorem opIncGluedParameter_chart (i : Fin 10) (side : BZeroIncidenceSide) :
    (opIncGlueData i).ι side ≫ opIncGluedParameter i =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (opIncChartParameter i side))) := by
  rw [opIncGluedParameter, opIncGluedToGlobal_chart_assoc]
  exact opIncChartToGlobal_over_complex_parameter i side

theorem opIncGlued_chart_cover (i : Fin 10) (x : OpIncGluedFamily i) :
    ∃ side y, (opIncGlueData i).ι side y = x :=
  (opIncGlueData i).ι_jointly_surjective x

theorem opIncGlued_chart_intersections (i : Fin 10) (a b : BZeroIncidenceSide) :
    CategoryTheory.IsPullback ((opIncGlueData i).f a b)
      ((opIncGlueData i).t a b ≫ (opIncGlueData i).f b a)
      ((opIncGlueData i).ι a) ((opIncGlueData i).ι b) :=
  CategoryTheory.IsPullback.of_isLimit ((opIncGlueData i).vPullbackConeIsLimit a b)

end
end E11Paper1
