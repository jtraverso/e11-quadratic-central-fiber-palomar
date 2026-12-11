module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The original toric pencil, given by its lattice data and affine equations. -/
namespace E11Palomar

noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial Topology
set_option synthInstance.maxHeartbeats 100000
open Scheme.IdealSheafData
open scoped BigOperators

abbrev Lattice := Fin 4 → ℤ

def ray : Fin 7 → Lattice
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![1, 1, 1, 2]
  | 4 => ![-1, -1, -1, -1]
  | 5 => ![-1, -1, 0, -1]
  | 6 => ![-1, 0, -1, -1]

def maximalCones : List (Fin 4 → Fin 7) :=
  [![0, 1, 2, 3],
   ![0, 1, 2, 4], ![1, 2, 4, 6], ![2, 4, 5, 6],
   ![0, 1, 3, 4], ![1, 3, 4, 6],
   ![0, 2, 3, 4], ![2, 3, 4, 5],
   ![1, 2, 3, 6], ![2, 3, 5, 6],
   ![3, 4, 5, 6]]

def cone (i : Fin 11) : Fin 4 → Fin 7 :=
  maximalCones[i.val]'(by exact i.isLt)

def support : Fin 6 → Lattice
  | 0 => ![-1, 0, 0, 0]
  | 1 => ![3, 0, 0, -2]
  | 2 => ![-1, 4, 0, -2]
  | 3 => ![-1, 0, 0, 2]
  | 4 => ![-1, 0, 4, -2]
  | 5 => ![3, -4, -4, 2]

def cartierVertex : Fin 11 → Fin 6 := ![0, 3, 3, 3, 4, 4, 2, 2, 5, 5, 1]

def cartierShift (i : Fin 11) : Lattice := -support (cartierVertex i)

def rayMatrix (i : Fin 11) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b => ray (cone i b) a

def chartMonoid (i : Fin 11) : AddSubmonoid Lattice where
  carrier := {m | ∀ j, 0 ≤ (rayMatrix i).transpose.mulVec m j}
  zero_mem' := by simp
  add_mem' := by
    intro m n hm hn j
    rw [Matrix.mulVec_add]
    exact add_nonneg (hm j) (hn j)

abbrev Coefficients (i : Fin 11) := AddMonoidAlgebra ℂ (chartMonoid i)

def centralSection (i : Fin 11) : Coefficients i :=
  AddMonoidAlgebra.single ⟨cartierShift i, by
    intro j
    fin_cases i <;> fin_cases j <;> decide⟩ 1

def sparseSection (i : Fin 11) : Coefficients i :=
  ∑ v : Fin 6, AddMonoidAlgebra.single ⟨support v + cartierShift i, by
    intro j
    fin_cases i <;> fin_cases v <;> fin_cases j <;> decide⟩ 1

def pencilEquation (i : Fin 11) : Polynomial (Coefficients i) :=
  C (centralSection i) + X * C (sparseSection i)

abbrev ChartRing (i : Fin 11) :=
  Polynomial (Coefficients i) ⧸ Ideal.span {pencilEquation i}

abbrev Chart (i : Fin 11) := Spec (CommRingCat.of (ChartRing i))

abbrev ParameterLine := Spec (CommRingCat.of (Polynomial ℂ))

def chartParameter (i : Fin 11) : Chart i ⟶ ParameterLine :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {pencilEquation i})).comp
    (Polynomial.mapRingHom (algebraMap ℂ (Coefficients i)))))

def coneRays (i : Fin 11) : Finset (Fin 7) := Finset.univ.image (cone i)

def commonRays (i j : Fin 11) : Finset (Fin 7) := coneRays i ∩ coneRays j

def pairing (v : Fin 7) : Lattice →+ ℤ where
  toFun m := m 0 * ray v 0 + m 1 * ray v 1 + m 2 * ray v 2 + m 3 * ray v 3
  map_zero' := by simp
  map_add' m n := by simp; ring

theorem pairing_matrix (i : Fin 11) (m : Lattice) (k : Fin 4) :
    pairing (cone i k) m = (rayMatrix i).transpose.mulVec m k := by
  simp [pairing, rayMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

def faceMonoid (rays : Finset (Fin 7)) : AddSubmonoid Lattice where
  carrier := {m | ∀ v ∈ rays, 0 ≤ pairing v m}
  zero_mem' := by simp
  add_mem' := by
    intro m n hm hn v hv
    rw [map_add]
    exact add_nonneg (hm v hv) (hn v hv)

def faceInclusion (i : Fin 11) (rays : Finset (Fin 7)) (h : rays ⊆ coneRays i) :
    chartMonoid i →+ faceMonoid rays where
  toFun m := ⟨m.val, fun v hv => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (h hv)
    rw [pairing_matrix]
    exact m.property k⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

abbrev FaceCoefficients (i j : Fin 11) := AddMonoidAlgebra ℂ (faceMonoid (commonRays i j))

def faceLeft (i j : Fin 11) : Coefficients i →+* FaceCoefficients i j :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (faceInclusion i (commonRays i j) Finset.inter_subset_left)

def faceRight (i j : Fin 11) : Coefficients j →+* FaceCoefficients i j :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (faceInclusion j (commonRays i j) Finset.inter_subset_right)

theorem faceLeft_single (i j : Fin 11) (m : chartMonoid i) (a : ℂ) :
    faceLeft i j (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (faceInclusion i (commonRays i j) Finset.inter_subset_left m) a :=
  AddMonoidAlgebra.mapDomain_single

theorem faceRight_single (i j : Fin 11) (m : chartMonoid j) (a : ℂ) :
    faceRight i j (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single (faceInclusion j (commonRays i j) Finset.inter_subset_right m) a :=
  AddMonoidAlgebra.mapDomain_single

abbrev OverlapRing (i j : Fin 11) :=
  Polynomial (FaceCoefficients i j) ⧸ Ideal.span {(pencilEquation i).map (faceLeft i j)}

abbrev Overlap (i j : Fin 11) := Spec (CommRingCat.of (OverlapRing i j))

def overlapLeftHom (i j : Fin 11) : ChartRing i →+* OverlapRing i j :=
  Ideal.Quotient.lift (Ideal.span {pencilEquation i})
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (faceLeft i j))) (by
      change Ideal.span {pencilEquation i} ≤ RingHom.ker
        ((Ideal.Quotient.mk (Ideal.span {(pencilEquation i).map (faceLeft i j)})).comp
          (Polynomial.mapRingHom (faceLeft i j)))
      apply Ideal.span_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst f
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

def overlapLeft (i j : Fin 11) : Overlap i j ⟶ Chart i :=
  Spec.map (CommRingCat.ofHom (overlapLeftHom i j))

theorem cartier_pairing (i : Fin 11) (v : Fin 7) (hv : v ∈ coneRays i) :
    pairing v (cartierShift i) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  rw [pairing_matrix]
  fin_cases i <;> fin_cases k <;> decide

def shiftDifference (i j : Fin 11) : faceMonoid (commonRays i j) :=
  ⟨cartierShift i - cartierShift j, fun v hv => by
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    rw [map_sub, cartier_pairing i v hi, cartier_pairing j v hj]
    norm_num⟩

def inverseShiftDifference (i j : Fin 11) : faceMonoid (commonRays i j) :=
  ⟨cartierShift j - cartierShift i, fun v hv => by
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    rw [map_sub, cartier_pairing i v hi, cartier_pairing j v hj]
    norm_num⟩

def transitionMonomial (i j : Fin 11) : (FaceCoefficients i j)ˣ where
  val := AddMonoidAlgebra.single (shiftDifference i j) 1
  inv := AddMonoidAlgebra.single (inverseShiftDifference i j) 1
  val_inv := by
    have h : shiftDifference i j + inverseShiftDifference i j = 0 := by
      apply Subtype.ext
      change (_ - _) + (_ - _) = 0
      abel_nf
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]
  inv_val := by
    have h : inverseShiftDifference i j + shiftDifference i j = 0 := by
      apply Subtype.ext
      change (_ - _) + (_ - _) = 0
      abel_nf
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]

theorem overlap_equation (i j : Fin 11) :
    (pencilEquation i).map (faceLeft i j) =
      C (transitionMonomial i j : FaceCoefficients i j) *
        (pencilEquation j).map (faceRight i j) := by
  have hA : faceLeft i j (centralSection i) =
      (transitionMonomial i j : FaceCoefficients i j) * faceRight i j (centralSection j) := by
    simp only [centralSection, transitionMonomial, faceLeft_single, faceRight_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    apply Subtype.ext
    change cartierShift i = (cartierShift i - cartierShift j) + cartierShift j
    exact (sub_add_cancel _ _).symm
  have hB : faceLeft i j (sparseSection i) =
      (transitionMonomial i j : FaceCoefficients i j) * faceRight i j (sparseSection j) := by
    simp only [sparseSection, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [transitionMonomial, faceLeft_single, faceRight_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    apply Subtype.ext
    change support v + cartierShift i =
      (cartierShift i - cartierShift j) + (support v + cartierShift j)
    abel_nf
  simp only [pencilEquation, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, hA, hB, map_mul]
  ring

def overlapRightHom (i j : Fin 11) : ChartRing j →+* OverlapRing i j :=
  Ideal.Quotient.lift (Ideal.span {pencilEquation j})
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (faceRight i j))) (by
      change Ideal.span {pencilEquation j} ≤ RingHom.ker
        ((Ideal.Quotient.mk (Ideal.span {(pencilEquation i).map (faceLeft i j)})).comp
          (Polynomial.mapRingHom (faceRight i j)))
      apply Ideal.span_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst f
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [overlap_equation,
        Ideal.span_singleton_mul_left_unit ((transitionMonomial i j).isUnit.map C)]
      exact Ideal.subset_span (Set.mem_singleton _))

def overlapRight (i j : Fin 11) : Overlap i j ⟶ Chart j :=
  Spec.map (CommRingCat.ofHom (overlapRightHom i j))

/-- The scheme obtained by gluing the eleven specified pencil charts along
the restrictions to their common faces. -/
structure Pencil where
  scheme : Scheme
  parameter : scheme ⟶ ParameterLine
  chart : (i : Fin 11) → Chart i ⟶ scheme
  openChart : ∀ i, IsOpenImmersion (chart i)
  stalkIso : ∀ i (p : Chart i), IsIso ((chart i).stalkMap p)
  cover : ∀ x : scheme, ∃ i y, chart i y = x
  overParameter : ∀ i, chart i ≫ parameter = chartParameter i
  overlap : ∀ i j, IsPullback (overlapLeft i j) (overlapRight i j) (chart i) (chart j)

def squareMap : ParameterLine ⟶ ParameterLine :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom C (X ^ 2)))

abbrev QuadraticFamily (Y : Pencil) := Limits.pullback Y.parameter squareMap

def quadraticParameter (Y : Pencil) : QuadraticFamily Y ⟶ ParameterLine :=
  Limits.pullback.snd _ _

def quadraticProjection (Y : Pencil) : QuadraticFamily Y ⟶ Y.scheme :=
  Limits.pullback.fst _ _

def zeroParameter : Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(X : Polynomial ℂ)}))
    ⟶ ParameterLine :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℂ)})))

abbrev ZeroFiber {S : Scheme} (parameter : S ⟶ ParameterLine) :=
  Limits.pullback parameter zeroParameter

/-- The actual inclusion of the parameter-zero pullback. -/
def fiberInclusion {S : Scheme} (parameter : S ⟶ ParameterLine) :
    ZeroFiber parameter ⟶ S :=
  Limits.pullback.fst parameter zeroParameter

/-- A regular system of parameters containing exactly the labeled local
equations through the selected prime. -/
structure StrictNormalCrossingsAt {A L : Type} [CommRing A]
    (active : Finset L) (equation : L → A) (p : Ideal A) [p.IsPrime] : Prop where
  regular : ((IsLocalRing.maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) =
    ringKrullDim (Localization.AtPrime p)
  unitAway : ∀ r ∈ active, equation r ∉ p →
    IsUnit (algebraMap A (Localization.AtPrime p) (equation r))
  parameters : ∃ (n : ℕ) (y : Fin n → Localization.AtPrime p),
    ((Nat.card {r // r ∈ active ∧ equation r ∈ p} + n : ℕ) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) ∧
    Ideal.span (Set.range (Sum.elim
      (fun r : {r // r ∈ active ∧ equation r ∈ p} =>
        algebraMap A (Localization.AtPrime p) (equation r)) y)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p)

def componentTrace {X : Scheme} {parameter : X ⟶ ParameterLine} {A : Type} [CommRing A]
    (d : A) (j : Spec (CommRingCat.of (A ⧸ Ideal.span {d})) ⟶ ZeroFiber parameter)
    (C : irreducibleComponents (ZeroFiber parameter)) : Ideal A :=
  (PrimeSpectrum.vanishingIdeal (j ⁻¹' (C : Set (ZeroFiber parameter)))).comap
    (Ideal.Quotient.mk (Ideal.span {d}))

/-- A chart of the actual pullback fiber with its global-to-local component
correspondence. -/
structure FiberChart {X : Scheme} (parameter : X ⟶ ParameterLine) where
  ring : Type
  [commRing : CommRing ring]
  labels : Type
  active : Finset labels
  equation : labels → ring
  ambient : Spec (CommRingCat.of ring) ⟶ X
  ambientOpen : IsOpenImmersion ambient
  fiber : Spec (CommRingCat.of (ring ⧸ Ideal.span {∏ r ∈ active, equation r})) ⟶ ZeroFiber parameter
  cartesian : IsPullback
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {∏ r ∈ active, equation r}))))
    fiber ambient (fiberInclusion parameter)
  snc : ∀ (p : Ideal ring) [p.IsPrime], StrictNormalCrossingsAt active equation p
  branch : ∀ y (C : irreducibleComponents (ZeroFiber parameter)), fiber y ∈ (C : Set (ZeroFiber parameter)) →
    ∃! r, r ∈ active ∧ componentTrace _ fiber C ∈ (Ideal.span {equation r}).minimalPrimes
  factor : ∀ y (r : labels), r ∈ active →
    equation r ∈ y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {∏ r ∈ active, equation r})) →
    ∃! C : irreducibleComponents (ZeroFiber parameter), fiber y ∈ (C : Set (ZeroFiber parameter)) ∧
      componentTrace _ fiber C ∈ (Ideal.span {equation r}).minimalPrimes
  localEquation : ∀ y (C : irreducibleComponents (ZeroFiber parameter)),
    fiber y ∈ (C : Set (ZeroFiber parameter)) →
    ∀ r ∈ active, componentTrace _ fiber C ∈ (Ideal.span {equation r}).minimalPrimes →
      let p := y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {∏ r ∈ active, equation r}))
      letI : p.IsPrime := y.isPrime.comap (Ideal.Quotient.mk (Ideal.span {∏ r ∈ active, equation r}))
      (componentTrace _ fiber C).map (algebraMap ring (Localization.AtPrime p)) =
        (Ideal.span {equation r}).map (algebraMap ring (Localization.AtPrime p))

attribute [instance] FiberChart.commRing

def componentIdeal {X : Scheme} {parameter : X ⟶ ParameterLine}
    [IsClosedImmersion (fiberInclusion parameter)]
    (C : irreducibleComponents (ZeroFiber parameter)) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨fiberInclusion parameter '' (C : Set (ZeroFiber parameter)),
      (fiberInclusion parameter).isClosedEmbedding.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ C.2)⟩

/-- Reducedness and strict normal crossings on the complete fiber atlas,
with the ideal sheaves of its genuine global components. -/
structure LiteralSNC {X : Scheme} (parameter : X ⟶ ParameterLine) where
  [closed : IsClosedImmersion (fiberInclusion parameter)]
  reduced : AlgebraicGeometry.IsReduced (ZeroFiber parameter)
  chart : (Fin 10 × Fin 15 ⊕ Fin 16) → FiberChart parameter
  cover : ∀ z : ZeroFiber parameter, ∃ a y, (chart a).fiber y = z
  componentIntersection : (fiberInclusion parameter).ker =
    ⨅ C : irreducibleComponents (ZeroFiber parameter), componentIdeal C
  componentRestriction : ∀ a C, (componentIdeal C).comap (chart a).ambient =
    Scheme.IdealSheafData.ofIdealTop
      ((componentTrace _ (chart a).fiber C).map (Scheme.ΓSpecIso (CommRingCat.of (chart a).ring)).inv.hom)

abbrev QuadraticChart (i : Fin 11) := Limits.pullback (chartParameter i) squareMap

def quadraticChartInclusion (Y : Pencil) (i : Fin 11) : QuadraticChart i ⟶ QuadraticFamily Y :=
  Limits.pullback.lift (Limits.pullback.fst (chartParameter i) squareMap ≫ Y.chart i)
    (Limits.pullback.snd (chartParameter i) squareMap) (by
      rw [Category.assoc, Y.overParameter]
      exact Limits.pullback.condition)

def exceptionalSparseValue : ChartRing 0 :=
  Ideal.Quotient.mk (Ideal.span {pencilEquation 0}) (C (sparseSection 0))

def ground : ParameterLine ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (C : ℂ →+* Polynomial ℂ))

/-- Global quadratic construction. Its overlaps are Cartesian, and its
normalization is the relative integral normalization of the displayed map. -/
abbrev sectorChartIndex (i : Option (Fin 10)) : Fin 11 := i.elim 0 Fin.succ

structure QuadraticModel (Y : Pencil) where
  scheme : Scheme
  comparison : scheme ⟶ QuadraticFamily Y
  [quasiCompact : QuasiCompact comparison]
  [quasiSeparated : QuasiSeparated comparison]
  smooth : Smooth (comparison ≫ quadraticParameter Y ≫ ground)
  sector : Option (Fin 10) → Scheme
  sectorInclusion : ∀ i, sector i ⟶ scheme
  sectorOpen : ∀ i, IsOpenImmersion (sectorInclusion i)
  sectorCovered : ∀ x : scheme, ∃ i y, sectorInclusion i y = x
  sectorProjection : ∀ i, sector i ⟶ Chart (sectorChartIndex i)
  sectorOverOriginal : ∀ i, sectorProjection i ≫ Y.chart (sectorChartIndex i) =
    sectorInclusion i ≫ comparison ≫ quadraticProjection Y
  overlapScheme : Option (Fin 10) → Option (Fin 10) → Scheme
  overlapLeg : ∀ i j, overlapScheme i j ⟶ sector i
  transition : ∀ i j, overlapScheme i j ≅ overlapScheme j i
  overlapCartesian : ∀ i j, IsPullback (overlapLeg i j)
    ((transition i j).hom ≫ overlapLeg j i) (sectorInclusion i) (sectorInclusion j)
  overlapOpen : ∀ i j, IsOpenImmersion (overlapLeg i j)
  transitionReverse : ∀ i j, (transition i j).inv = (transition j i).hom
  overlapToFace : ∀ i j, overlapScheme i j ⟶ Overlap (sectorChartIndex i) (sectorChartIndex j)
  overlapLeftOnFace : ∀ i j, overlapToFace i j ≫ overlapLeft (sectorChartIndex i) (sectorChartIndex j) =
    overlapLeg i j ≫ sectorProjection i
  overlapRightOnFace : ∀ i j, overlapToFace i j ≫ overlapRight (sectorChartIndex i) (sectorChartIndex j) =
    (transition i j).hom ≫ overlapLeg j i ≫ sectorProjection j
  tripleTransition : ∀ i j k, Limits.pullback (overlapLeg i j) (overlapLeg i k) ⟶
    Limits.pullback (overlapLeg j k) (overlapLeg j i)
  tripleProjection : ∀ i j k, tripleTransition i j k ≫ Limits.pullback.snd _ _ =
    Limits.pullback.fst _ _ ≫ (transition i j).hom
  tripleCocycle : ∀ i j k,
    tripleTransition i j k ≫ tripleTransition j k i ≫ tripleTransition k i j = 𝟙 _
  normalizationTarget : Option (Fin 10) → (QuadraticFamily Y).Opens
  normalizationTargetAffine : ∀ i, IsAffineOpen (normalizationTarget i)
  normalizationTargetCovered : ∀ z : QuadraticFamily Y, ∃ i, z ∈ normalizationTarget i
  absoluteSections : ∀ i, Γ(comparison.normalization,
      comparison.fromNormalization ⁻¹ᵁ normalizationTarget i) ≅
    CommRingCat.of (integralClosure Γ(QuadraticFamily Y, normalizationTarget i)
      (FractionRing Γ(QuadraticFamily Y, normalizationTarget i)))
  absoluteSectionsOverBase : ∀ i, comparison.fromNormalization.app (normalizationTarget i) ≫
    (absoluteSections i).hom = CommRingCat.ofHom (algebraMap _ _)
  normalizationChart : Option (Fin 10) → Scheme
  normalizationInclusion : ∀ i, normalizationChart i ⟶ comparison.normalization
  normalizationCovered : ∀ x : comparison.normalization, ∃ i y, normalizationInclusion i y = x
  sectorRefinement : ∀ i, sector i ⟶ normalizationChart i
  sectorComparison : ∀ i, sectorRefinement i ≫ normalizationInclusion i =
    sectorInclusion i ≫ comparison.toNormalization
  normalizationIntegral : IsIntegralHom comparison.fromNormalization
  normalizationFactor : comparison.toNormalization ≫ comparison.fromNormalization = comparison
  atlasIndex : Type
  atlas : atlasIndex → Scheme
  atlasInclusion : ∀ a, atlas a ⟶ scheme
  atlasSector : atlasIndex → Option (Fin 10)
  atlasInSector : ∀ a, atlas a ⟶ sector (atlasSector a)
  atlasFactor : ∀ a, atlasInSector a ≫ sectorInclusion (atlasSector a) = atlasInclusion a
  sectorAtlasCovered : ∀ i (x : sector i), ∃ a y, atlasSector a = i ∧
    atlasInclusion a y = sectorInclusion i x
  atlasAffine : ∀ a, IsAffine (atlas a)
  atlasOpen : ∀ a, IsOpenImmersion (atlasInclusion a)
  sourceCovered : ∀ x : scheme, ∃ a y, atlasInclusion a y = x
  targetCovered : ∀ z : QuadraticFamily Y, ∃ a y, (atlasInclusion a ≫ comparison) y = z
  bZeroCovered : ∀ (z : QuadraticFamily Y) (p : PrimeSpectrum (ChartRing 0)),
    Y.chart 0 p = quadraticProjection Y z → exceptionalSparseValue ∈ p.asIdeal →
    ∃ j : Fin 10, ∃ y, quadraticChartInclusion Y j.succ y = z
  literalCentralFiber : LiteralSNC (comparison ≫ quadraticParameter Y)

abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ

def simultaneousSign : CoordinateRing →ₐ[ℂ] CoordinateRing :=
  MvPolynomial.aeval (fun i : Fin 4 => -MvPolynomial.X i)

/-- Polynomials fixed by simultaneous sign change of the four variables. -/
def invariantRing : Subalgebra ℂ CoordinateRing where
  carrier := {p | simultaneousSign p = p}
  zero_mem' := map_zero simultaneousSign
  one_mem' := map_one simultaneousSign
  add_mem' := by
    intro p q hp hq
    change simultaneousSign p = p at hp
    change simultaneousSign q = q at hq
    change simultaneousSign (p + q) = p + q
    rw [map_add, hp, hq]
  mul_mem' := by
    intro p q hp hq
    change simultaneousSign p = p at hp
    change simultaneousSign q = q at hq
    change simultaneousSign (p * q) = p * q
    rw [map_mul, hp, hq]
  algebraMap_mem' := simultaneousSign.commutes

def invariantQuartic : invariantRing :=
  ⟨∏ i : Fin 4, MvPolynomial.X i, by
    change simultaneousSign _ = _
    simp only [Fin.prod_univ_four, map_mul, simultaneousSign, MvPolynomial.aeval_X]
    ring⟩

def invariantSparse : invariantRing :=
  ⟨1 + MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 4 +
    MvPolynomial.X 1 ^ 4 + MvPolynomial.X 3 ^ 4 + MvPolynomial.X 2 ^ 4 + MvPolynomial.X 0 ^ 4, by
    change simultaneousSign _ = _
    simp only [map_add, map_one, map_mul, map_pow, simultaneousSign, MvPolynomial.aeval_X]
    ring⟩

def originAugmentation : invariantRing →+* ℂ :=
  MvPolynomial.constantCoeff.comp invariantRing.val.toRingHom

def originPrime : Ideal invariantRing := RingHom.ker originAugmentation

instance : originPrime.IsPrime := RingHom.ker_isPrime originAugmentation

abbrev InvariantOriginLocalRing := Localization.AtPrime originPrime

abbrev InvariantOriginCompletion :=
  AdicCompletion (R := InvariantOriginLocalRing)
    (IsLocalRing.maximalIdeal InvariantOriginLocalRing) InvariantOriginLocalRing

instance invariantCommRing : CommRing (↥invariantRing) :=
  Subalgebra.toCommRing invariantRing

local instance invariantPolynomialRing : Ring (Polynomial (↥invariantRing)) :=
  (Polynomial.commRing : CommRing (Polynomial (↥invariantRing))).toRing

def invariantPencilEquation : Polynomial (↥invariantRing) :=
  C invariantQuartic + X * C invariantSparse

abbrev InvariantPencilRing :=
  Polynomial (↥invariantRing) ⧸ Ideal.span {invariantPencilEquation}

def invariantPencilAugmentation : InvariantPencilRing →+* ℂ :=
  Ideal.Quotient.lift (Ideal.span {invariantPencilEquation})
    (Polynomial.eval₂RingHom originAugmentation 0) (by
      change Ideal.span {invariantPencilEquation} ≤
        RingHom.ker (Polynomial.eval₂RingHom originAugmentation 0)
      apply Ideal.span_le.mpr
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      have hq : originAugmentation invariantQuartic = 0 := by
        change MvPolynomial.constantCoeff (∏ i : Fin 4, MvPolynomial.X i) = 0
        simp [Fin.prod_univ_four]
      exact show (Polynomial.eval₂RingHom originAugmentation 0)
        (C invariantQuartic + X * C invariantSparse) = 0 from by
          simp [hq])

def distinguishedChartPoint (e : ChartRing 0 ≃+* InvariantPencilRing) :
    PrimeSpectrum (ChartRing 0) :=
  ⟨RingHom.ker (invariantPencilAugmentation.comp e.toRingHom),
    RingHom.ker_isPrime (invariantPencilAugmentation.comp e.toRingHom)⟩

def chartGerm (Y : Pencil) (p : PrimeSpectrum (ChartRing 0)) :
    ChartRing 0 →+* Y.scheme.presheaf.stalk (Y.chart 0 p) := by
  let f : Chart 0 ⟶ Y.scheme := Y.chart 0
  letI : IsIso (f.stalkMap (p : Chart 0)) := Y.stalkIso 0 p
  exact ((Scheme.ΓSpecIso (CommRingCat.of (ChartRing 0))).inv ≫
    (Chart 0).presheaf.germ ⊤ p trivial ≫ inv (f.stalkMap p)).hom

abbrev Completion (R : Type) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (R := R) (IsLocalRing.maximalIdeal R) R

def completeGerm (Y : Pencil) (p : PrimeSpectrum (ChartRing 0)) :
    ChartRing 0 →+* Completion (Y.scheme.presheaf.stalk (Y.chart 0 p)) :=
  (algebraMap _ _).comp (chartGerm Y p)

def invariantLocalImage : invariantRing →+* InvariantOriginLocalRing :=
  algebraMap invariantRing InvariantOriginLocalRing

def completionHom (R : Type) [CommRing R] [IsLocalRing R] : R →+* Completion R :=
  algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)

def invariantCompleteImage : InvariantOriginLocalRing →+* InvariantOriginCompletion :=
  completionHom InvariantOriginLocalRing

def chartParameterValue (i : Fin 11) : Polynomial ℂ →+* ChartRing i :=
  (Ideal.Quotient.mk (Ideal.span {pencilEquation i})).comp
    (Polynomial.mapRingHom (algebraMap ℂ (Coefficients i)))

/-- The distinguished global stalk, completed at its maximal ideal, and
the comparison of both the quartic and the full original parameter map. -/
structure PointedGerm (Y : Pencil) where
  chartEquiv : ChartRing 0 ≃+* InvariantPencilRing
  chartQuartic : chartEquiv (Ideal.Quotient.mk _ (C (centralSection 0))) =
    Ideal.Quotient.mk _ (C invariantQuartic)
  chartSparse : chartEquiv exceptionalSparseValue = Ideal.Quotient.mk _ (C invariantSparse)
  chartParameter : chartEquiv (chartParameterValue 0 X) = Ideal.Quotient.mk _ X
  completionEquiv :
    Completion (Y.scheme.presheaf.stalk (Y.chart 0 (distinguishedChartPoint chartEquiv))) ≃+*
      InvariantOriginCompletion
  sparseUnit : InvariantOriginLocalRingˣ
  sparseUnit_value : (sparseUnit : InvariantOriginLocalRing) = invariantLocalImage invariantSparse
  quartic : completionEquiv
    (completeGerm Y (distinguishedChartPoint chartEquiv) (Ideal.Quotient.mk _ (C (centralSection 0)))) =
      invariantCompleteImage (invariantLocalImage invariantQuartic)
  parameter : ∀ f : Polynomial ℂ, completionEquiv
    (completeGerm Y (distinguishedChartPoint chartEquiv) (chartParameterValue 0 f)) =
      invariantCompleteImage
        (f.eval₂ (invariantLocalImage.comp (algebraMap ℂ invariantRing))
          (-(↑sparseUnit⁻¹ * invariantLocalImage invariantQuartic)))

/-- The global quadratic model with strict normal crossings and the pointed
germ of the same pencil over the original base. -/
theorem quadratic_model_and_pointed_germ :
    ∃ Y : Pencil, Nonempty (QuadraticModel Y × PointedGerm Y) := by
  sorry

end
end E11Palomar
