module

public import E11Paper1.E11ExceptionalTripleCocycle

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleComparison_fst (i j k : Fin 16) :
    e11UnitDescendedExceptionalTripleComparison K u φ i j k ≫ pullback.fst _ _ =
      e11UnitDescendedExceptionalTripleFirst K u φ i j k :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleComparison_snd (i j k : Fin 16) :
    e11UnitDescendedExceptionalTripleComparison K u φ i j k ≫ pullback.snd _ _ =
      e11UnitDescendedExceptionalTripleSecond K u φ i j k :=
  pullback.lift_snd _ _ _

theorem e11UnitDescendedExceptionalTripleRotation_second (i j k : Fin 16) :
    (e11UnitDescendedExceptionalTripleRotationIso K u φ i j k).hom ≫
        e11UnitDescendedExceptionalTripleSecond K u φ j k i =
      e11UnitDescendedExceptionalTripleFirst K u φ i j k ≫
        (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom := by
  apply (cancel_epi (e11UnitExceptionalTripleDescentMap K u φ i j k)).mp
  simp only [e11UnitDescendedExceptionalTripleRotation_factor_assoc,
    e11UnitDescendedExceptionalTripleSecond_factor,
    e11UnitDescendedExceptionalTripleFirst_factor_assoc]
  erw [← Category.assoc, e11UnitTwistedExceptionalTripleRotation_snd K u φ i j k, Category.assoc]
  let p := pullback.fst (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i k)
  exact (congrArg (fun f => p ≫ f)
    (e11UnitDescendedExceptionalOverlapSwap_factor K u φ i j)).symm.trans
      (Category.assoc p _ _).symm

/-- The cyclic transition on the actual pullbacks of the descended overlap maps. -/
def e11UnitDescendedExceptionalPullbackRotation (i j k : Fin 16) :
    pullback (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
        (e11UnitDescendedExceptionalOverlapInclusion K u φ i k) ⟶
      pullback (e11UnitDescendedExceptionalOverlapInclusion K u φ j k)
        (e11UnitDescendedExceptionalOverlapInclusion K u φ j i) :=
  inv (e11UnitDescendedExceptionalTripleComparison K u φ i j k) ≫
    (e11UnitDescendedExceptionalTripleRotationIso K u φ i j k).hom ≫
      e11UnitDescendedExceptionalTripleComparison K u φ j k i

theorem e11UnitDescendedExceptionalPullbackRotation_fac (i j k : Fin 16) :
    e11UnitDescendedExceptionalPullbackRotation K u φ i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom := by
  apply (cancel_epi (e11UnitDescendedExceptionalTripleComparison K u φ i j k)).mp
  simp only [e11UnitDescendedExceptionalPullbackRotation, Category.assoc,
    IsIso.hom_inv_id_assoc, e11UnitDescendedExceptionalTripleComparison_snd,
    e11UnitDescendedExceptionalTripleComparison_fst_assoc]
  exact e11UnitDescendedExceptionalTripleRotation_second K u φ i j k

theorem e11UnitDescendedExceptionalPullbackRotation_cocycle (i j k : Fin 16) :
    e11UnitDescendedExceptionalPullbackRotation K u φ i j k ≫
      e11UnitDescendedExceptionalPullbackRotation K u φ j k i ≫
        e11UnitDescendedExceptionalPullbackRotation K u φ k i j = 𝟙 _ := by
  simp only [e11UnitDescendedExceptionalPullbackRotation, Category.assoc,
    IsIso.hom_inv_id_assoc, e11UnitDescendedExceptionalTripleRotation_cocycle_assoc,
    IsIso.inv_hom_id]

/-- Genuine scheme glue data for the fixed-section charts of the specialized
E11 model. All overlap and triple axioms are supplied by the preceding proofs. -/
def e11UnitDescendedExceptionalSchemeGlueData : Scheme.GlueData where
  J := Fin 16
  U := e11UnitDescendedExceptionalChart u K φ
  V ij := e11UnitDescendedExceptionalOverlap K u φ ij.1 ij.2
  f := e11UnitDescendedExceptionalOverlapInclusion K u φ
  f_mono _ _ := inferInstance
  f_hasPullback _ _ _ := inferInstance
  f_id i := e11UnitDescendedExceptionalOverlapDiagonal_isIso K u φ i
  t i j := (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom
  t_id := e11UnitDescendedExceptionalOverlapSwap_diagonal K u φ
  t' := e11UnitDescendedExceptionalPullbackRotation K u φ
  t_fac := e11UnitDescendedExceptionalPullbackRotation_fac K u φ
  cocycle := e11UnitDescendedExceptionalPullbackRotation_cocycle K u φ
  f_open _ _ := inferInstance

/-- The constructed descended sixteen-chart scheme. No global effectiveness,
properness, birationality, or manuscript T1 conclusion is assumed here. -/
def e11UnitDescendedExceptionalModel : Scheme :=
  (e11UnitDescendedExceptionalSchemeGlueData K u φ).glued

def e11UnitDescendedExceptionalFamilyMap :
    e11UnitDescendedExceptionalModel K u φ ⟶
      Spec (CommRingCat.of (QuadraticEquationAlgebra ((u : B) * φ (e11BaseQuarticMonomial K)))) :=
  glueCompatibleMorphisms (e11UnitDescendedExceptionalSchemeGlueData K u φ)
    (e11UnitDescendedExceptionalChartFamilyMap u K φ)
    (fun i j => (e11UnitDescendedExceptionalChartFamilyMap_compatible K u φ i j).symm)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalFamilyMap_chart (i : Fin 16) :
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
        e11UnitDescendedExceptionalFamilyMap K u φ =
      e11UnitDescendedExceptionalChartFamilyMap u K φ i :=
  ι_glueCompatibleMorphisms (e11UnitDescendedExceptionalSchemeGlueData K u φ)
    (e11UnitDescendedExceptionalChartFamilyMap u K φ)
    (fun i j => (e11UnitDescendedExceptionalChartFamilyMap_compatible K u φ i j).symm) i

omit [Invertible (2 : B)] in
theorem e11UnitDescendedExceptionalChartBaseMap_compatible (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitDescendedExceptionalChartBaseMap u K φ i =
      ((e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ j i) ≫
          e11UnitDescendedExceptionalChartBaseMap u K φ j := by
  rw [e11UnitDescendedExceptionalOverlapInclusion_over_base, Category.assoc,
    e11UnitDescendedExceptionalOverlapInclusion_over_base,
    e11UnitDescendedExceptionalOverlapSwap_over_base]

def e11UnitDescendedExceptionalBaseMap :
    e11UnitDescendedExceptionalModel K u φ ⟶ Spec (CommRingCat.of B) :=
  glueCompatibleMorphisms (e11UnitDescendedExceptionalSchemeGlueData K u φ)
    (e11UnitDescendedExceptionalChartBaseMap u K φ)
    (e11UnitDescendedExceptionalChartBaseMap_compatible K u φ)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalBaseMap_chart (i : Fin 16) :
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
        e11UnitDescendedExceptionalBaseMap K u φ =
      e11UnitDescendedExceptionalChartBaseMap u K φ i :=
  ι_glueCompatibleMorphisms (e11UnitDescendedExceptionalSchemeGlueData K u φ)
    (e11UnitDescendedExceptionalChartBaseMap u K φ)
    (e11UnitDescendedExceptionalChartBaseMap_compatible K u φ) i

end
end E11Paper1
