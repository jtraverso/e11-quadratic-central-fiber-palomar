module

public import E11Paper1.Chart4.OriginalPencilBZeroEffectiveGluing
public import E11Paper1.QuadraticParameterBaseChange

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-! Literal t=s^2 on the SAME glued incidence patch, with actual affine
quadratic charts jointly covering its pullback. This is not normalization
or the full ordered/global manuscript modification. -/

def bZeroIncidenceSquareParameter :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ))

abbrev BZeroIncidenceGluedQuadraticFamily : Scheme :=
  pullback bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter

def bZeroIncidenceGluedQuadraticParameter :
    BZeroIncidenceGluedQuadraticFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pullback.snd _ _

def bZeroIncidenceGluedQuadraticToGlobal :
    BZeroIncidenceGluedQuadraticFamily ⟶ OriginalPencilGlobalFamily :=
  pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter ≫
    bZeroIncidenceGluedToGlobal

theorem bZeroIncidenceGluedQuadratic_literal_square :
    bZeroIncidenceGluedQuadraticToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroIncidenceGluedQuadraticParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroIncidenceGluedQuadraticToGlobal, Category.assoc]
  exact pullback.condition

abbrev BZeroIncidenceQuadraticChartRing (side : BZeroIncidenceSide) :=
  QuadraticEquationAlgebra (bZeroIncidenceChartParameter side)

abbrev BZeroIncidenceQuadraticChart (side : BZeroIncidenceSide) : Scheme :=
  Spec (CommRingCat.of (BZeroIncidenceQuadraticChartRing side))

def bZeroIncidenceQuadraticChartIso (side : BZeroIncidenceSide) :
    pullback (bZeroIncidenceGlueData.ι side)
      (pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter) ≅
        BZeroIncidenceQuadraticChart side :=
  pullbackRightPullbackFstIso bZeroIncidenceGluedParameter
    bZeroIncidenceSquareParameter (bZeroIncidenceGlueData.ι side) ≪≫
      pullback.congrHom (bZeroIncidenceGluedParameter_chart side) rfl ≪≫
        (quadraticParameterBaseChange_isPullback
          (algebraMap ℂ (BZeroIncidenceChartRing side))
          (bZeroIncidenceChartParameter side)).isoPullback.symm

def bZeroIncidenceQuadraticChartι (side : BZeroIncidenceSide) :
    BZeroIncidenceQuadraticChart side ⟶ BZeroIncidenceGluedQuadraticFamily :=
  (bZeroIncidenceQuadraticChartIso side).inv ≫
    pullback.snd (bZeroIncidenceGlueData.ι side)
      (pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter)

instance bZeroIncidenceQuadraticChartι_isOpenImmersion (side : BZeroIncidenceSide) :
    IsOpenImmersion (bZeroIncidenceQuadraticChartι side) := by
  let e := bZeroIncidenceQuadraticChartIso side
  let f := bZeroIncidenceGlueData.ι side
  let g := pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter
  have h₁ : IsOpenImmersion e.inv := @IsOpenImmersion.of_isIso _ _ e.inv e.isIso_inv
  have h₂ := MorphismProperty.pullback_snd (P := @IsOpenImmersion) f g
    (bZeroIncidenceGlueData.ι_isOpenImmersion side)
  exact @IsOpenImmersion.comp _ _ _ e.inv (pullback.snd f g) h₁ h₂

theorem bZeroIncidenceQuadratic_chart_cover
    (z : BZeroIncidenceGluedQuadraticFamily.carrier) :
    ∃ side y, bZeroIncidenceQuadraticChartι side y = z := by
  obtain ⟨side, x, hx⟩ := bZeroIncidenceGlueData.ι_jointly_surjective
    (pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  let e := bZeroIncidenceQuadraticChartIso side
  refine ⟨side, e.hom w, ?_⟩
  have he : e.hom ≫ bZeroIncidenceQuadraticChartι side =
      pullback.snd (bZeroIncidenceGlueData.ι side) _ := by
    change e.hom ≫ e.inv ≫ _ = _
    exact e.hom_inv_id_assoc _
  exact (Scheme.Hom.comp_apply e.hom (bZeroIncidenceQuadraticChartι side) w).symm.trans
    ((congrArg (fun m => m w) he).trans hw)

def bZeroIncidenceQuadraticChartPointHom (side : BZeroIncidenceSide) (h : ℂ) :
    BZeroIncidenceQuadraticChartRing side →+* ℂ :=
  AdjoinRoot.lift (bZeroIncidenceChartPointHom side h) 0 (by
    simp [bZeroIncidenceChartPointHom_parameter])

def bZeroIncidenceQuadraticChartPoint (side : BZeroIncidenceSide) (h : ℂ) :
    PrimeSpectrum (BZeroIncidenceQuadraticChartRing side) :=
  ⟨RingHom.ker (bZeroIncidenceQuadraticChartPointHom side h), RingHom.ker_isPrime _⟩

theorem bZeroIncidenceGluedQuadratic_nonempty :
    Nonempty BZeroIncidenceGluedQuadraticFamily.carrier :=
  ⟨bZeroIncidenceQuadraticChartι .x0 (bZeroIncidenceQuadraticChartPoint .x0 0)⟩

theorem bZeroIncidenceGluedQuadratic_consumer :
    bZeroIncidenceGluedQuadraticToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroIncidenceGluedQuadraticParameter ≫ bZeroIncidenceSquareParameter ∧
    (∀ side, IsOpenImmersion (bZeroIncidenceQuadraticChartι side)) ∧
    (∀ z : BZeroIncidenceGluedQuadraticFamily.carrier,
      ∃ side y, bZeroIncidenceQuadraticChartι side y = z) ∧
    Nonempty BZeroIncidenceGluedQuadraticFamily.carrier :=
  ⟨bZeroIncidenceGluedQuadratic_literal_square, fun _ => inferInstance,
    bZeroIncidenceQuadratic_chart_cover, bZeroIncidenceGluedQuadratic_nonempty⟩

end
end E11Paper1.Chart4
