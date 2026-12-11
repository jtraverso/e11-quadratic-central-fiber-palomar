module

public import E11Paper1.OriginalFinalGlueRestrictions

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

namespace OriginalFinalGlobalGlue
open OriginalFinalGluePairs (leg overlap Overlap)
open OriginalFinalGlueTriples (Triple triple first second first_ι second_ι turn turn_cycle)

theorem triple_range (i j k : OriginalReducedCoverIndex) :
    Set.range (triple i j k).ι = Set.range (leg i j) ∩ Set.range (leg i k) := by
  simp only [leg, Scheme.Opens.range_ι]
  rfl

def triplePbIso (i j k : OriginalReducedCoverIndex) :
    pullback (leg i j) (leg i k) ≅ Triple i j k :=
  pullbackIsoOfRangeInter _ _ _ (triple_range i j k)

private theorem triplePbIso_inv_fst (i j k : OriginalReducedCoverIndex) :
    (triplePbIso i j k).inv ≫ pullback.fst _ _ = first i j k :=
  pullbackIsoOfRangeInter_inv_fst (leg i j) (leg i k) (triple i j k).ι
    (triple_range i j k) (first i j k) (first_ι i j k)

private theorem triplePbIso_inv_snd (i j k : OriginalReducedCoverIndex) :
    (triplePbIso i j k).inv ≫ pullback.snd _ _ = second i j k :=
  pullbackIsoOfRangeInter_inv_snd (leg i j) (leg i k) (triple i j k).ι
    (triple_range i j k) (second i j k) (second_ι i j k)

def tripleTransition (i j k : OriginalReducedCoverIndex) :
    pullback (leg i j) (leg i k) ⟶ pullback (leg j k) (leg j i) :=
  (triplePbIso i j k).hom ≫ (turn i j k).hom ≫ (triplePbIso j k i).inv

theorem tripleTransition_fac (i j k : OriginalReducedCoverIndex) :
    tripleTransition i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ (OriginalFinalGluePairs.pair i j).hom := by
  apply (cancel_epi (triplePbIso i j k).inv).mp
  simp only [tripleTransition, Category.assoc, Iso.inv_hom_id_assoc, triplePbIso_inv_snd,
    ← Category.assoc (triplePbIso i j k).inv (pullback.fst _ _),
    triplePbIso_inv_fst, OriginalFinalGlueRestrictions.turn_fac]

theorem tripleTransition_cycle (i j k : OriginalReducedCoverIndex) :
    tripleTransition i j k ≫ tripleTransition j k i ≫ tripleTransition k i j = 𝟙 _ := by
  simp only [tripleTransition, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% turn_cycle i j k, Iso.hom_inv_id]

/-- Effective gluing of the exceptional and ten smooth final sectors. -/
def glueData : Scheme.GlueData where
  J := OriginalReducedCoverIndex
  U := OriginalFinalSectors.Model
  V p := Overlap p.1 p.2
  f := leg
  f_id := OriginalFinalGluePairs.leg_diagonal
  f_open := inferInstance
  t i j := (OriginalFinalGluePairs.pair i j).hom
  t_id := OriginalFinalGluePairs.pair_diagonal
  t' := tripleTransition
  t_fac := tripleTransition_fac
  cocycle := tripleTransition_cycle

abbrev Model : Scheme := glueData.glued

def ι (i : OriginalReducedCoverIndex) : OriginalFinalSectors.Model i ⟶ Model :=
  glueData.ι i

instance (i : OriginalReducedCoverIndex) : IsOpenImmersion (ι i) :=
  glueData.ι_isOpenImmersion i

theorem cover (x : Model) : ∃ i y, ι i y = x :=
  glueData.ι_jointly_surjective x

theorem overlap_isPullback (i j : OriginalReducedCoverIndex) :
    IsPullback (leg i j) ((OriginalFinalGluePairs.pair i j).hom ≫ leg j i) (ι i) (ι j) :=
  ⟨⟨(glueData.glue_condition i j).symm⟩, ⟨glueData.vPullbackConeIsLimit i j⟩⟩

def toGlobalQuadratic : Model ⟶ OriginalPencilGlobalQuadraticFamily :=
  glueCompatibleMorphisms glueData OriginalFinalSectors.toGlobalQuadratic
    (fun i j =>
      let a : OriginalReducedCoverIndex := i
      let b : OriginalReducedCoverIndex := j
      ((Category.assoc (OriginalFinalGluePairs.pair a b).hom (leg b a)
        (OriginalFinalSectors.toGlobalQuadratic b)).trans (OriginalFinalGluePairs.quadratic a b)).symm)

@[reassoc] theorem ι_toGlobalQuadratic (i : OriginalReducedCoverIndex) :
    ι i ≫ toGlobalQuadratic = OriginalFinalSectors.toGlobalQuadratic i :=
  ι_glueCompatibleMorphisms glueData _ _ i

def toOriginal : Model ⟶ OriginalPencilGlobalFamily :=
  toGlobalQuadratic ≫ originalPencilGlobalQuadraticProjection

def parameter : Model ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  toGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter

@[reassoc] theorem ι_toOriginal (i : OriginalReducedCoverIndex) :
    ι i ≫ toOriginal = OriginalFinalSectors.toOriginal i := by
  exact ι_toGlobalQuadratic_assoc i _

@[reassoc] theorem ι_parameter (i : OriginalReducedCoverIndex) :
    ι i ≫ parameter = OriginalFinalSectors.parameter i := by
  exact ι_toGlobalQuadratic_assoc i _

theorem literal_square :
    toOriginal ≫ originalPencilGlobalFamilyParameter = parameter ≫ bZeroIncidenceSquareParameter := by
  rw [toOriginal, parameter, Category.assoc, Category.assoc,
    originalPencilGlobalQuadratic_literal_square]

end OriginalFinalGlobalGlue
end
end E11Paper1
