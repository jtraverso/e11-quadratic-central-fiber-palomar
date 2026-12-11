module

public import E11Paper1.OriginalExceptionalActualFaceCharts
public import E11Paper1.QuadraticAffineDescentBaseChange

@[expose] public section

/-! The normalized covered faces descend as OPEN SUBSCHEMES of the fixed
exceptional final charts. The action is restricted from the ACTUAL chart deck
involution; the maps to the final source are conclusions, not hypotheses. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalActualDescent
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace

abbrev chartDeck (k f : Fin 4) := e11UnitTwistedExceptionalChartDeckIso
  OriginalExceptionalFinal.unit ℂ OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f)
abbrev chartCover (k f : Fin 4) := e11UnitTwistedExceptionalChartCoverProjection
  OriginalExceptionalFinal.unit ℂ OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f)

def rawFaceDeck (k f : Fin 4) : E11AffineChartFaceOpen ℂ (atlasIndex k f) boundaryFace ≅
    E11AffineChartFaceOpen ℂ (atlasIndex k f) boundaryFace :=
  Scheme.Spec.mapIso (e11FaceCharacterTwist ℂ (atlasIndex k f) boundaryFace (-1)).toCommRingCatIso.op

@[reassoc]
theorem rawFaceDeck_inclusion (k f : Fin 4) :
    (rawFaceDeck k f).hom ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace =
      e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace ≫
        (e11ChartCharacterAction ℂ (atlasIndex k f) (-1)).hom := by
  change Spec.map (CommRingCat.ofHom (e11FaceCharacterTwist ℂ (atlasIndex k f) boundaryFace (-1)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) =
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist ℂ (atlasIndex k f) (-1)).toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [e11CharacterTwist_localization]

def actualDeck (k f : Fin 4) : ActualChartFace k f ⟶ ActualChartFace k f :=
  pullback.map _ _ _ _ (rawFaceDeck k f).hom (chartDeck k f).hom
    (e11ChartCharacterAction ℂ (atlasIndex k f) (-1)).hom
    (rawFaceDeck_inclusion k f).symm
    (e11UnitTwistedExceptionalChartDeck_fst OriginalExceptionalFinal.unit ℂ
      OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f)).symm

@[reassoc]
theorem actualDeck_fac (k f : Fin 4) : actualDeck k f ≫ faceToChart k f =
    faceToChart k f ≫ (chartDeck k f).hom := by
  unfold actualDeck faceToChart pullback.map
  erw [pullback.lift_snd]
  rfl

theorem involution_of_mono {X Y : Scheme} (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y) [Mono f]
    (hf : d ≫ f = f ≫ e) (he : e ≫ e = 𝟙 Y) : d ≫ d = 𝟙 X := by
  apply (cancel_mono f).mp
  calc
    (d ≫ d) ≫ f = d ≫ (d ≫ f) := Category.assoc _ _ _
    _ = d ≫ (f ≫ e) := congrArg (fun t => d ≫ t) hf
    _ = (d ≫ f) ≫ e := (Category.assoc _ _ _).symm
    _ = (f ≫ e) ≫ e := congrArg (fun t => t ≫ e) hf
    _ = f ≫ (e ≫ e) := Category.assoc _ _ _
    _ = (𝟙 X) ≫ f := by rw [he, Category.comp_id, Category.id_comp]

theorem chartDeck_sq (k f : Fin 4) : (chartDeck k f).hom ≫ (chartDeck k f).hom = 𝟙 _ :=
  e11UnitTwistedExceptionalChartDeck_sq OriginalExceptionalFinal.unit ℂ
    OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f)

theorem actualDeck_sq (k f : Fin 4) : actualDeck k f ≫ actualDeck k f = 𝟙 _ :=
  involution_of_mono _ _ (faceToChart k f) (actualDeck_fac k f) (chartDeck_sq k f)

def actualDeckIso (k f : Fin 4) : ActualChartFace k f ≅ ActualChartFace k f where
  hom := actualDeck k f
  inv := actualDeck k f
  hom_inv_id := actualDeck_sq k f
  inv_hom_id := actualDeck_sq k f

def normalizedDeck (k f : Fin 4) : NormalizedCoveredFace k f ≅ NormalizedCoveredFace k f :=
  chartFaceIso k f ≪≫ actualDeckIso k f ≪≫ (chartFaceIso k f).symm

def normalizedToChart (k f : Fin 4) : NormalizedCoveredFace k f ⟶
    e11UnitTwistedExceptionalChart OriginalExceptionalFinal.unit ℂ
      OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) :=
  (chartFaceIso k f).hom ≫ faceToChart k f
instance (k f : Fin 4) : IsOpenImmersion (normalizedToChart k f) := by
  unfold normalizedToChart
  infer_instance
instance (k f : Fin 4) : IsAffine (NormalizedCoveredFace k f) := by
  unfold NormalizedCoveredFace
  infer_instance

@[reassoc]
theorem normalized_equivariance (k f : Fin 4) :
    (normalizedDeck k f).hom ≫ normalizedToChart k f =
      normalizedToChart k f ≫ (chartDeck k f).hom := by
  simp only [normalizedDeck, Iso.trans_hom, Iso.symm_hom, normalizedToChart,
    Category.assoc, Iso.inv_hom_id_assoc]
  change (chartFaceIso k f).hom ≫ actualDeck k f ≫ faceToChart k f = _
  rw [actualDeck_fac]

theorem normalizedDeck_sq (k f : Fin 4) :
    (normalizedDeck k f).hom ≫ (normalizedDeck k f).hom = 𝟙 _ :=
  involution_of_mono _ _ (normalizedToChart k f) (normalized_equivariance k f) (chartDeck_sq k f)

def coverProjection (k f : Fin 4) := normalizedToChart k f ≫ chartCover k f

theorem chartDeck_cover (k f : Fin 4) : (chartDeck k f).hom ≫ chartCover k f =
    chartCover k f ≫ (quadraticUnitDeckIso OriginalExceptionalFinal.unit).hom :=
  e11UnitTwistedExceptionalChartDeck_over_cover OriginalExceptionalFinal.unit ℂ
    OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f)

theorem normalizedDeck_cover (k f : Fin 4) :
    (normalizedDeck k f).hom ≫ coverProjection k f =
      coverProjection k f ≫ (quadraticUnitDeckIso OriginalExceptionalFinal.unit).hom := by
  rw [coverProjection, ← Category.assoc, normalized_equivariance, Category.assoc, chartDeck_cover]
  rfl

abbrev DescendedFace (k f : Fin 4) : Scheme :=
  Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction (normalizedDeck k f))))

/-- This morphism has the ORIGINAL descended chart as its target. -/
def descendedToChart (k f : Fin 4) : DescendedFace k f ⟶ OriginalExceptionalFinal.Chart (exceptionalIndex k f) :=
  quadraticEquivariantSchemeDescendedMap (normalizedDeck k f) (chartDeck k f)
    (normalizedToChart k f) (normalized_equivariance k f)

instance (k f : Fin 4) : IsOpenImmersion (descendedToChart k f) :=
  quadraticEquivariantSchemeDescendedMap_isOpenImmersion OriginalExceptionalFinal.unit
    (normalizedDeck k f) (chartDeck k f) (normalizedToChart k f) (normalized_equivariance k f)
    (coverProjection k f) (chartCover k f) rfl (normalizedDeck_cover k f) (chartDeck_cover k f)
    (normalizedDeck_sq k f) (chartDeck_sq k f)

def descendedToFinal (k f : Fin 4) : DescendedFace k f ⟶ OriginalExceptionalFinal.Model :=
  descendedToChart k f ≫ OriginalExceptionalFinal.chart (exceptionalIndex k f)
instance (k f : Fin 4) : IsOpenImmersion (descendedToFinal k f) := by
  unfold descendedToFinal
  infer_instance

@[reassoc]
theorem descent_factor (k f : Fin 4) :
    quadraticAffineSchemeDescentMap (normalizedDeck k f) ≫ descendedToChart k f =
      normalizedToChart k f ≫ e11UnitExceptionalChartDescentMap OriginalExceptionalFinal.unit ℂ
        OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) :=
  quadraticEquivariantSchemeDescendedMap_factor (normalizedDeck k f) (chartDeck k f)
    (normalizedToChart k f) (normalized_equivariance k f)

end OriginalExceptionalActualDescent
end
end E11Paper1
