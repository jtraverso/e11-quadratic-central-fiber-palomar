module

public import E11Paper1.OriginalFinalExceptionalRestriction
public import E11Paper1.OriginalFinalRelativeNormalization

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace OriginalFinalNormalizationRestrictions
open OriginalFinalGlobalGlue (toGlobalQuadratic)
open OriginalFinalRelativeNormalization (toQuadratic)

instance sectorNoetherian (j : OriginalReducedCoverIndex) :
    IsNoetherian (OriginalFinalSectors.Model j) := by
  let f := OriginalFinalGlobalGlue.ι j
  letI := f.isOpenEmbedding.isInducing.noetherianSpace
  rw [AlgebraicGeometry.isNoetherian_iff]
  exact ⟨isLocallyNoetherian_of_isOpenImmersion f, TopologicalSpace.NoetherianSpace.compactSpace _⟩

abbrev sectorMap (j : OriginalReducedCoverIndex) := (OriginalFinalSectors.member j).toTarget

def normalizationIso {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (e : X ≅ Y) (h : e.hom ≫ g = f) : f.normalization ≅ g.normalization := by
  have h' : e.inv ≫ f = g := by rw [← h, Iso.inv_hom_id_assoc]
  let a := f.normalizationDesc (e.hom ≫ g.toNormalization) g.fromNormalization
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, h])
  let b := g.normalizationDesc (e.inv ≫ f.toNormalization) f.fromNormalization
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, h'])
  have ha : a ≫ g.fromNormalization = f.fromNormalization :=
    f.normalizationDesc_comp _ _ _
  have hb : b ≫ f.fromNormalization = g.fromNormalization :=
    g.normalizationDesc_comp _ _ _
  have hfa : f.toNormalization ≫ a = e.hom ≫ g.toNormalization :=
    f.toNormalization_normalizationDesc _ _ _
  have hgb : g.toNormalization ≫ b = e.inv ≫ f.toNormalization :=
    g.toNormalization_normalizationDesc _ _ _
  refine ⟨a, b, ?_, ?_⟩
  · apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · rw [← Category.assoc, hfa, Category.assoc, hgb, Iso.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, hb, ha]
    · exact Category.id_comp _
  · apply Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization
    · rw [← Category.assoc, hgb, Category.assoc, hfa, Iso.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc, ha, hb]
    · exact Category.id_comp _

private theorem normalizationIso_over_target {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (e : X ≅ Y) (h : e.hom ≫ g = f) :
    (normalizationIso f g e h).hom ≫ g.fromNormalization = f.fromNormalization :=
  f.normalizationDesc_comp _ _
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, h])

/-- The restriction of the global relative normalization is the normalization
of the actual sector, over the original quadratic target chart. -/
def sectorIso (j : OriginalReducedCoverIndex) :
    (sectorMap j).normalization ≅ pullback toQuadratic (originalReducedQuadraticChartι j) :=
  normalizationIso (sectorMap j) (pullback.snd toGlobalQuadratic (originalReducedQuadraticChartι j))
    (OriginalFinalExceptionalRestriction.chart_isPullback j).isoPullback
    (OriginalFinalExceptionalRestriction.chart_isPullback j).isoPullback_hom_snd ≪≫
      OriginalFinalRelativeNormalization.restrictNormalization j

theorem sectorIso_over_target (j : OriginalReducedCoverIndex) :
    (sectorIso j).hom ≫ pullback.snd toQuadratic (originalReducedQuadraticChartι j) =
      (sectorMap j).fromNormalization := by
  simp only [sectorIso, Iso.trans_hom, Category.assoc,
    OriginalFinalRelativeNormalization.restrictNormalization_over_target, normalizationIso_over_target]

end OriginalFinalNormalizationRestrictions
end
end E11Paper1
