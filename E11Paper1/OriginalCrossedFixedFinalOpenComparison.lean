module

public import E11Paper1.OriginalCrossedFinalOpenInterfaces

@[expose] public section

/-! The descended comparisons as isomorphisms between actual open subschemes
of the two fixed final models, retaining the original s and its literal fibre. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedFixedFinalOpenComparison
open OriginalCrossedFinalOpenInterfaces OriginalCrossedOriginalOpenDescent
  OriginalExceptionalActualDescent OriginalCrossedActualInvolutions

/-- The common coefficient projection of the existing exceptional descended face. -/
def commonBase (k f : Fin 4) := Spec.map (CommRingCat.ofHom
  (quadraticAffineSchemeDescendedBaseHom (OriginalExceptionalCommonRoot.leftUnit k)
    (OriginalExceptionalActualCommonBase.commonCoverProjection k f) (normalizedDeck k f)
    (exceptionalDeck_common_cover k f)))

@[reassoc] theorem comparison_commonBase (k f : Fin 4) :
    (actualDescendedComparison k f).hom ≫ pullback.snd _ _ = commonBase k f := by
  apply (cancel_epi (quadraticAffineSchemeDescentMap (normalizedDeck k f))).mp
  rw [← Category.assoc, actualDescendedComparison_factor, Category.assoc, forgetCover_base,
    ← Category.assoc, OriginalExceptionalSmoothCoveredComparison.actualCoveredComparison_coefficient]
  exact (quadraticAffineSchemeEffectiveDescent_isPullback (OriginalExceptionalCommonRoot.leftUnit k)
    (OriginalExceptionalActualCommonBase.commonCoverProjection k f) (normalizedDeck k f)
    (normalizedDeck_sq k f) (exceptionalDeck_common_cover k f)).w.symm

abbrev exceptionalOpen (k f : Fin 4) := (descendedToFinal k f).opensRange
abbrev smoothOpen (k f : Fin 4) := (downToFinal k f).opensRange

def comparison (k f : Fin 4) : (exceptionalOpen k f).toScheme ≅ (smoothOpen k f).toScheme :=
  (descendedToFinal k f).isoOpensRange.symm ≪≫ actualDescendedComparison k f ≪≫
    (downToFinal k f).isoOpensRange

@[reassoc] theorem comparison_inclusion (k f : Fin 4) : (comparison k f).hom ≫ (smoothOpen k f).ι =
    (descendedToFinal k f).isoOpensRange.inv ≫ exceptionalToSmoothFinal k f := by
  simp only [comparison, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.Hom.isoOpensRange_hom_ι]
  rfl

@[reassoc] theorem comparison_parameter (k f : Fin 4) :
    (comparison k f).hom ≫ (smoothOpen k f).ι ≫ OriginalSectorFinal.parameter (originalExceptionalNeighbor k) =
      (exceptionalOpen k f).ι ≫ OriginalExceptionalFinal.parameter := by
  rw [← Category.assoc, comparison_inclusion, Category.assoc, final_parameter,
    ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]

@[reassoc] theorem inverse_parameter (k f : Fin 4) :
    (comparison k f).inv ≫ (exceptionalOpen k f).ι ≫ OriginalExceptionalFinal.parameter =
      (smoothOpen k f).ι ≫ OriginalSectorFinal.parameter (originalExceptionalNeighbor k) := by
  rw [Iso.inv_comp_eq]
  exact (comparison_parameter k f).symm

def literalZeroMap (k f : Fin 4) :
    pullback ((exceptionalOpen k f).ι ≫ OriginalExceptionalFinal.parameter) (polynomialZeroLocusι ℂ) ⟶
      pullback ((smoothOpen k f).ι ≫ OriginalSectorFinal.parameter (originalExceptionalNeighbor k)) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (comparison k f).hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (comparison_parameter k f).symm) (by simp)
instance literalZeroMap_isIso (k f : Fin 4) : IsIso (literalZeroMap k f) := by
  unfold literalZeroMap
  infer_instance

def literalZeroIso (k f : Fin 4) :
    pullback ((exceptionalOpen k f).ι ≫ OriginalExceptionalFinal.parameter) (polynomialZeroLocusι ℂ) ≅
      pullback ((smoothOpen k f).ι ≫ OriginalSectorFinal.parameter (originalExceptionalNeighbor k)) (polynomialZeroLocusι ℂ) :=
  asIso (literalZeroMap k f)

@[reassoc] theorem literalZero_original (k f : Fin 4) : (literalZeroIso k f).hom ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (comparison k f).hom := by
  simp [literalZeroIso, literalZeroMap, pullback.map]
@[reassoc] theorem literalZero_zero (k f : Fin 4) : (literalZeroIso k f).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [literalZeroIso, literalZeroMap, pullback.map]

end OriginalCrossedFixedFinalOpenComparison
end
end E11Paper1
