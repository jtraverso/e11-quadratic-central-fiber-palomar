module

public import E11Paper1.OriginalFinalMixedTriple

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

namespace OriginalFinalGluePairs
open OriginalFinalSectors (Model toGlobalQuadratic toOriginal parameter)
open OriginalFinalTransitionCocycles (smoothOpen smoothPair smoothOpenIso smoothOpenIso_inv_ι)
open OriginalFinalSectorGraphTransport (modelIso modelIso_quadratic)
open OriginalExceptionalOverlapCocycles (finalPair finalPair_leg_assoc)
open OriginalExceptionalTransitionExtension (excOpen)

def overlap : (j k : OriginalReducedCoverIndex) → (Model j).Opens
  | none, none => ⊤
  | none, some k => excOpen k
  | some j, none => OriginalFinalMixedTriple.crossedOpen j
  | some j, some k => smoothOpen j k

abbrev Overlap (j k : OriginalReducedCoverIndex) := (overlap j k).toScheme

def leg (j k : OriginalReducedCoverIndex) : Overlap j k ⟶ Model j := (overlap j k).ι

instance leg_open (j k : OriginalReducedCoverIndex) : IsOpenImmersion (leg j k) :=
  inferInstanceAs (IsOpenImmersion (overlap j k).ι)

def pair : (j k : OriginalReducedCoverIndex) → Overlap j k ≅ Overlap k j
  | none, none => Iso.refl _
  | none, some k => finalPair k
  | some j, none => (finalPair j).symm
  | some j, some k => smoothPair j k

theorem pair_reverse (j k : OriginalReducedCoverIndex) : (pair j k).inv = (pair k j).hom := by
  cases j <;> cases k
  · rfl
  · rfl
  · rfl
  · exact OriginalFinalTransitionCocycles.smooth_reverse _ _

theorem pair_diagonal (j : OriginalReducedCoverIndex) : (pair j j).hom = 𝟙 _ := by
  cases j
  · rfl
  · exact OriginalFinalTransitionCocycles.smooth_diagonal _

theorem overlap_diagonal (j : OriginalReducedCoverIndex) : overlap j j = ⊤ := by
  cases j with
  | none => rfl
  | some j =>
    apply top_unique
    intro x _
    change (modelIso j).hom x ∈ OriginalSectorWholeGraph.originalW j j
    exact (OriginalSectorTripleDomains.membership_iff j j _).mpr
      ⟨OriginalSectorGlued.toOriginal j ((modelIso j).hom x), rfl⟩

instance leg_diagonal (j : OriginalReducedCoverIndex) : IsIso (leg j j) := by
  have h (U : (Model j).Opens) (hU : U = ⊤) : IsIso U.ι := by
    subst U
    exact (Scheme.topIso (Model j)).isIso_hom
  exact h _ (overlap_diagonal j)

theorem smooth_quadratic (j k : Fin 10) :
    (pair (some j) (some k)).hom ≫ leg (some k) (some j) ≫ toGlobalQuadratic (some k) =
      leg (some j) (some k) ≫ toGlobalQuadratic (some j) := by
  change (smoothPair j k).hom ≫ (smoothOpen k j).ι ≫ toGlobalQuadratic (some k) =
    (smoothOpen j k).ι ≫ toGlobalQuadratic (some j)
  rw [← modelIso_quadratic j, ← modelIso_quadratic k]
  simp only [smoothPair, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    OriginalFinalTransitionCocycles.smoothOpenIso_inv_ι_assoc, Iso.inv_hom_id_assoc, OriginalSectorOriginalBase.originalIso_quadratic]
  exact Scheme.Hom.preimageIso_hom_ι_assoc (modelIso j).hom
    (OriginalSectorWholeGraph.originalW j k) (OriginalSectorGlued.toGlobalQuadratic j)

theorem exceptional_quadratic (j : Fin 10) :
    (pair none (some j)).hom ≫ leg (some j) none ≫ toGlobalQuadratic (some j) =
      leg none (some j) ≫ toGlobalQuadratic none := by
  change (finalPair j).hom ≫ ((modelIso j).hom ⁻¹ᵁ
    (OriginalExceptionalTransitionExtension.toSmooth j).opensRange).ι ≫ toGlobalQuadratic (some j) =
      (excOpen j).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic
  rw [finalPair_leg_assoc, ← modelIso_quadratic j, Iso.inv_hom_id_assoc]
  exact OriginalExceptionalTransitionExtension.toSmooth_quadratic j

@[reassoc] theorem quadratic (j k : OriginalReducedCoverIndex) :
    (pair j k).hom ≫ leg k j ≫ toGlobalQuadratic k = leg j k ≫ toGlobalQuadratic j := by
  cases j with
  | none =>
    cases k with
    | none => exact Category.id_comp _
    | some k => exact exceptional_quadratic k
  | some j =>
    cases k with
    | some k => exact smooth_quadratic j k
    | none =>
      apply (cancel_epi (pair none (some j)).hom).mp
      rw [← pair_reverse none (some j), Iso.hom_inv_id_assoc, exceptional_quadratic]

@[reassoc] theorem original (j k : OriginalReducedCoverIndex) :
    (pair j k).hom ≫ leg k j ≫ toOriginal k = leg j k ≫ toOriginal j := by
  simpa only [toOriginal, Category.assoc] using quadratic_assoc j k originalPencilGlobalQuadraticProjection

@[reassoc] theorem parameter_agreement (j k : OriginalReducedCoverIndex) :
    (pair j k).hom ≫ leg k j ≫ parameter k = leg j k ≫ parameter j := by
  simpa only [parameter, Category.assoc] using quadratic_assoc j k originalPencilGlobalQuadraticParameter

end OriginalFinalGluePairs
end
end E11Paper1


