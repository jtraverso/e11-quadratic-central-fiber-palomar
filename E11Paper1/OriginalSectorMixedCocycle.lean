module

public import E11Paper1.OriginalMixedSmoothFactor

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

namespace OriginalSectorMixedCocycle
open OriginalMixedSmoothFace (common restricted)
open OriginalMixedSmoothFactor (rawMap faceHom eval_chart_factor)
open OriginalMixedActualBranch (eval eval_spec chartMap chartMap_ambient)
open OriginalMixedCoveredFace (CoveredFace coveredLeft coveredRight coveredIso coveredIso_fst coveredIso_snd)
open OriginalCrossedSmoothAmbientBranches (selected)
open OriginalCrossedSmoothGraphBranches (i)
open OriginalMixedRawFace (rays left_subset right_subset)
open OriginalExceptionalActualFace (atlasIndex boundaryFace)
open OriginalExceptionalActualDescent (coverProjection)
open OriginalSectorMixedTripleRoutes (first direct viaSmooth)
open OriginalSectorMixedIntersections (coveredMap)
open OriginalSectorWholeGraph (originalW originalIso)
open OriginalCrossedActualIntersectionDescent (coveredSmoothMap)

private theorem eval_toSpec {X : Scheme} {R : Type} [CommRing R]
    (u : X ⟶ Spec (CommRingCat.of R)) :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (eval u)) = u := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ u.appTop) = u
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
  have h : (Spec (CommRingCat.of R)).toSpecΓ =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom :=
    Scheme.isoSpec_Spec_hom (CommRingCat.of R)
  rw [h, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

def commonMap (a f b g : Fin 4) : CoveredFace a f b g ⟶
    Spec (CommRingCat.of (OriginalSectorCartier.FaceRing (common a f b g))) :=
  (CoveredFace a f b g).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (faceHom a f b g))

theorem left_ambient (a f b g : Fin 4) :
    coveredLeft a f b g ≫ coveredSmoothMap a f ≫ OriginalSectorGlued.projection (i a) =
    commonMap a f b g ≫ OriginalSectorTripleFaceMaps.chartMap (i a) (selected f)
      (common a f b g) Finset.inter_subset_left := by
  have h := eval_chart_factor a f b g a f Finset.inter_subset_left
    (left_subset a f b g boundaryFace Finset.inter_subset_left) (coveredLeft a f b g)
    (by rw [Category.assoc]; exact OriginalMixedCoveredFace.coveredLeft_raw a f b g) rfl
  rw [← chartMap_ambient, ← Category.assoc, ← eval_toSpec (coveredLeft a f b g ≫ chartMap a f), h]
  unfold commonMap OriginalSectorTripleFaceMaps.chartMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]

theorem right_ambient (a f b g : Fin 4) :
    coveredRight a f b g ≫ coveredSmoothMap b g ≫ OriginalSectorGlued.projection (i b) =
    commonMap a f b g ≫ OriginalSectorTripleFaceMaps.chartMap (i b) (selected g)
      (common a f b g) Finset.inter_subset_right := by
  have h := eval_chart_factor a f b g b g Finset.inter_subset_right
    (right_subset a f b g boundaryFace Finset.inter_subset_left) (coveredRight a f b g)
    (by rw [Category.assoc]; exact OriginalMixedCoveredFace.coveredRight_raw a f b g)
    (OriginalMixedCoveredUnits.root_projection_agreement a f b g).symm
  rw [← chartMap_ambient, ← Category.assoc, ← eval_toSpec (coveredRight a f b g ≫ chartMap b g), h]
  unfold commonMap OriginalSectorTripleFaceMaps.chartMap
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]

theorem covered_agreement (a f b g : Fin 4) :
    coveredMap a f b g ≫ direct a b = coveredMap a f b g ≫ viaSmooth a b := by
  let X := CoveredFace a f b g
  let cut : X ⟶ (OriginalSectorMixedTripleRoutes.domain a b).toScheme :=
    (coveredIso a f b g).hom ≫ coveredMap a f b g
  let F := common a f b g
  let fac := commonMap a f b g
  let pair := OriginalSectorTripleFaceMaps.toPair (i a) (i b) (selected f) F (restricted a f b g)
  have hs : (cut ≫ first a b) ≫ (originalW (i a) (i b)).ι ≫ OriginalSectorGlued.projection (i a) =
      (fac ≫ pair) ≫ (OriginalSectorWholeAmbient.W (i a) (i b)).ι := by
    calc
      _ = coveredLeft a f b g ≫ coveredSmoothMap a f ≫ OriginalSectorGlued.projection (i a) := by
        have h := congrArg (fun t => (coveredIso a f b g).hom ≫ t ≫
          OriginalSectorGlued.projection (i a)) (OriginalSectorMixedIntersections.covered_first a f b g)
        simpa only [cut, Category.assoc, OriginalMixedCoveredFace.coveredIso_fst_assoc] using h
      _ = _ := by rw [left_ambient, Category.assoc, OriginalSectorTripleFaceMaps.toPair_source]
  have ht := OriginalSectorSmoothCocycle.projected_leg (i a) (i b) (cut ≫ first a b) (fac ≫ pair) hs
  have hd : cut ≫ direct a b ≫ OriginalSectorGlued.projection (i b) =
      fac ≫ OriginalSectorTripleFaceMaps.chartMap (i b) (selected g) F Finset.inter_subset_right := by
    have h := congrArg (fun t => (coveredIso a f b g).hom ≫ t ≫
      OriginalSectorGlued.projection (i b)) (OriginalSectorMixedIntersections.covered_direct a f b g)
    rw [← right_ambient]
    simpa only [cut, Category.assoc, OriginalMixedCoveredFace.coveredIso_snd_assoc] using h
  have hc := OriginalSectorTripleFaceMaps.chart_independent (i b)
    (OriginalSectorFaces.matchingChart (i a) (i b) (selected f)) (selected g) F
    ((restricted a f b g).trans (OriginalSectorFaceChartMaps.target_subset (i a) (i b) (selected f)))
    Finset.inter_subset_right
  apply (cancel_epi (coveredIso a f b g).hom).mp
  apply (cancel_mono (OriginalSectorGlued.projection (i b))).mp
  change ((coveredIso a f b g).hom ≫ (coveredMap a f b g ≫ direct a b)) ≫ _ =
    ((coveredIso a f b g).hom ≫ (coveredMap a f b g ≫ viaSmooth a b)) ≫ _
  rw [← Category.assoc (coveredIso a f b g).hom, ← Category.assoc (coveredIso a f b g).hom]
  change (cut ≫ direct a b) ≫ _ = (cut ≫ viaSmooth a b) ≫ _
  simp only [viaSmooth, Category.assoc] at ht ⊢
  rw [hd, ht, OriginalSectorTripleFaceMaps.toPair_target, hc]

theorem cocycle (a b : Fin 4) : direct a b = viaSmooth a b :=
  (OriginalSectorMixedIntersections.agreement_iff a b).mpr (fun f g => covered_agreement a f b g)

end OriginalSectorMixedCocycle
end
end E11Paper1



