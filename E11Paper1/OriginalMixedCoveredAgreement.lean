module

public import E11Paper1.OriginalMixedCoveredMonomials

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace OriginalMixedCoveredAgreement
open OriginalMixedActualBranch (eval eval_spec chartMap)
open OriginalMixedCoveredMonomials (normal_form rootUnit)
open OriginalMixedFaceCharacters (corrected restrictLeft restrictRight monomial_agreement)
open OriginalMixedRawFace (Face RingOf toRaw rays inclusion left_subset right_subset restrictHom)
open OriginalMixedCoveredFace (CoveredFace coveredLeft coveredRight coveredLeft_raw coveredRight_raw)
open OriginalExceptionalActualFace (actualSchemeIso actualRingIso atlasIndex boundaryFace globalFaceEquiv)
open OriginalExceptionalActualCartierUnit (FaceRing)
open OriginalExceptionalCoefficientPullback (rawProjection)
open OriginalExceptionalActualDescent (coverProjection)
open OriginalCrossedSmoothAmbientBranches (L selected)
open OriginalMixedSignedCharacters (rootPower power_global)

private theorem eval_restrict {X : Scheme} (k f : Fin 4) (S : Finset RefinedRay)
    (h : S ⊆ boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k f)))
    (u : X ⟶ Spec (CommRingCat.of (FaceRing k f)))
    (v : X ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (refinedFaceDualSemigroup S))))
    (hu : u ≫ (actualSchemeIso k f).hom = v ≫ Spec.map
      (CommRingCat.ofHom (restrictHom (atlasIndex k f) boundaryFace S h)))
    (m : OriginalExceptionalFaceLattice.exceptionalDual k f) (c : ℂ) :
    eval u (AddMonoidAlgebra.single m c) =
      eval v (AddMonoidAlgebra.single (inclusion h (globalFaceEquiv k f m)) c) := by
  let ρ := AddMonoidAlgebra.mapDomainRingHom ℂ
    ((inclusion h).comp (globalFaceEquiv k f).toAddMonoidHom)
  have hρ : (ρ.comp (actualRingIso k f).toRingHom) =
      restrictHom (atlasIndex k f) boundaryFace S h := by
    let e := globalFaceEquiv k f
    let j := inclusion h
    have he : (j.comp e.toAddMonoidHom).comp e.symm.toAddMonoidHom = j := by
      apply AddMonoidHom.ext
      intro x
      change j (e (e.symm x)) = j x
      rw [e.apply_symm_apply]
    change ρ.comp ((AddMonoidAlgebra.mapDomainRingHom ℂ e.symm.toAddMonoidHom).comp
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace).toRingHom) =
      (AddMonoidAlgebra.mapDomainRingHom ℂ j).comp _
    rw [← RingHom.comp_assoc]
    unfold ρ
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    exact congrArg (fun q => (AddMonoidAlgebra.mapDomainRingHom ℂ q).comp
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace).toRingHom) he
  have hu' : u = v ≫ Spec.map (CommRingCat.ofHom ρ) := by
    apply (cancel_mono (actualSchemeIso k f).hom).mp
    rw [hu, Category.assoc]
    change _ = v ≫ Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (actualRingIso k f).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ]
  rw [hu', eval_spec, RingHom.comp_apply]
  change eval v (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m c)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

/-- Evaluation agrees on every pair of local monomials representing the same
global character. The functions live on the actual full covered intersection. -/
theorem eval_agreement (a f b g : Fin 4) (z : L) (c : ℂ)
    (m : UniversalSectorFan.Cone (selected f)) (n : UniversalSectorFan.Cone (selected g))
    (hm : m.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor a) z)
    (hn : n.val = OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor b) z) :
    eval (coveredLeft a f b g ≫ chartMap a f)
      (AddMonoidAlgebra.single m (c * ↑((-1 : ℂˣ) ^ m.val 4))) =
    eval (coveredRight a f b g ≫ chartMap b g)
      (AddMonoidAlgebra.single n (c * ↑((-1 : ℂˣ) ^ n.val 4))) := by
  rw [normal_form, normal_form]
  have hp : rootPower m.val = rootPower n.val := by rw [hm, hn, power_global, power_global]
  rw [hp, OriginalMixedCoveredUnits.root_projection_agreement]
  let v : CoveredFace a f b g ⟶ Face a f b g := pullback.snd _ _
  have hl : (coveredLeft a f b g ≫ rawProjection a f) ≫ (actualSchemeIso a f).hom =
      v ≫ OriginalMixedRawFace.left a f b g := by
    rw [Category.assoc]
    exact coveredLeft_raw a f b g
  have hr : (coveredRight a f b g ≫ rawProjection b g) ≫ (actualSchemeIso b g).hom =
      v ≫ OriginalMixedRawFace.right a f b g := by
    rw [Category.assoc]
    exact coveredRight_raw a f b g
  have hleft : eval (coveredLeft a f b g ≫ rawProjection a f)
      (AddMonoidAlgebra.single (corrected a f m) c) =
      eval v (AddMonoidAlgebra.single (restrictLeft a f b g m) c) :=
    eval_restrict a f (rays a f b g) (left_subset a f b g _ Finset.inter_subset_left) _ v hl _ c
  have hright : eval (coveredRight a f b g ≫ rawProjection b g)
      (AddMonoidAlgebra.single (corrected b g n) c) =
      eval v (AddMonoidAlgebra.single (restrictRight a f b g n) c) :=
    eval_restrict b g (rays a f b g) (right_subset a f b g _ Finset.inter_subset_left) _ v hr _ c
  rw [hleft, hright, monomial_agreement a f b g z c m n hm hn]

end OriginalMixedCoveredAgreement
end
end E11Paper1


