module

public import E11Paper1.OriginalMixedSmoothFace

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

namespace OriginalMixedSmoothFactor
open OriginalMixedSmoothFace (common character restrictCharacter)
open OriginalSectorFaces (chartCodes globalRays characterEquiv)
open OriginalCrossedSmoothAmbientBranches (selected)
open OriginalCrossedSmoothGraphBranches (i)
open OriginalSectorTripleFaceMaps (chartHom)
open OriginalSectorFaceRings (embedding_comp)
open OriginalSectorCartier (FaceRing)
open OriginalMixedActualBranch (eval eval_spec chartMap)
open OriginalMixedCoveredMonomials (rootUnit normal_form)
open OriginalMixedCoveredFace (CoveredFace coveredLeft coveredRight coveredLeft_raw coveredRight_raw)
open OriginalExceptionalActualFace (NormalizedCoveredFace atlasIndex boundaryFace actualSchemeIso actualRingIso globalFaceEquiv)
open OriginalExceptionalCoefficientPullback (rawProjection)
open OriginalExceptionalActualDescent (coverProjection)
open OriginalMixedRawFace (Face rays RingOf inclusion restrictHom left_subset right_subset)

private theorem chartHom_single (j : Fin 10) (c : Fin 15) (F : Finset OriginalSectorFaces.RayCode)
    (h : F ⊆ chartCodes j c) (m : UniversalSectorFan.Cone c) (a : ℂ) :
    ∃ z : UniversalSectorFan.dualMonoid (globalRays F),
      z.val = (characterEquiv j).symm m.val ∧
      chartHom j c F h (AddMonoidAlgebra.single m a) =
        AddMonoidAlgebra.single z (a * ↑((-1 : ℂˣ) ^ m.val 4)) := by
  let z := (OriginalSectorFaceRings.dual j c F h).symm
    (addSemigroupInclusion (UniversalSectorFan.faceData c (OriginalSectorFaceRings.weight j c F)) m)
  have hz : z.val = (characterEquiv j).symm m.val :=
    OriginalSectorFaceRings.dual_symm_value j c F h _
  refine ⟨z, hz, ?_⟩
  apply UniversalSectorFan.embed_injective (globalRays F)
  have he := RingHom.congr_fun (embedding_comp j c F h) (AddMonoidAlgebra.single m a)
  change UniversalSectorFan.embed (globalRays F) (chartHom j c F h (AddMonoidAlgebra.single m a)) =
      OriginalSectorSigned.toGlobal j
        (UniversalSectorFan.embed (UniversalSectorFan.rays c) (AddMonoidAlgebra.single m a)) at he
  rw [he, UniversalSectorFan.embed_single, OriginalSectorSigned.toGlobal_single, UniversalSectorFan.embed_single, hz]

def rawMap (a f b g : Fin 4) : CoveredFace a f b g ⟶ Face a f b g := pullback.snd _ _
def originalRoot (a f b g : Fin 4) : (Γ(CoveredFace a f b g, ⊤))ˣ :=
  rootUnit (coveredLeft a f b g ≫ coverProjection a f)

def monomials (a f b g : Fin 4) : Multiplicative (UniversalSectorFan.dualMonoid
    (globalRays (common a f b g))) →* Γ(CoveredFace a f b g, ⊤) where
  toFun z := eval (rawMap a f b g) (AddMonoidAlgebra.single
      (restrictCharacter a f b g z.toAdd) 1) * ↑(originalRoot a f b g ^ z.toAdd.val 4)
  map_one' := by
    change eval (rawMap a f b g) (AddMonoidAlgebra.single (restrictCharacter a f b g 0) 1) *
      ↑(originalRoot a f b g ^ (0 : ℤ)) = 1
    rw [map_zero, ← AddMonoidAlgebra.one_def, map_one, zpow_zero, Units.val_one, mul_one]
  map_mul' z w := by
    change eval (rawMap a f b g) (AddMonoidAlgebra.single (restrictCharacter a f b g (z.toAdd + w.toAdd)) 1) *
      ↑(originalRoot a f b g ^ (z.toAdd.val 4 + w.toAdd.val 4)) = _
    have hs : (AddMonoidAlgebra.single (restrictCharacter a f b g z.toAdd) (1 : ℂ)) *
        AddMonoidAlgebra.single (restrictCharacter a f b g w.toAdd) 1 =
        AddMonoidAlgebra.single (restrictCharacter a f b g z.toAdd + restrictCharacter a f b g w.toAdd) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    rw [map_add, ← hs, map_mul, zpow_add, Units.val_mul]
    ac_rfl

def faceHom (a f b g : Fin 4) : FaceRing (common a f b g) →+* Γ(CoveredFace a f b g, ⊤) :=
  AddMonoidAlgebra.liftNCRingHom
    ((eval (rawMap a f b g)).comp AddMonoidAlgebra.singleZeroRingHom)
    (monomials a f b g) (fun _ _ => Commute.all _ _)

theorem faceHom_single (a f b g : Fin 4)
    (z : UniversalSectorFan.dualMonoid (globalRays (common a f b g))) (c : ℂ) :
    faceHom a f b g (AddMonoidAlgebra.single z c) =
      eval (rawMap a f b g) (AddMonoidAlgebra.single (restrictCharacter a f b g z) c) *
        ↑(originalRoot a f b g ^ z.val 4) := by
  rw [faceHom, AddMonoidAlgebra.liftNCRingHom_single]
  change eval (rawMap a f b g) (AddMonoidAlgebra.single 0 c) *
      (eval (rawMap a f b g) (AddMonoidAlgebra.single (restrictCharacter a f b g z) 1) *
        ↑(originalRoot a f b g ^ z.val 4)) = _
  rw [← mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private theorem eval_raw_factor {X : Scheme} (k f : Fin 4) (S : Finset RefinedRay)
    (h : S ⊆ boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k f)))
    (u : X ⟶ Spec (CommRingCat.of (OriginalExceptionalActualCartierUnit.FaceRing k f)))
    (v : X ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (refinedFaceDualSemigroup S))))
    (hu : u ≫ (actualSchemeIso k f).hom = v ≫ Spec.map
      (CommRingCat.ofHom (restrictHom (atlasIndex k f) boundaryFace S h)))
    (m : OriginalExceptionalFaceLattice.exceptionalDual k f) (c : ℂ) :
    eval u (AddMonoidAlgebra.single m c) =
      eval v (AddMonoidAlgebra.single (inclusion h (globalFaceEquiv k f m)) c) := by
  let e := globalFaceEquiv k f
  let j := inclusion h
  let ρ := AddMonoidAlgebra.mapDomainRingHom ℂ (j.comp e.toAddMonoidHom)
  have he : (j.comp e.toAddMonoidHom).comp e.symm.toAddMonoidHom = j := by
    apply AddMonoidHom.ext
    intro x
    change j (e (e.symm x)) = j x
    rw [e.apply_symm_apply]
  have hρ : ρ.comp (actualRingIso k f).toRingHom =
      restrictHom (atlasIndex k f) boundaryFace S h := by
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

private theorem sign_sq (p : ℤ) : (-1 : ℂˣ)^p * (-1 : ℂˣ)^p = 1 := by
  rw [← zpow_add, show p + p = 2 * p by ring, zpow_mul, zpow_ofNat]
  simp [pow_two]

theorem eval_chart_factor (a f b g k d : Fin 4)
    (hchart : common a f b g ⊆ chartCodes (i k) (selected d))
    (hraw : rays a f b g ⊆ boundaryFace.image (e11AffineChartGlobalCell (atlasIndex k d)))
    (u : CoveredFace a f b g ⟶ NormalizedCoveredFace k d)
    (hu : (u ≫ rawProjection k d) ≫ (actualSchemeIso k d).hom = rawMap a f b g ≫
      Spec.map (CommRingCat.ofHom (restrictHom (atlasIndex k d) boundaryFace _ hraw)))
    (hr : u ≫ coverProjection k d = coveredLeft a f b g ≫ coverProjection a f) :
    eval (u ≫ chartMap k d) = (faceHom a f b g).comp (chartHom (i k) (selected d) (common a f b g) hchart) := by
  have hsingle (m : UniversalSectorFan.Cone (selected d)) (c : ℂ) :
      eval (u ≫ chartMap k d) (AddMonoidAlgebra.single m c) =
        faceHom a f b g (chartHom (i k) (selected d) (common a f b g) hchart (AddMonoidAlgebra.single m c)) := by
    obtain ⟨z,hz,hzmap⟩ := chartHom_single (i k) (selected d) _ hchart m c
    have hm : m.val = characterEquiv (i k) z.val := by rw [hz, AddEquiv.apply_symm_apply]
    let q := (-1 : ℂˣ) ^ m.val 4
    have hc : (c * (q : ℂ)) * (q : ℂ) = c := by
      rw [mul_assoc, ← Units.val_mul, show q * q = 1 from sign_sq _, Units.val_one, mul_one]
    have he := normal_form k d u m (c * (q : ℂ))
    change eval (u ≫ chartMap k d) (AddMonoidAlgebra.single m ((c * (q : ℂ)) * ↑q)) = _ at he
    rw [hc, hr] at he
    have hp : OriginalMixedSignedCharacters.rootPower m.val = z.val 4 := by
      rw [hm, OriginalMixedSignedCharacters.power_global]
    rw [he, hp, hzmap, faceHom_single]
    have hrawEq := eval_raw_factor k d _ hraw _ (rawMap a f b g) hu
      (OriginalMixedFaceCharacters.corrected k d m) (c * (q : ℂ))
    rw [hrawEq]
    have hchar : inclusion hraw (globalFaceEquiv k d (OriginalMixedFaceCharacters.corrected k d m)) =
        restrictCharacter a f b g z := by
      apply Subtype.ext
      change e11LocalToGlobalCharacter (OriginalMixedSignedCharacters.rawCharacter k m.val) = character z.val
      rw [hm, OriginalMixedSignedCharacters.raw_character_global]
      rfl
    rw [hchar]
    rfl
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    exact hsingle 0 c
  · intro m
    exact hsingle m 1

end OriginalMixedSmoothFactor
end
end E11Paper1

