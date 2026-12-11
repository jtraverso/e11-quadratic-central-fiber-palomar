module

public import E11Paper1.OriginalSmoothLaurentIso
public import E11Paper1.OriginalFinalLaurentFraction

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 550000

namespace OriginalSmoothLaurentBase
open OriginalFinalNormalizationCharts (Base Source ChartRing chart specIso rootMap targetOpen targetSections)
open OriginalFinalLaurentSections (torus sectorSections graphSections smoothSections)
open OriginalSectorGraphEmbeddings (Common embedding)
open OriginalSmoothLaurentReverse (toQuotient)

private abbrev q (i : Fin 10) := originalPencilChartParameter i.succ

private def raw (i : Fin 10) : OriginalPencilChartAlgebra i.succ →+* OriginalSectorGlued.ChartRing i 0 :=
  (OriginalSectorGlued.rawChartHom i 0).comp (originalPencilSmoothChartEquiv i).toRingHom

private theorem raw_parameter (i : Fin 10) : raw i (q i) = (OriginalSectorGlued.root i 0)^2 := by
  change OriginalSectorGlued.rawChartHom i 0
    (originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ)) = _
  rw [originalPencilSmoothChartEquiv_parameter]
  exact opIncPencilHom_parameter i _ _ _

private theorem root_relation (i : Fin 10) :
    (X^2 - C (q i)).eval₂ (raw i) (OriginalSectorGlued.root i 0) = 0 := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, raw_parameter, sub_self]

private abbrev graphLift (i : Fin 10) : ChartRing (some i) →+* OriginalSectorGlued.ChartRing i 0 :=
  AdjoinRoot.lift (raw i) (OriginalSectorGlued.root i 0) (root_relation i)

private theorem graphLift_rootMap (i : Fin 10) :
    (graphLift i).comp (rootMap (some i)) =
      principalParameterHom (OriginalSectorGlued.root i 0) := by
  apply Polynomial.ringHom_ext
  · intro a
    let p := originalPencilChartToParameterHom i.succ
    have hC : rootMap (some i) (C a) = AdjoinRoot.of (X^2 - C (q i)) (p (C a)) := by
      change (C a).eval₂ ((AdjoinRoot.of (X^2 - C (q i))).comp (p.comp C))
        (AdjoinRoot.root (X^2 - C (q i))) = _
      exact eval₂_C _ _
    change graphLift i (rootMap (some i) (C a)) = _
    rw [hC]
    change AdjoinRoot.lift (raw i) (OriginalSectorGlued.root i 0) (root_relation i)
      (AdjoinRoot.of _ (p (C a))) = _
    rw [AdjoinRoot.lift_of]
    have h := congrArg
      (fun f : ℂ[X] →+* OriginalPencilSmoothChartAlgebra i => f (C a))
      (originalPencilSmoothChartEquiv_over_complex_parameter i)
    change originalPencilSmoothChartEquiv i (p (C a)) = _ at h
    change OriginalSectorGlued.rawChartHom i 0 (originalPencilSmoothChartEquiv i (p (C a))) = _
    rw [h]
    have ha : originalPencilSmoothToParameterHom i (C a) =
        Ideal.Quotient.mk _ (C (MvPolynomial.C a)) := by
      simp [originalPencilSmoothToParameterHom]
    have hp : principalParameterHom (OriginalSectorGlued.root i 0) (C a) =
        algebraMap ℂ (OriginalSectorGlued.ChartRing i 0) a := by
      change (C a).eval₂ (algebraMap ℂ (OriginalSectorGlued.ChartRing i 0))
        (OriginalSectorGlued.root i 0) = _
      exact eval₂_C _ _
    change OriginalSectorGlued.rawChartHom i 0 (originalPencilSmoothToParameterHom i (C a)) =
      principalParameterHom (OriginalSectorGlued.root i 0) (C a)
    rw [ha, hp]
    exact (opIncPencilHom_coefficient i _ _ _ (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C _ _ _)
  · change graphLift i (quadraticRootParameterHom _ (q i) X) = _
    rw [quadraticRootParameterHom_X]
    change AdjoinRoot.lift (raw i) (OriginalSectorGlued.root i 0) (root_relation i)
      (AdjoinRoot.root _) = _
    rw [AdjoinRoot.lift_root]
    change _ = (principalParameterHom (OriginalSectorGlued.root i 0)) X
    simp [principalParameterHom]

private def pullbackMap (i : Fin 10) :
    Spec (ChartRing (some i)) ⟶ OriginalPencilGlobalQuadraticChart i.succ :=
  (specIso (some i)).hom ≫ (originalReducedQuadraticSmoothIso i).hom

private theorem pullbackMap_eq (i : Fin 10) :
    pullbackMap i = (OriginalFinalNormalizationCharts.smoothPullback i).isoPullback.hom := by
  let e := (OriginalFinalNormalizationCharts.smoothPullback i).isoPullback
  let f := originalReducedQuadraticSmoothIso i
  change (e.hom ≫ f.inv) ≫ f.hom = e.hom
  exact (Category.assoc e.hom f.inv f.hom).trans
    ((congrArg (fun m => e.hom ≫ m) f.inv_hom_id).trans (Category.comp_id e.hom))

@[reassoc] private theorem pullbackMap_fst (i : Fin 10) :
    pullbackMap i ≫ pullback.fst (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C (q i)))) := by
  exact (congrArg (fun m => m ≫ pullback.fst (originalPencilChartToParameterSpec i.succ)
    bZeroIncidenceSquareParameter) (pullbackMap_eq i)).trans
    (OriginalFinalNormalizationCharts.smoothPullback i).isoPullback_hom_fst

@[reassoc] private theorem pullbackMap_snd (i : Fin 10) :
    pullbackMap i ≫ pullback.snd (originalPencilChartToParameterSpec i.succ)
      bZeroIncidenceSquareParameter = Spec.map (CommRingCat.ofHom (rootMap (some i))) := by
  exact (congrArg (fun m => m ≫ pullback.snd (originalPencilChartToParameterSpec i.succ)
    bZeroIncidenceSquareParameter) (pullbackMap_eq i)).trans
    (OriginalFinalNormalizationCharts.smoothPullback i).isoPullback_hom_snd

private theorem chart_pullbackMap (i : Fin 10) :
    pullbackMap i ≫ originalPencilGlobalQuadraticChartι i.succ = chart (some i) := by
  rw [pullbackMap, Category.assoc, originalReducedQuadraticSmoothIso_chart]
  rfl

@[reassoc] private theorem graph_chart_over_pullback (i : Fin 10) :
    Spec.map (CommRingCat.ofHom (graphLift i)) ≫ pullbackMap i =
      OriginalSectorGlued.chart i 0 ≫ OriginalSectorGlued.toQuadraticChart i := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackMap_fst, Category.assoc, OriginalSectorGlued.toQuadraticChart_fst,
      OriginalSectorGlued.toOriginal, OriginalSectorGlued.chart_toRawOriginal_assoc]
    have h : (graphLift i).comp (AdjoinRoot.of (X^2 - C (q i))) = raw i := by
      apply RingHom.ext
      intro x
      exact AdjoinRoot.lift_of (root_relation i)
    let f : ChartRing (some i) →+* OriginalSectorGlued.ChartRing i 0 := graphLift i
    let g : OriginalPencilChartAlgebra i.succ →+* ChartRing (some i) := AdjoinRoot.of (X ^ 2 - C (q i))
    let a := OriginalSectorGlued.rawChartHom i 0
    let b := (originalPencilSmoothChartEquiv i).toRingHom
    exact (Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)).symm.trans
      ((congrArg (fun m : OriginalPencilChartAlgebra i.succ →+* OriginalSectorGlued.ChartRing i 0 =>
        Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i.succ)
          (S := OriginalSectorGlued.ChartRing i 0) m)) h).trans
        (Spec.map_comp (CommRingCat.ofHom b) (CommRingCat.ofHom a)))
  · rw [Category.assoc, pullbackMap_snd, Category.assoc, OriginalSectorGlued.toQuadraticChart_snd,
      OriginalSectorGlued.chart_parameter, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      graphLift_rootMap]

/-- The Laurent chart maps to the original quadratic family by the same
morphism as the torus of the glued model. -/
theorem torus_over_original (i : Fin 10) :
    torus i ≫ OriginalSectorGlued.toGlobalQuadratic i =
      Spec.map (CommRingCat.ofHom (toQuotient i)) ≫ chart (some i) := by
  calc
    _ = Spec.map (CommRingCat.ofHom (embedding i 0)) ≫
        ((Spec.map (CommRingCat.ofHom (graphLift i)) ≫ pullbackMap i) ≫
          originalPencilGlobalQuadraticChartι i.succ) := by
      simp only [torus, OriginalSectorGlued.toGlobalQuadratic, graph_chart_over_pullback_assoc,
        Category.assoc]
    _ = _ := by
      rw [Category.assoc, chart_pullbackMap, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl

private theorem sectorSections_appLE (j : OriginalReducedCoverIndex) :
    ∃ h : (⊤ : (OriginalFinalSectors.Model j).Opens) ≤
        OriginalFinalGlobalGlue.ι j ⁻¹ᵁ (OriginalFinalGlobalGlue.toGlobalQuadratic ⁻¹ᵁ targetOpen j),
      (sectorSections j).hom = (OriginalFinalGlobalGlue.ι j).appLE _ ⊤ h := by
  unfold sectorSections
  rw [Iso.trans_hom, Scheme.Hom.appIso_hom']
  exact ⟨_, Scheme.Hom.map_appLE _ _ _⟩

private theorem same_appLE {X Y : Scheme} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

def baseToLaurent (i : Fin 10) : Base (some i) ⟶ CommRingCat.of Common :=
  OriginalFinalGlobalGlue.toGlobalQuadratic.app (targetOpen (some i)) ≫ smoothSections i

private theorem baseToLaurent_eq (i : Fin 10) :
    baseToLaurent i = ((chart (some i)).appIso ⊤).hom ≫
      (Spec.map (CommRingCat.ofHom (toQuotient i))).appTop ≫ (Scheme.ΓSpecIso _).hom := by
  let j : OriginalReducedCoverIndex := some i
  let f := torus i ≫ (OriginalFinalSectorGraphTransport.modelIso i).inv
  let k := OriginalFinalGlobalGlue.ι j
  let g := OriginalFinalGlobalGlue.toGlobalQuadratic
  let U := targetOpen j
  let c := chart j
  let s := Spec.map (CommRingCat.ofHom (toQuotient i))
  have hmodel : (OriginalFinalSectorGraphTransport.modelIso i).inv ≫ OriginalFinalSectors.toGlobalQuadratic j =
      OriginalSectorGlued.toGlobalQuadratic i := by
    rw [← OriginalFinalSectorGraphTransport.modelIso_quadratic i, Iso.inv_hom_id_assoc]
  have hgeom : f ≫ (k ≫ g) = s ≫ c := by
    dsimp only [f, k, g]
    rw [OriginalFinalGlobalGlue.ι_toGlobalQuadratic, Category.assoc, hmodel]
    exact torus_over_original i
  obtain ⟨hk, ek⟩ := sectorSections_appLE j
  have hleft := Scheme.Hom.appLE_comp_appLE_assoc f k _ ⊤ ⊤ hk (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl)
    (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  have hright := Scheme.Hom.appLE_comp_appLE_assoc s c U ⊤ ⊤
    (Scheme.Hom.preimage_image_eq c ⊤).ge (show ⊤ ≤ s ⁻¹ᵁ ⊤ from le_rfl)
    (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  change g.app U ≫ smoothSections i = (c.appIso ⊤).hom ≫ s.appTop ≫ (Scheme.ΓSpecIso _).hom
  simp only [smoothSections, graphSections]
  rw [← Scheme.Hom.comp_appTop_assoc, ek, Scheme.Hom.appIso_hom']
  change g.app U ≫ k.appLE (g ⁻¹ᵁ U) ⊤ hk ≫ f.appTop ≫ (Scheme.ΓSpecIso _).hom =
    c.appLE U ⊤ (Scheme.Hom.preimage_image_eq c ⊤).ge ≫ s.appTop ≫ (Scheme.ΓSpecIso _).hom
  have hf : f.appTop = f.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE f
  have hs : s.appTop = s.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE s
  rw [hf, hs, hleft, hright]
  let hF : ⊤ ≤ (f ≫ k) ⁻¹ᵁ (g ⁻¹ᵁ U) :=
    (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl).trans ((TopologicalSpace.Opens.map f.base).map (homOfLE hk)).le
  let hS : ⊤ ≤ (s ≫ c) ⁻¹ᵁ U := (show ⊤ ≤ s ⁻¹ᵁ ⊤ from le_rfl).trans
    ((TopologicalSpace.Opens.map s.base).map (homOfLE (Scheme.Hom.preimage_image_eq c ⊤).ge)).le
  let finish := (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  exact (Scheme.Hom.comp_appLE_assoc (f ≫ k) g U ⊤ hF finish).symm.trans
    (congrArg (fun t => t ≫ finish) (same_appLE ((Category.assoc f k g).trans hgeom) U ⊤ hF hS))

/-- The localization map agrees with the map on the original base sections
induced by the glued global model. -/
theorem base_map (i : Fin 10) :
    (targetSections (some i)).hom ≫ baseToLaurent i = CommRingCat.ofHom (toQuotient i) := by
  rw [baseToLaurent_eq]
  let e := (chart (some i)).appIso ⊤
  let u := Scheme.ΓSpecIso (ChartRing (some i))
  let f := CommRingCat.ofHom (toQuotient i)
  let tail := (Spec.map f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  change (u.inv ≫ e.inv) ≫ e.hom ≫ tail = f
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t => u.inv ≫ t) (e.inv_hom_id_assoc tail)).trans
      ((congrArg (fun t => u.inv ≫ t) (Scheme.ΓSpecIso_naturality f)).trans
        (u.inv_hom_id_assoc f)))

def baseEquiv (i : Fin 10) : ChartRing (some i) ≃+* Base (some i) :=
  (targetSections (some i)).commRingCatIsoToRingEquiv

def denominators (i : Fin 10) : Submonoid (Base (some i)) :=
  (Submonoid.powers (OriginalSmoothTargetDenominator.denominator i)).map (baseEquiv i).toRingHom

theorem denominators_regular (i : Fin 10) : denominators i ≤ nonZeroDivisors (Base (some i)) := by
  have h : Submonoid.powers (OriginalSmoothTargetDenominator.denominator i) ≤
      nonZeroDivisors (ChartRing (some i)) :=
    (Submonoid.powers_le.mpr (OriginalSmoothTargetDenominator.denominator_regular i).mem_nonZeroDivisors)
  rintro _ ⟨y, hy, rfl⟩
  rw [← MulEquivClass.map_nonZeroDivisors (baseEquiv i)]
  exact ⟨y, h hy, rfl⟩

theorem isLocalization (i : Fin 10) : IsLocalization (denominators i) Common := by
  let e := baseEquiv i
  letI : Algebra (ChartRing (some i)) Common :=
    ((algebraMap (Base (some i)) Common).comp e.toRingHom).toAlgebra
  let a : OriginalSmoothTargetLocalization.Local i ≃ₐ[ChartRing (some i)] Common :=
    { OriginalSmoothLaurentIso.equiv i with
      commutes' := fun x => by
        change OriginalSmoothLaurentReverse.fromLocal i (OriginalSmoothTargetLocalization.localMap i x) =
          (algebraMap (Base (some i)) Common) (e x)
        rw [OriginalSmoothLaurentReverse.fromLocal_on_target]
        exact (congrArg (fun f : ChartRing (some i) ⟶ CommRingCat.of Common => f x)
          (base_map i)).symm }
  let M := Submonoid.powers (OriginalSmoothTargetDenominator.denominator i)
  haveI : IsLocalization M Common := IsLocalization.isLocalization_of_algEquiv M a
  have h := IsLocalization.isLocalization_of_base_ringEquiv M Common e
  have hAlg : ((algebraMap (ChartRing (some i)) Common).comp e.symm.toRingHom).toAlgebra =
      (inferInstance : Algebra (Base (some i)) Common) := by
    apply Algebra.algebra_ext
    intro x
    change (algebraMap (Base (some i)) Common) (e (e.symm x)) = _
    rw [e.apply_symm_apply]
  exact Eq.mp (congrArg (fun a : Algebra (Base (some i)) Common =>
    @IsLocalization _ _ (denominators i) Common _ a) hAlg) h

/-- The actual source sections of the ten smooth sectors embed in the total
fraction rings of the original base sections. -/
def sectionEmbedding (i : Fin 10) : Source (some i) →ₐ[Base (some i)] FractionRing (Base (some i)) := by
  letI := isLocalization i
  exact OriginalFinalLaurentFraction.sectionEmbedding i (denominators i) (denominators_regular i)

theorem sectionEmbedding_injective (i : Fin 10) : Function.Injective (sectionEmbedding i) := by
  letI := isLocalization i
  exact OriginalFinalLaurentFraction.sectionEmbedding_injective i (denominators i) (denominators_regular i)


end OriginalSmoothLaurentBase
end
end E11Paper1
