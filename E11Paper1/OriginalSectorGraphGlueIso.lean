module

public import E11Paper1.OriginalSectorWholeGraphComparisons

@[expose] public section

/-! Identify the quotient atlas with the ACTUAL glued graph zero locus.
Both inverse maps are glued on all points of the unchanged affine charts. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorGraphGlue

abbrev ambient := UniversalSectorFan.input
abbrev graph (i : Fin 10) := OriginalSectorGraphEmbeddings.input i

local instance ambientChartCommRing (c : Fin 15) : CommRing (ambient.A c) :=
  ambient.instA c

local instance ambientChartOpenImmersion (c : Fin 15) : IsOpenImmersion (ambient.ι c) :=
  ambient.ι_isOpenImmersion c

local instance graphChartCommRing (i : Fin 10) (c : Fin 15) : CommRing ((graph i).A c) :=
  (graph i).instA c

local instance ambientOverlapAlgebra (c d : Fin 15) :
    Algebra (ambient.A c) (ambient.Ov c d) :=
  inferInstanceAs (Algebra (ambient.A c) (Localization.Away (ambient.g c d)))

local instance graphOverlapAlgebra (i : Fin 10) (c d : Fin 15) :
    Algebra ((graph i).A c) ((graph i).Ov c d) :=
  inferInstanceAs (Algebra ((graph i).A c) (Localization.Away ((graph i).g c d)))

local instance graphOverlapOpenImmersion (i : Fin 10) (c d : Fin 15) :
    IsOpenImmersion ((graph i).f c d) := (graph i).f_isOpenImmersion c d
abbrev quotientChart (i : Fin 10) (c : Fin 15) :
    UniversalSectorFan.A c →+* OriginalSectorGlued.ChartRing i c :=
  Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})

instance (i : Fin 10) (c : Fin 15) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (quotientChart i c))) := by
  exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (quotientChart i c))
    Ideal.Quotient.mk_surjective

def locMap (i : Fin 10) (c d : Fin 15) : ambient.Ov c d →+* (graph i).Ov c d :=
  Localization.awayMap (quotientChart i c) (ambient.g c d)

theorem locMap_base (i : Fin 10) (c d : Fin 15) (a : UniversalSectorFan.A c) :
    locMap i c d (algebraMap (ambient.A c) (ambient.Ov c d) a) =
      algebraMap ((graph i).A c) ((graph i).Ov c d) (quotientChart i c a) :=
  KGlueQuotient.awayMap_base (quotientChart i c) (ambient.g c d) a

theorem locMap_common (i : Fin 10) (c d : Fin 15) :
    ((graph i).loc2 c d).comp (locMap i c d) =
      (OriginalSectorGraphEmbeddings.quotientLocal i).comp (ambient.loc2 c d) := by
  symm
  exact KGlueQuotient.loc_commutes (quotientChart i c) (ambient.φ c)
    ((graph i).φ c) (OriginalSectorGraphEmbeddings.quotientLocal i)
    (by
      apply RingHom.ext
      intro a
      exact (OriginalSectorGraphEmbeddings.embedding_mk i c a).symm)
    (ambient.g c d) (ambient.g_unit c d) ((graph i).g_unit c d)

theorem locMap_transition (i : Fin 10) (c d : Fin 15) (a : UniversalSectorFan.A d) :
    (graph i).tau c d (algebraMap ((graph i).A d) ((graph i).Ov d c) (quotientChart i d a)) =
      locMap i c d (ambient.tau c d (algebraMap (ambient.A d) (ambient.Ov d c) a)) := by
  apply (graph i).loc2_injective c d
  erw [KGlueInput.loc2_tau, KGlueInput.loc2_algebraMap]
  have h := RingHom.congr_fun (locMap_common i c d)
    (ambient.tau c d (algebraMap (ambient.A d) (ambient.Ov d c) a))
  change (graph i).loc2 c d (locMap i c d
    (ambient.tau c d (algebraMap (ambient.A d) (ambient.Ov d c) a))) =
      OriginalSectorGraphEmbeddings.quotientLocal i
        (ambient.loc2 c d (ambient.tau c d (algebraMap (ambient.A d) (ambient.Ov d c) a))) at h
  erw [KGlueInput.loc2_tau, KGlueInput.loc2_algebraMap] at h
  exact (OriginalSectorGraphEmbeddings.embedding_mk i d a).trans h.symm

@[reassoc]
theorem left_square (i : Fin 10) (c d : Fin 15) :
    (graph i).f c d ≫ Spec.map (CommRingCat.ofHom (quotientChart i c)) =
      Spec.map (CommRingCat.ofHom (locMap i c d)) ≫ ambient.f c d := by
  simp only [KGlueInput.f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (locMap_base i c d a).symm

@[reassoc]
theorem right_square (i : Fin 10) (c d : Fin 15) :
    (graph i).t c d ≫ (graph i).f d c ≫ Spec.map (CommRingCat.ofHom (quotientChart i d)) =
      Spec.map (CommRingCat.ofHom (locMap i c d)) ≫ ambient.t c d ≫ ambient.f d c := by
  simp only [KGlueInput.t, KGlueInput.f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact locMap_transition i c d a

theorem chart_compatible (i : Fin 10) (c d : Fin 15) :
    (graph i).f c d ≫ OriginalSectorGlued.chart i c =
      ((graph i).t c d ≫ (graph i).f d c) ≫ OriginalSectorGlued.chart i d := by
  apply (cancel_mono (OriginalSectorGlued.projection i)).mp
  have hc := OriginalSectorGlued.chart_projection i c
  have hd := OriginalSectorGlued.chart_projection i d
  have hglue := congrArg (fun f => Spec.map (CommRingCat.ofHom (locMap i c d)) ≫ f)
    (ambient.glue_condition c d).symm
  have h := (left_square_assoc i c d (ambient.ι c)).trans
    (hglue.trans (right_square_assoc i c d (ambient.ι d)).symm)
  calc
    _ = (graph i).f c d ≫ (OriginalSectorGlued.chart i c ≫ OriginalSectorGlued.projection i) :=
      Category.assoc _ _ _
    _ = (graph i).f c d ≫ Spec.map (CommRingCat.ofHom (quotientChart i c)) ≫ ambient.ι c :=
      congrArg (fun f => (graph i).f c d ≫ f) hc
    _ = (graph i).t c d ≫ (graph i).f d c ≫
        Spec.map (CommRingCat.ofHom (quotientChart i d)) ≫ ambient.ι d := h
    _ = _ := ((Category.assoc ((graph i).t c d) ((graph i).f d c) _).symm.trans
      ((congrArg (fun f => ((graph i).t c d ≫ (graph i).f d c) ≫ f) hd.symm).trans
        (Category.assoc _ _ _).symm))

def hom (i : Fin 10) : (graph i).glued ⟶ OriginalSectorGlued.Model i :=
  glueCompatibleMorphisms (graph i).glueData (OriginalSectorGlued.chart i) (chart_compatible i)

@[reassoc]
theorem chart_hom (i : Fin 10) (c : Fin 15) :
    (graph i).ι c ≫ hom i = OriginalSectorGlued.chart i c :=
  ι_glueCompatibleMorphisms (graph i).glueData _ _ c

theorem inverse_chart_compatible (i : Fin 10) {Y : Scheme} (c d : Fin 15)
    (a : Y ⟶ Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)))
    (b : Y ⟶ Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i d)))
    (h : a ≫ OriginalSectorGlued.chart i c = b ≫ OriginalSectorGlued.chart i d) :
    a ≫ (graph i).ι c = b ≫ (graph i).ι d := by
  have hp := congrArg (fun f => f ≫ OriginalSectorGlued.projection i) h
  simp only [Category.assoc, OriginalSectorGlued.chart_projection] at hp
  change (a ≫ Spec.map (CommRingCat.ofHom (quotientChart i c))) ≫ ambient.ι c =
    (b ≫ Spec.map (CommRingCat.ofHom (quotientChart i d))) ≫ ambient.ι d at hp
  let m := (ambient.overlap_isPullback c d).lift _ _ hp
  have hm : m ≫ ambient.f c d = a ≫ Spec.map (CommRingCat.ofHom (quotientChart i c)) :=
    (ambient.overlap_isPullback c d).lift_fst _ _ hp
  have hr : Set.range a ⊆ Set.range ((graph i).f c d) := by
    rintro _ ⟨y, rfl⟩
    change a y ∈ Set.range (localizationAwaySpecι ((graph i).A c) ((graph i).g c d))
    rw [range_localizationAwaySpecι]
    change (graph i).g c d ∉ (a y).asIdeal
    have hy : Spec.map (CommRingCat.ofHom (quotientChart i c)) (a y) ∈
        Set.range (localizationAwaySpecι (ambient.A c) (ambient.g c d)) := by
      refine ⟨m y, ?_⟩
      exact congrArg (fun f => f y) hm
    rw [range_localizationAwaySpecι] at hy
    change quotientChart i c (ambient.g c d) ∉ (a y).asIdeal at hy
    exact hy
  letI : IsOpenImmersion ((graph i).f c d) := graphOverlapOpenImmersion i c d
  let n := IsOpenImmersion.lift ((graph i).f c d) a hr
  have hn : n ≫ (graph i).f c d = a := IsOpenImmersion.lift_fac ((graph i).f c d) a hr
  have hb : n ≫ (graph i).t c d ≫ (graph i).f d c = b := by
    apply (cancel_mono (Spec.map (CommRingCat.ofHom (quotientChart i d)))).mp
    apply (cancel_mono (ambient.ι d)).mp
    have hglue := congrArg (fun f => Spec.map (CommRingCat.ofHom (locMap i c d)) ≫ f)
      (ambient.glue_condition c d)
    have h := (right_square_assoc i c d (ambient.ι d)).trans
      (hglue.trans (left_square_assoc i c d (ambient.ι c)).symm)
    let qd := Spec.map (CommRingCat.ofHom (quotientChart i d))
    let qc := Spec.map (CommRingCat.ofHom (quotientChart i c))
    calc
      _ = (n ≫ (graph i).t c d ≫ (graph i).f d c) ≫ (qd ≫ ambient.ι d) :=
        Category.assoc _ _ _
      _ = n ≫ (graph i).t c d ≫ (graph i).f d c ≫ qd ≫ ambient.ι d :=
        (Category.assoc n _ _).trans
          (congrArg (fun f => n ≫ f) (Category.assoc ((graph i).t c d) _ _))
      _ = n ≫ (graph i).f c d ≫ qc ≫ ambient.ι c := congrArg (fun f => n ≫ f) h
      _ = (a ≫ qc) ≫ ambient.ι c :=
        (Category.assoc n ((graph i).f c d) _).symm.trans
          ((congrArg (fun f => f ≫ qc ≫ ambient.ι c) hn).trans (Category.assoc _ _ _).symm)
      _ = _ := hp
  calc
    _ = n ≫ (graph i).f c d ≫ (graph i).ι c := by
      rw [← Category.assoc, hn]
      rfl
    _ = n ≫ (graph i).t c d ≫ (graph i).f d c ≫ (graph i).ι d := by
      exact congrArg (fun f => n ≫ f) ((graph i).glue_condition c d).symm
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ (graph i).ι d) hb)

def topPieceRange (i : Fin 10) (c : Fin 15) :
    Set.range (OriginalSectorGlued.chart i c) ⊆ (⊤ : (OriginalSectorGlued.Model i).Opens) :=
  fun _ _ => trivial

theorem topPieceCover (i : Fin 10) (z : OriginalSectorGlued.Model i)
    (_ : z ∈ (⊤ : (OriginalSectorGlued.Model i).Opens)) :
    ∃ c, z ∈ Set.range (OriginalSectorGlued.chart i c) := by
  obtain ⟨c, y, hy⟩ := OriginalSectorGlued.chart_cover i z
  exact ⟨c, y, hy⟩

def inverseTop (i : Fin 10) : (⊤ : (OriginalSectorGlued.Model i).Opens).toScheme ⟶ (graph i).glued :=
  pieceGlue ⊤ (OriginalSectorGlued.chart i) (topPieceRange i) (topPieceCover i)
    ((graph i).ι) (fun c d a b h => inverse_chart_compatible i c d a b h)

def inv (i : Fin 10) : OriginalSectorGlued.Model i ⟶ (graph i).glued :=
  (OriginalSectorGlued.Model i).topIso.inv ≫ inverseTop i

@[reassoc]
theorem chart_inv (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.chart i c ≫ inv i = (graph i).ι c := by
  have h : OriginalSectorGlued.chart i c ≫ (OriginalSectorGlued.Model i).topIso.inv =
      opensLift ⊤ (OriginalSectorGlued.chart i c) (topPieceRange i c) := by
    apply (cancel_mono (⊤ : (OriginalSectorGlued.Model i).Opens).ι).mp
    rw [Category.assoc, Scheme.toIso_inv_ι, Category.comp_id, opensLift_ι]
  rw [inv, ← Category.assoc, h]
  exact pieceMap_pieceGlue _ _ _ _ _ _ c

theorem hom_inv (i : Fin 10) : hom i ≫ inv i = 𝟙 _ := by
  apply (graph i).glueData.openCover.hom_ext
  intro c
  change (graph i).ι c ≫ (hom i ≫ inv i) = (graph i).ι c ≫ 𝟙 _
  erw [chart_hom_assoc, chart_inv, Category.comp_id]

theorem inv_hom (i : Fin 10) : inv i ≫ hom i = 𝟙 _ := by
  apply (OriginalSectorGlued.cover i).hom_ext
  intro c
  change OriginalSectorGlued.chart i c ≫ (inv i ≫ hom i) = OriginalSectorGlued.chart i c ≫ 𝟙 _
  erw [chart_inv_assoc, chart_hom, Category.comp_id]

def iso (i : Fin 10) : (graph i).glued ≅ OriginalSectorGlued.Model i where
  hom := hom i
  inv := inv i
  hom_inv_id := hom_inv i
  inv_hom_id := inv_hom i

end OriginalSectorGraphGlue
end
end E11Paper1
