module

public import E11Paper1.OriginalSectorWholeAmbientComparisons

@[expose] public section

/-! Actual all-point graph-piece cover of the
preimage of the whole ambient face open. No new model is substituted. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorWholeGraph
open OriginalSectorFaces OriginalSectorFaceChartMaps OriginalSectorFaceRestrictions

instance projection_mono (i : Fin 10) : Mono (OriginalSectorGlued.projection i) := by
  unfold OriginalSectorGlued.projection
  infer_instance

def graphValue (i j : Fin 10) (c : Fin 15) : Piece i j c :=
  algebraMap (UniversalSectorFan.A c) _ (OriginalSectorGlued.graphEquation i c)

theorem ambient_piece_graphMap (i j : Fin 10) (c : Fin 15) :
    OriginalSectorWholeAmbient.piece i j c ≫ OriginalSectorGlued.graphMap i =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (graphValue i j c))) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (UniversalSectorFan.A c) (Piece i j c))) ≫
    UniversalSectorFan.chart c) ≫ OriginalSectorGlued.graphMap i = _
  rw [Category.assoc, OriginalSectorGlued.chart_graphMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (OriginalSectorGlued.principal_naturality
      (IsScalarTower.toAlgHom ℂ (UniversalSectorFan.A c) (Piece i j c))
      (OriginalSectorGlued.graphEquation i c))

theorem localized_ideal (i j : Fin 10) (c : Fin 15) :
    Ideal.map (algebraMap (UniversalSectorFan.A c) (Piece i j c))
      (Ideal.span {OriginalSectorGlued.graphEquation i c}) = Ideal.span {graphValue i j c} := by
  simp only [Ideal.map_span, Set.image_singleton, graphValue]

def quotientLocIso (i j : Fin 10) (c : Fin 15) :
    OriginalSectorWeightedFaces.GraphChart i j c ≃+*
      (Piece i j c ⧸ Ideal.span {graphValue i j c}) :=
  (localizationQuotientRingEquiv (UniversalSectorFan.A c)
    (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c)).trans
    (Ideal.quotientEquivAlgOfEq ℂ (localized_ideal i j c)).toRingEquiv

theorem quotientLocIso_mk (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    quotientLocIso i j c
      (algebraMap (OriginalSectorGlued.ChartRing i c) _ (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk (Ideal.span {graphValue i j c})
        (algebraMap (UniversalSectorFan.A c) _ a) := by
  change Ideal.quotientEquivAlgOfEq ℂ (localized_ideal i j c)
    (localizationQuotientRingEquiv (UniversalSectorFan.A c)
      (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c)
        (algebraMap (OriginalSectorGlued.ChartRing i c) _ (Ideal.Quotient.mk _ a))) = _
  rw [localizationQuotientRingEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]

theorem quotientLocIso_quotientMap (i j : Fin 10) (c : Fin 15) :
    (quotientLocIso i j c).toRingHom.comp (quotientMap i j c) =
      Ideal.Quotient.mk (Ideal.span {graphValue i j c}) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (element i j c))
  apply RingHom.ext
  intro a
  change quotientLocIso i j c (quotientMap i j c (algebraMap (UniversalSectorFan.A c) _ a)) =
    Ideal.Quotient.mk _ (algebraMap (UniversalSectorFan.A c) _ a)
  rw [quotientMap_base, quotientLocIso_mk]

theorem principal_piece (i j : Fin 10) (c : Fin 15) :
    Spec.map (CommRingCat.ofHom (quotientLocIso i j c).toRingHom) ≫ piece i j c =
      principalChartZeroFiberι (graphValue i j c) (OriginalSectorGlued.graphMap i)
        (OriginalSectorWholeAmbient.piece i j c) (ambient_piece_graphMap i j c) := by
  apply (cancel_mono (OriginalSectorGlued.projection i)).mp
  rw [Category.assoc, piece_projection]
  change _ = principalChartZeroFiberι (graphValue i j c) (OriginalSectorGlued.graphMap i)
      (OriginalSectorWholeAmbient.piece i j c) (ambient_piece_graphMap i j c) ≫
      pullback.fst (OriginalSectorGlued.graphMap i) (polynomialZeroLocusι ℂ)
  rw [principalChartZeroFiberι_comp]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    quotientLocIso_quotientMap]

def W (i j : Fin 10) : (OriginalSectorGlued.Model i).Opens :=
  OriginalSectorGlued.projection i ⁻¹ᵁ OriginalSectorWholeAmbient.W i j

theorem piece_range (i j : Fin 10) (c : Fin 15) : Set.range (piece i j c) ⊆ W i j := by
  rintro _ ⟨x, rfl⟩
  change OriginalSectorGlued.projection i (piece i j c x) ∈ OriginalSectorWholeAmbient.W i j
  rw [← Scheme.Hom.comp_apply, piece_projection, Scheme.Hom.comp_apply]
  exact OriginalSectorWholeAmbient.piece_range i j c ⟨_, rfl⟩

theorem cover (i j : Fin 10) (z : OriginalSectorGlued.Model i) (hz : z ∈ W i j) :
    ∃ c, z ∈ Set.range (piece i j c) := by
  change OriginalSectorGlued.projection i z ∈ OriginalSectorWholeAmbient.W i j at hz
  obtain ⟨c, x, hx⟩ := OriginalSectorWholeAmbient.cover i j _ hz
  obtain ⟨y, hy⟩ := principalChartZeroFiberι_cover (graphValue i j c)
    (OriginalSectorGlued.graphMap i) (OriginalSectorWholeAmbient.piece i j c)
    (ambient_piece_graphMap i j c) z x hx
  refine ⟨c, Spec.map (CommRingCat.ofHom (quotientLocIso i j c).toRingHom) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, principal_piece]
  exact hy

def ambientProjection (i j : Fin 10) :
    (W i j).toScheme ⟶ (OriginalSectorWholeAmbient.W i j).toScheme :=
  opensLift (OriginalSectorWholeAmbient.W i j)
    ((W i j).ι ≫ OriginalSectorGlued.projection i) (by
      rintro _ ⟨x, rfl⟩
      have hx : (W i j).ι x ∈ (W i j : Set (OriginalSectorGlued.Model i)) := by
        rw [← Scheme.Opens.range_ι]
        exact ⟨x, rfl⟩
      exact hx)

@[reassoc]
theorem ambientProjection_ι (i j : Fin 10) :
    ambientProjection i j ≫ (OriginalSectorWholeAmbient.W i j).ι =
      (W i j).ι ≫ OriginalSectorGlued.projection i := opensLift_ι _ _ _

@[reassoc]
theorem ambientProjection_piece (i j : Fin 10) (c : Fin 15) :
    opensLift (W i j) (piece i j c) (piece_range i j c) ≫ ambientProjection i j =
      Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
        opensLift (OriginalSectorWholeAmbient.W i j)
          (OriginalSectorWholeAmbient.piece i j c) (OriginalSectorWholeAmbient.piece_range i j c) := by
  apply (cancel_mono (OriginalSectorWholeAmbient.W i j).ι).mp
  simp only [Category.assoc, ambientProjection_ι, opensLift_ι]
  rw [← Category.assoc, opensLift_ι, piece_projection]

def mapPiece (i j : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (OriginalSectorWeightedFaces.GraphChart i j c)) ⟶
      OriginalSectorGlued.Model j :=
  Spec.map (CommRingCat.ofHom (graphBeta i j c)) ≫
    OriginalSectorGlued.chart j (matchingChart i j c)

@[reassoc]
theorem mapPiece_projection (i j : Fin 10) (c : Fin 15) :
    mapPiece i j c ≫ OriginalSectorGlued.projection j =
      Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
        opensLift (OriginalSectorWholeAmbient.W i j)
          (OriginalSectorWholeAmbient.piece i j c) (OriginalSectorWholeAmbient.piece_range i j c) ≫
            OriginalSectorWholeAmbient.homRaw i j := by
  have h : (graphBeta i j c).comp
      (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation j (matchingChart i j c)})) =
      (quotientMap i j c).comp (beta i j c) := RingHom.ext (graphBeta_mk i j c)
  calc
    _ = Spec.map (CommRingCat.ofHom ((graphBeta i j c).comp
          (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation j (matchingChart i j c)})))) ≫
        UniversalSectorFan.chart (matchingChart i j c) := by
      rw [mapPiece, Category.assoc, OriginalSectorGlued.chart_projection,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    _ = Spec.map (CommRingCat.ofHom ((quotientMap i j c).comp (beta i j c))) ≫
        UniversalSectorFan.chart (matchingChart i j c) := by rw [h]
    _ = Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
        (Spec.map (CommRingCat.ofHom (beta i j c)) ≫
          UniversalSectorFan.chart (matchingChart i j c)) := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    _ = _ := by rw [OriginalSectorWholeAmbient.homRaw_piece]

theorem mapPiece_compat (i j : Fin 10) {Y : Scheme} (c d : Fin 15)
    (a : Y ⟶ Spec (CommRingCat.of (OriginalSectorWeightedFaces.GraphChart i j c)))
    (b : Y ⟶ Spec (CommRingCat.of (OriginalSectorWeightedFaces.GraphChart i j d)))
    (h : a ≫ piece i j c = b ≫ piece i j d) :
    a ≫ mapPiece i j c = b ≫ mapPiece i j d := by
  have ha : a ≫ Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
      opensLift (OriginalSectorWholeAmbient.W i j)
        (OriginalSectorWholeAmbient.piece i j c) (OriginalSectorWholeAmbient.piece_range i j c) =
      b ≫ Spec.map (CommRingCat.ofHom (quotientMap i j d)) ≫
      opensLift (OriginalSectorWholeAmbient.W i j)
        (OriginalSectorWholeAmbient.piece i j d) (OriginalSectorWholeAmbient.piece_range i j d) := by
    apply (cancel_mono (OriginalSectorWholeAmbient.W i j).ι).mp
    simpa only [Category.assoc, opensLift_ι, piece_projection] using
      congrArg (fun f => f ≫ OriginalSectorGlued.projection i) h
  apply (cancel_mono (OriginalSectorGlued.projection j)).mp
  simpa only [Category.assoc, mapPiece_projection] using
    congrArg (fun f => f ≫ OriginalSectorWholeAmbient.homRaw i j) ha

def homRaw (i j : Fin 10) : (W i j).toScheme ⟶ OriginalSectorGlued.Model j :=
  pieceGlue (W i j) (piece i j) (piece_range i j) (cover i j) (mapPiece i j)
    (fun c d a b h => mapPiece_compat i j c d a b h)

@[reassoc]
theorem homRaw_piece (i j : Fin 10) (c : Fin 15) :
    opensLift (W i j) (piece i j c) (piece_range i j c) ≫ homRaw i j = mapPiece i j c :=
  pieceMap_pieceGlue _ _ _ _ _ _ c

theorem homRaw_projection (i j : Fin 10) :
    homRaw i j ≫ OriginalSectorGlued.projection j =
      ambientProjection i j ≫ OriginalSectorWholeAmbient.homRaw i j := by
  apply pieceGlue_hom_ext (W i j) (piece i j) (piece_range i j) (cover i j)
  intro c
  simp only [homRaw_piece_assoc, ambientProjection_piece_assoc, mapPiece_projection]

theorem homRaw_range (i j : Fin 10) : Set.range (homRaw i j) ⊆ W j i := by
  rintro _ ⟨x, rfl⟩
  change OriginalSectorGlued.projection j (homRaw i j x) ∈ OriginalSectorWholeAmbient.W j i
  rw [← Scheme.Hom.comp_apply, homRaw_projection, Scheme.Hom.comp_apply]
  exact OriginalSectorWholeAmbient.homRaw_range i j ⟨_, rfl⟩

def hom (i j : Fin 10) : (W i j).toScheme ⟶ (W j i).toScheme :=
  opensLift (W j i) (homRaw i j) (homRaw_range i j)

@[reassoc]
theorem hom_ι (i j : Fin 10) : hom i j ≫ (W j i).ι = homRaw i j := opensLift_ι _ _ _

@[reassoc]
theorem hom_ambientProjection (i j : Fin 10) :
    hom i j ≫ ambientProjection j i =
      ambientProjection i j ≫ OriginalSectorWholeAmbient.hom i j := by
  apply (cancel_mono (OriginalSectorWholeAmbient.W j i).ι).mp
  simp only [Category.assoc, ambientProjection_ι, hom_ι_assoc,
    homRaw_projection, OriginalSectorWholeAmbient.hom_ι]

theorem hom_inv_id (i j : Fin 10) : hom i j ≫ hom j i = 𝟙 _ := by
  apply (cancel_mono ((W i j).ι ≫ OriginalSectorGlued.projection i)).mp
  rw [← ambientProjection_ι]
  simp only [Category.assoc, hom_ambientProjection_assoc, Category.id_comp]
  rw [← Category.assoc (OriginalSectorWholeAmbient.hom i j)
    (OriginalSectorWholeAmbient.hom j i) (OriginalSectorWholeAmbient.W i j).ι,
    OriginalSectorWholeAmbient.hom_inv_id, Category.id_comp]

def iso (i j : Fin 10) : (W i j).toScheme ≅ (W j i).toScheme where
  hom := hom i j
  inv := hom j i
  hom_inv_id := hom_inv_id i j
  inv_hom_id := hom_inv_id j i

end OriginalSectorWholeGraph
end
end E11Paper1

/-! Exact ORIGINAL overlap domains for the whole graph isomorphism. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorWholeGraph
open OriginalSectorFaces OriginalSectorFaceChartMaps OriginalSectorFaceRestrictions

theorem original_overlap_range (i j : Fin 11) :
    Set.range (originalPencilSchemeLeft i j) =
      (PrimeSpectrum.basicOpen (originalPencilRayFacePencilElement i
        (originalPencilCommonRays i j) Finset.inter_subset_left) :
        Set (PrimeSpectrum (OriginalPencilChartAlgebra i))) := by
  change Set.range (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i
    (originalPencilCommonRays i j) Finset.inter_subset_left))) = _
  unfold originalPencilRayFacePencilHom polynomialQuotientToFaceHom
  rw [originalPencil_range_spec_comp_iso]
  exact range_localizationAwaySpecι _

local instance originalOverlapOpen (i j : Fin 11) : IsOpenImmersion (originalPencilSchemeLeft i j) :=
  originalPencilOverlapLeftHom_isOpenImmersion i j

def originalW (i j : Fin 10) : (OriginalSectorGlued.Model i).Opens :=
  OriginalSectorGlued.toOriginal i ⁻¹ᵁ
    (originalPencilSchemeLeft i.succ j.succ).opensRange

theorem chart_originalHom (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.chart i c ≫ OriginalSectorGlued.toOriginal i =
      Spec.map (CommRingCat.ofHom (OriginalSectorOriginalFaceOpens.originalHom i c)) := by
  rw [OriginalSectorGlued.toOriginal, ← Category.assoc, OriginalSectorGlued.chart_toRawOriginal]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom i c)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv i).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem original_element (i j : Fin 10) (c : Fin 15) :
    OriginalSectorOriginalFaceOpens.originalHom i c
      (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
        Finset.inter_subset_left) =
      Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c) := by
  simpa only [element, OriginalSectorWeightedFaces.actual_denominator] using
    OriginalSectorOriginalFaceOpens.original_separator_pullback i j c

theorem chart_mem_originalW (i j : Fin 10) (c : Fin 15)
    (x : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c))) :
    OriginalSectorGlued.chart i c x ∈ originalW i j ↔
      x ∈ (PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c)) :
          Set (PrimeSpectrum (OriginalSectorGlued.ChartRing i c))) := by
  change OriginalSectorGlued.toOriginal i (OriginalSectorGlued.chart i c x) ∈
    Set.range (originalPencilSchemeLeft i.succ j.succ) ↔ _
  rw [original_overlap_range, ← Scheme.Hom.comp_apply, chart_originalHom]
  change OriginalSectorOriginalFaceOpens.originalHom i c
      (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
        Finset.inter_subset_left) ∉ x.asIdeal ↔
      Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c) ∉ x.asIdeal
  rw [original_element]

theorem originalW_piece_range (i j : Fin 10) (c : Fin 15) :
    Set.range (piece i j c) ⊆ originalW i j := by
  rintro _ ⟨y, rfl⟩
  change OriginalSectorGlued.chart i c
    (Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing i c)
      (OriginalSectorWeightedFaces.GraphChart i j c))) y) ∈ originalW i j
  apply (chart_mem_originalW i j c _).mpr
  rw [← range_localizationAwaySpecι]
  exact ⟨y, rfl⟩

theorem originalW_cover (i j : Fin 10) (z : OriginalSectorGlued.Model i)
    (hz : z ∈ originalW i j) : ∃ c, z ∈ Set.range (piece i j c) := by
  obtain ⟨c, x, rfl⟩ := OriginalSectorGlued.chart_cover i z
  have hx := (chart_mem_originalW i j c x).mp hz
  rw [← range_localizationAwaySpecι] at hx
  obtain ⟨y, hy⟩ := hx
  change Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing i c)
    (OriginalSectorWeightedFaces.GraphChart i j c))) y = x at hy
  refine ⟨c, y, ?_⟩
  change OriginalSectorGlued.chart i c
    (Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing i c)
      (OriginalSectorWeightedFaces.GraphChart i j c))) y) = OriginalSectorGlued.chart i c x
  rw [hy]

theorem W_eq_originalW (i j : Fin 10) : W i j = originalW i j := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := cover i j z hz
    exact originalW_piece_range i j c hc
  · intro hz
    obtain ⟨c, hc⟩ := originalW_cover i j z hz
    exact piece_range i j c hc

def originalIso (i j : Fin 10) : (originalW i j).toScheme ≅ (originalW j i).toScheme :=
  eqToIso (congrArg (fun U : (OriginalSectorGlued.Model i).Opens => U.toScheme)
    (W_eq_originalW i j).symm) ≪≫ iso i j ≪≫
  eqToIso (congrArg (fun U : (OriginalSectorGlued.Model j).Opens => U.toScheme)
    (W_eq_originalW j i))

end OriginalSectorWholeGraph
end
end E11Paper1
