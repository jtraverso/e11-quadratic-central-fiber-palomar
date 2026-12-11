module

public import E11Paper1.OriginalSectorTripleFaceMaps
public import E11Paper1.OriginalSectorTripleRoutes
public import E11Paper1.OriginalCrossedRawIntersectionPullback

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 30000

namespace OriginalSectorTripleCover
open OriginalSectorFaces OriginalSectorFaceRings OriginalSectorWeightedFaces
open OriginalSectorTripleDomains OriginalSectorTripleFaceMaps
open OriginalSectorFaceRestrictions (element)
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction

def face (i j k : Fin 10) (c : Fin 15) := restrictedCodes i j c ∩ restrictedCodes i k c
theorem face_left (i j k : Fin 10) (c : Fin 15) : face i j k c ⊆ restrictedCodes i j c :=
  Finset.inter_subset_left
theorem face_right (i j k : Fin 10) (c : Fin 15) : face i j k c ⊆ restrictedCodes i k c :=
  Finset.inter_subset_right
theorem face_source (i j k : Fin 10) (c : Fin 15) : face i j k c ⊆ chartCodes i c :=
  (face_left i j k c).trans (restricted_subset i j c)
theorem face_middle (i j k : Fin 10) (c : Fin 15) :
    face i j k c ⊆ restrictedCodes j k (matchingChart i j c) := by
  intro r hr
  exact Finset.mem_filter.mpr
    ⟨(OriginalSectorFaceChartMaps.target_subset i j c) (face_left i j k c hr),
      (Finset.mem_filter.mp (face_right i j k c hr)).2⟩

theorem face_zeroRays (i j k : Fin 10) (c : Fin 15) :
    UniversalSectorFan.zeroRays c (actualWeight i j c + actualWeight i k c) =
      UniversalSectorFan.zeroRays c (weight i c (face i j k c)) := by
  rw [UniversalSectorFan.zeroRays_add, actual_zeroRays, actual_zeroRays]
  have h (F G : Finset RayCode) :
      UniversalSectorFan.zeroRays c (weight i c F) ∩ UniversalSectorFan.zeroRays c (weight i c G) =
        UniversalSectorFan.zeroRays c (weight i c (F ∩ G)) := by
    unfold UniversalSectorFan.zeroRays
    rw [← Finset.image_inter _ _ (UniversalSectorFan.ray_injective c)]
    congr 1
    ext l
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, weight, Finset.mem_inter]
    by_cases hf : rayCode i c l ∈ F <;> by_cases hg : rayCode i c l ∈ G <;> simp [hf,hg]
  exact h _ _

abbrev Q (i j k : Fin 10) (c : Fin 15) :=
  OriginalSectorGraphFaces.Quotient i c (face i j k c) (face_source i j k c)
def weightIso (i j k : Fin 10) (c : Fin 15) := weightsEquiv c _ _ (face_zeroRays i j k c)
def denom (i j k : Fin 10) (c : Fin 15) :=
  UniversalSectorFan.monomialDenominator c (actualWeight i j c + actualWeight i k c)

def productIso (i j k : Fin 10) (c : Fin 15) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (denom i j k c)) ≃+*
      Q i j k c :=
  (localizationQuotientRingEquiv (UniversalSectorFan.A c)
    (Ideal.span {OriginalSectorGlued.graphEquation i c}) (denom i j k c)).trans
    (Ideal.quotientEquiv _ _ ((weightIso i j k c).trans (iso i c (face i j k c) (face_source i j k c))) (by
      rw [Ideal.map_map, Ideal.map_span]
      simp only [Set.image_singleton]
      have h := RingHom.congr_fun (weightsEquiv_base c _ _ (face_zeroRays i j k c))
        (OriginalSectorGlued.graphEquation i c)
      change _ = Ideal.span (Set.singleton (iso i c (face i j k c) (face_source i j k c)
        (weightIso i j k c (algebraMap (UniversalSectorFan.A c) (Localization.Away (denom i j k c))
          (OriginalSectorGlued.graphEquation i c)))))
      change weightIso i j k c (algebraMap (UniversalSectorFan.A c) (Localization.Away (denom i j k c))
          (OriginalSectorGlued.graphEquation i c)) =
        algebraMap (UniversalSectorFan.A c) _ (OriginalSectorGlued.graphEquation i c) at h
      rw [h]
      rfl))

theorem productIso_mk (i j k : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    productIso i j k c (algebraMap (OriginalSectorGlued.ChartRing i c)
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
        (denom i j k c))) (Ideal.Quotient.mk _ a)) =
    Ideal.Quotient.mk _ (chartHom i c (face i j k c) (face_source i j k c) a) := by
  rw [productIso, RingEquiv.trans_apply, localizationQuotientRingEquiv_mk]
  change Ideal.Quotient.mk (Ideal.span {graphFace i c (face i j k c) (face_source i j k c)})
    (iso i c (face i j k c) (face_source i j k c)
      (weightIso i j k c (algebraMap (UniversalSectorFan.A c) (Localization.Away (denom i j k c)) a))) = _
  have h := RingHom.congr_fun (weightsEquiv_base c _ _ (face_zeroRays i j k c)) a
  change weightIso i j k c (algebraMap (UniversalSectorFan.A c) (Localization.Away (denom i j k c)) a) =
    algebraMap (UniversalSectorFan.A c) _ a at h
  exact congrArg (fun z => Ideal.Quotient.mk
    (Ideal.span {graphFace i c (face i j k c) (face_source i j k c)})
    (iso i c (face i j k c) (face_source i j k c) z)) h

def localChart (i j k : Fin 10) (c : Fin 15) :=
  Spec.map (CommRingCat.ofHom (productIso i j k c).toRingHom) ≫
    localizationAwaySpecι (OriginalSectorGlued.ChartRing i c) (Ideal.Quotient.mk _ (denom i j k c))

def piece (i j k : Fin 10) (c : Fin 15) := localChart i j k c ≫ OriginalSectorGlued.chart i c

theorem localChart_range (i j k : Fin 10) (c : Fin 15) :
    Set.range (localChart i j k c) =
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
        (denom i j k c)) : Set (PrimeSpectrum (OriginalSectorGlued.ChartRing i c))) := by
  unfold localChart
  change Set.range ((Scheme.Spec.mapIso (productIso i j k c).toCommRingCatIso.op).hom ≫
    localizationAwaySpecι (OriginalSectorGlued.ChartRing i c) (Ideal.Quotient.mk _ (denom i j k c))) = _
  rw [OriginalCrossedRawIntersectionPullback.range_iso_comp]
  exact range_localizationAwaySpecι _

theorem membership (i j k : Fin 10) (c : Fin 15)
    (x : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c))) :
    OriginalSectorGlued.chart i c x ∈ tripleOpen i j k ↔ x ∈ Set.range (localChart i j k c) := by
  change (OriginalSectorGlued.chart i c x ∈ OriginalSectorWholeGraph.originalW i j ∧
    OriginalSectorGlued.chart i c x ∈ OriginalSectorWholeGraph.originalW i k) ↔ _
  rw [OriginalSectorWholeGraph.chart_mem_originalW, OriginalSectorWholeGraph.chart_mem_originalW, localChart_range]
  change ((Ideal.Quotient.mk _ (element i j c) ∉ x.asIdeal) ∧
      (Ideal.Quotient.mk _ (element i k c) ∉ x.asIdeal)) ↔
    Ideal.Quotient.mk _ (denom i j k c) ∉ x.asIdeal
  rw [denom, UniversalSectorFan.monomialDenominator_add, map_mul]
  exact not_or.symm.trans (not_congr x.isPrime.mul_mem_iff_mem_or_mem).symm

theorem piece_range (i j k : Fin 10) (c : Fin 15) : Set.range (piece i j k c) ⊆ tripleOpen i j k := by
  rintro _ ⟨x,rfl⟩
  exact (membership i j k c _).mpr ⟨x,rfl⟩

theorem cover (i j k : Fin 10) (x : OriginalSectorGlued.Model i) (hx : x ∈ tripleOpen i j k) :
    ∃ c, x ∈ Set.range (piece i j k c) := by
  obtain ⟨c,y,rfl⟩ := OriginalSectorGlued.chart_cover i x
  obtain ⟨z,hz⟩ := (membership i j k c y).mp hx
  exact ⟨c,z,congrArg (OriginalSectorGlued.chart i c) hz⟩

end OriginalSectorTripleCover
end
end E11Paper1
