module

public import E11Paper1.RetainedReesFourCrossImages
public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesSpanComparison

@[expose] public section

/-! Assemble the three certified whole spans of the retained sector-4 source. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
namespace RetainedReesSectorFour

def qrToGraph : BZeroResolvedQRFamily ⟶ OriginalSectorGlued.Model 3 :=
  spanDesc bZeroQuadQRInclQ bZeroQuadQRInclResolvedR RetainedReesQ.toGraph RetainedReesR.toGraph
    RetainedReesQR.whole_compatible

@[reassoc]
theorem qr_Q : bZeroResolvedQRInclQ ≫ qrToGraph = RetainedReesQ.toGraph := spanι₁_desc ..
@[reassoc]
theorem qr_R : bZeroResolvedQRInclR ≫ qrToGraph = RetainedReesR.toGraph := spanι₂_desc ..

instance : IsOpenImmersion qrToGraph :=
  RetainedReesSpan.isOpenImmersion _ _ _ _ RetainedReesQR.whole_compatible RetainedReesQR.whole_isPullback.flip

theorem pqr_compatible : bZeroPRPreimageP.ι ≫ RetainedReesP.toGraph = bZeroPQRGlueToQR ≫ qrToGraph := by
  rw [bZeroPQRGlueToQR, Category.assoc, Category.assoc, qr_R]
  exact RetainedReesPR.whole_compatible.symm

theorem p_in_pr_of_qr (p : BZeroSecondSlopeResolved) (z : BZeroResolvedQRFamily)
    (h : RetainedReesP.toGraph p = qrToGraph z) : p ∈ bZeroPRPreimageP := by
  rcases span_jointly_surjective bZeroQuadQRInclQ bZeroQuadQRInclResolvedR z with ⟨q, rfl⟩ | ⟨r, rfl⟩
  · change RetainedReesP.toGraph p = (bZeroResolvedQRInclQ ≫ qrToGraph) q at h
    rw [qr_Q] at h
    obtain ⟨r, hr⟩ := RetainedReesCrossImages.pq_in_r p q h
    exact RetainedReesPRIntersection.p_mem_preimage p r hr.symm
  · change RetainedReesP.toGraph p = (bZeroResolvedQRInclR ≫ qrToGraph) r at h
    rw [qr_R] at h
    exact RetainedReesPRIntersection.p_mem_preimage p r h

theorem pqr_preimage : RetainedReesP.toGraph ⁻¹ᵁ qrToGraph.opensRange = bZeroPRPreimageP := by
  ext p
  constructor
  · rintro ⟨z, hz⟩
    exact p_in_pr_of_qr p z hz.symm
  · intro hp
    let u : BZeroPRWholeP := ⟨p, hp⟩
    exact ⟨bZeroPQRGlueToQR u, (congrArg (fun f => f u) pqr_compatible).symm⟩

theorem pqr_isPullback : IsPullback bZeroPQRGlueToQR bZeroPRPreimageP.ι qrToGraph RetainedReesP.toGraph :=
  IsOpenImmersion.isPullback _ _ _ _ pqr_compatible
    (by simpa only [Scheme.Opens.opensRange_ι] using pqr_preimage)

def pqrToGraph : BZeroResolvedPQRFamily ⟶ OriginalSectorGlued.Model 3 :=
  spanDesc bZeroPRPreimageP.ι bZeroPQRGlueToQR RetainedReesP.toGraph qrToGraph pqr_compatible

@[reassoc]
theorem pqr_P : bZeroResolvedPQRInclP ≫ pqrToGraph = RetainedReesP.toGraph := spanι₁_desc ..
@[reassoc]
theorem pqr_QR : bZeroResolvedPQRInclQR ≫ pqrToGraph = qrToGraph := spanι₂_desc ..

instance : IsOpenImmersion pqrToGraph :=
  RetainedReesSpan.isOpenImmersion _ _ _ _ pqr_compatible pqr_isPullback.flip

theorem s_in_sp_of_p (s : BZeroSparseResolved) (p : BZeroSecondSlopeResolved)
    (h : RetainedReesSparse.sparseToGraph s = RetainedReesP.toGraph p) : s ∈ bZeroSPPreimageS := by
  have hs : s ∈ Set.range (bZeroSPIso.inv ≫ bZeroSPPreimageS.ι) := by
    rw [schemePullback_range_snd RetainedReesSPIntersection.whole_isPullback.flip]
    exact ⟨p, h.symm⟩
  obtain ⟨u, hu⟩ := hs
  change bZeroSPPreimageS.ι (bZeroSPIso.inv u) = s at hu
  exact hu ▸ (bZeroSPIso.inv u).property

theorem s_in_sp_of_pqr (s : BZeroSparseResolved) (z : BZeroResolvedPQRFamily)
    (h : RetainedReesSparse.sparseToGraph s = pqrToGraph z) : s ∈ bZeroSPPreimageS := by
  rcases span_jointly_surjective bZeroPRPreimageP.ι bZeroPQRGlueToQR z with ⟨p, rfl⟩ | ⟨z, rfl⟩
  · change RetainedReesSparse.sparseToGraph s = (bZeroResolvedPQRInclP ≫ pqrToGraph) p at h
    rw [pqr_P] at h
    exact s_in_sp_of_p s p h
  · change RetainedReesSparse.sparseToGraph s = (bZeroResolvedPQRInclQR ≫ pqrToGraph) z at h
    rw [pqr_QR] at h
    rcases span_jointly_surjective bZeroQuadQRInclQ bZeroQuadQRInclResolvedR z with ⟨q, rfl⟩ | ⟨r, rfl⟩
    · change RetainedReesSparse.sparseToGraph s = (bZeroResolvedQRInclQ ≫ qrToGraph) q at h
      rw [qr_Q] at h
      obtain ⟨p, hp⟩ := RetainedReesCrossImages.sq_in_p s q h
      exact s_in_sp_of_p s p hp.symm
    · change RetainedReesSparse.sparseToGraph s = (bZeroResolvedQRInclR ≫ qrToGraph) r at h
      rw [qr_R] at h
      obtain ⟨p, hp⟩ := RetainedReesCrossImages.sr_in_p s r h
      exact s_in_sp_of_p s p hp.symm

theorem spqr_compatible : bZeroSPPreimageS.ι ≫ RetainedReesSparse.sparseToGraph =
    bZeroSPQRGlueToPQR ≫ pqrToGraph := by
  have h := congrArg (fun f => bZeroSPIso.hom ≫ f) RetainedReesSP.whole_compatible
  have h0 : bZeroSPPreimageS.ι ≫ RetainedReesSparse.sparseToGraph =
      bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ RetainedReesP.toGraph := by
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  rw [bZeroSPQRGlueToPQR, Category.assoc, Category.assoc, pqr_P]
  exact h0

theorem spqr_preimage : RetainedReesSparse.sparseToGraph ⁻¹ᵁ pqrToGraph.opensRange = bZeroSPPreimageS := by
  ext s
  constructor
  · rintro ⟨z, hz⟩
    exact s_in_sp_of_pqr s z hz.symm
  · intro hs
    let u : BZeroSPWholeS := ⟨s, hs⟩
    exact ⟨bZeroSPQRGlueToPQR u, (congrArg (fun f => f u) spqr_compatible).symm⟩

theorem spqr_isPullback : IsPullback bZeroSPQRGlueToPQR bZeroSPPreimageS.ι pqrToGraph
    RetainedReesSparse.sparseToGraph := IsOpenImmersion.isPullback _ _ _ _ spqr_compatible
      (by simpa only [Scheme.Opens.opensRange_ι] using spqr_preimage)

def toGraph : BZeroResolvedSPQRFamily ⟶ OriginalSectorGlued.Model 3 :=
  spanDesc bZeroSPPreimageS.ι bZeroSPQRGlueToPQR RetainedReesSparse.sparseToGraph pqrToGraph spqr_compatible

@[reassoc]
theorem toGraph_S : bZeroResolvedSPQRInclS ≫ toGraph = RetainedReesSparse.sparseToGraph := spanι₁_desc ..
@[reassoc]
theorem toGraph_PQR : bZeroResolvedSPQRInclPQR ≫ toGraph = pqrToGraph := spanι₂_desc ..

instance : IsOpenImmersion toGraph :=
  RetainedReesSpan.isOpenImmersion _ _ _ _ spqr_compatible spqr_isPullback.flip

@[reassoc]
theorem toGraph_P : bZeroResolvedSPQRInclP ≫ toGraph = RetainedReesP.toGraph := by
  rw [bZeroResolvedSPQRInclP, Category.assoc, toGraph_PQR, pqr_P]
@[reassoc]
theorem toGraph_Q : bZeroResolvedSPQRInclQ ≫ toGraph = RetainedReesQ.toGraph := by
  rw [bZeroResolvedSPQRInclQ, bZeroResolvedPQRInclQ, Category.assoc, Category.assoc,
    toGraph_PQR, pqr_QR, qr_Q]
@[reassoc]
theorem toGraph_R : bZeroResolvedSPQRInclR ≫ toGraph = RetainedReesR.toGraph := by
  rw [bZeroResolvedSPQRInclR, bZeroResolvedPQRInclR, Category.assoc, Category.assoc,
    toGraph_PQR, pqr_QR, qr_R]

end RetainedReesSectorFour
end
end E11Paper1.Chart4
