module

public import E11Paper1.OriginalSectorTripleCover

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 30000

namespace OriginalSectorSmoothCocycle
open OriginalSectorTripleCover OriginalSectorTripleFaceMaps OriginalSectorTripleDomains
open OriginalSectorTripleRoutes OriginalSectorWholeGraph
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction OriginalSectorGraphFaces.chartBaseCommRing
  OriginalSectorGraphFaces.graphSelfAction

private theorem eqOpen_ι {X : Scheme} {U V : X.Opens} (h : U = V) :
    (eqToIso (congrArg (fun A : X.Opens => A.toScheme) h)).hom ≫ V.ι = U.ι := by
  subst V
  simp

theorem piece_projection (i j k : Fin 10) (c : Fin 15) :
    OriginalSectorTripleCover.piece i j k c ≫ OriginalSectorGlued.projection i =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {OriginalSectorFaceRings.graphFace i c (face i j k c) (face_source i j k c)}))) ≫
        chartMap i c (face i j k c) (face_source i j k c) := by
  have he : (productIso i j k c).toRingHom.comp
      ((algebraMap (OriginalSectorGlued.ChartRing i c)
        (Localization.Away (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
          (denom i j k c)))).comp (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}))) =
      (Ideal.Quotient.mk (Ideal.span (Set.singleton (OriginalSectorFaceRings.graphFace i c (face i j k c)
        (face_source i j k c))))).comp (chartHom i c (face i j k c) (face_source i j k c)) := by
    apply RingHom.ext
    exact productIso_mk i j k c
  unfold OriginalSectorTripleCover.piece localChart chartMap localizationAwaySpecι
  rw [Category.assoc, OriginalSectorGlued.chart_projection]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [RingHom.comp_assoc, he]

def projectedPair (i j : Fin 10) : (originalW i j).toScheme ⟶ (OriginalSectorWholeAmbient.W i j).toScheme :=
  (eqToIso (congrArg (fun X : (OriginalSectorGlued.Model i).Opens => X.toScheme)
    (W_eq_originalW i j).symm)).hom ≫ ambientProjection i j

@[reassoc] theorem projectedPair_ι (i j : Fin 10) :
    projectedPair i j ≫ (OriginalSectorWholeAmbient.W i j).ι =
      (originalW i j).ι ≫ OriginalSectorGlued.projection i := by
  unfold projectedPair
  simp only [Category.assoc, ambientProjection_ι]
  rw [← Category.assoc, eqOpen_ι (W_eq_originalW i j).symm]

private theorem transport_target {X Y S : Scheme} (U U' : X.Opens) (V V' : Y.Opens)
    (hU : U = U') (hV : V = V') (e : U.toScheme ≅ V.toScheme)
    (g : Y ⟶ S) (a : U.toScheme ⟶ S) (ha : e.hom ≫ V.ι ≫ g = a) :
    (eqToIso (congrArg (fun O : X.Opens => O.toScheme) hU.symm) ≪≫ e ≪≫
      eqToIso (congrArg (fun O : Y.Opens => O.toScheme) hV)).hom ≫ V'.ι ≫ g =
        (eqToIso (congrArg (fun O : X.Opens => O.toScheme) hU.symm)).hom ≫ a := by
  subst U'
  subst V'
  simpa using ha

@[reassoc] theorem projected_comparison (i j : Fin 10) :
    (originalIso i j).hom ≫ (originalW j i).ι ≫ OriginalSectorGlued.projection j =
      projectedPair i j ≫ OriginalSectorWholeAmbient.homRaw i j := by
  have h : (iso i j).hom ≫ (W j i).ι ≫ OriginalSectorGlued.projection j =
      ambientProjection i j ≫ OriginalSectorWholeAmbient.homRaw i j := by
    change hom i j ≫ (W j i).ι ≫ OriginalSectorGlued.projection j = _
    rw [hom_ι_assoc, homRaw_projection]
  unfold projectedPair
  rw [Category.assoc]
  exact transport_target (W i j) (originalW i j) (W j i) (originalW j i)
    (W_eq_originalW i j) (W_eq_originalW j i) (iso i j)
    (OriginalSectorGlued.projection j) _ h

theorem projected_leg {Y : Scheme} (i j : Fin 10)
    (a : Y ⟶ (originalW i j).toScheme) (b : Y ⟶ (OriginalSectorWholeAmbient.W i j).toScheme)
    (h : a ≫ (originalW i j).ι ≫ OriginalSectorGlued.projection i =
      b ≫ (OriginalSectorWholeAmbient.W i j).ι) :
    a ≫ (originalIso i j).hom ≫ (originalW j i).ι ≫ OriginalSectorGlued.projection j =
      b ≫ OriginalSectorWholeAmbient.homRaw i j := by
  have hb : a ≫ projectedPair i j = b := by
    apply (cancel_mono (OriginalSectorWholeAmbient.W i j).ι).mp
    rw [Category.assoc, projectedPair_ι, h]
  rw [projected_comparison, ← Category.assoc, hb]

attribute [reassoc] OriginalSectorTripleDomains.first_ι
  OriginalSectorTripleDomains.transition_ι OriginalSectorTripleRoutes.exchange_ι

local instance piece_open (i j k : Fin 10) (c : Fin 15) :
    IsOpenImmersion (OriginalSectorTripleCover.piece i j k c) := by
  unfold OriginalSectorTripleCover.piece localChart
  haveI := localizationAwaySpecι_isOpenImmersion (OriginalSectorGlued.ChartRing i c)
    (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (denom i j k c))
  change IsOpenImmersion (((Scheme.Spec.mapIso (productIso i j k c).toCommRingCatIso.op).hom ≫ _) ≫ _)
  infer_instance

theorem piece_cocycle (i j k : Fin 10) (c : Fin 15) :
    opensLift (tripleOpen i j k) (OriginalSectorTripleCover.piece i j k c)
      (OriginalSectorTripleCover.piece_range i j k c) ≫ direct i j k =
    opensLift (tripleOpen i j k) (OriginalSectorTripleCover.piece i j k c)
      (OriginalSectorTripleCover.piece_range i j k c) ≫ viaMiddle i j k := by
  let F := face i j k c
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span {OriginalSectorFaceRings.graphFace i c F (face_source i j k c)})))
  let b := opensLift (tripleOpen i j k) (OriginalSectorTripleCover.piece i j k c)
    (OriginalSectorTripleCover.piece_range i j k c)
  have hf := triple_face i j k c F (face_left i j k c) (face_right i j k c) (face_middle i j k c)
  have hsource : b ≫ (tripleOpen i j k).ι ≫ OriginalSectorGlued.projection i =
      q ≫ chartMap i c F (face_source i j k c) := by
    rw [← Category.assoc, opensLift_ι, piece_projection]
  have hfirst := projected_leg i j (b ≫ first i j k) (q ≫ toPair i j c F (face_left i j k c))
    (by simpa only [Category.assoc, first_ι_assoc, toPair_source] using hsource)
  have hd := projected_leg i k (b ≫ (exchange i j k).hom ≫ first i k j)
    (q ≫ toPair i k c F (face_right i j k c))
    (by simpa only [Category.assoc, first_ι_assoc, toPair_source, exchange_ι_assoc] using hsource)
  have hm := projected_leg j k (b ≫ transition i j k ≫ (exchange j i k).hom ≫ first j k i)
    (q ≫ toPair j k (OriginalSectorFaces.matchingChart i j c) F (face_middle i j k c))
    (by
      simp only [Category.assoc, first_ι_assoc, exchange_ι_assoc, transition_ι_assoc]
      simp only [Category.assoc] at hfirst ⊢
      rw [hfirst, hf.1])
  apply (cancel_mono ((tripleOpen k i j).ι ≫ OriginalSectorGlued.projection k)).mp
  simp only [direct, viaMiddle, Category.assoc, exchange_ι_assoc, transition_ι_assoc]
  simp only [Category.assoc] at hd hm
  rw [hd, hm, hf.2]

/-- The cocycle on the actual intersection of the smooth final opens. -/
theorem cocycle (i j k : Fin 10) : direct i j k = viaMiddle i j k := by
  apply pieceGlue_hom_ext (tripleOpen i j k) (OriginalSectorTripleCover.piece i j k)
    (OriginalSectorTripleCover.piece_range i j k) (OriginalSectorTripleCover.cover i j k)
  exact piece_cocycle i j k

end OriginalSectorSmoothCocycle
end
end E11Paper1
