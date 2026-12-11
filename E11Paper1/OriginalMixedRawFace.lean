module

public import E11Paper1.OriginalCrossedRawIntersectionPullback

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 80000
set_option synthInstance.maxHeartbeats 30000

namespace OriginalMixedRawFace
open OriginalExceptionalActualFace OriginalExceptionalFaceLattice
open OriginalExceptionalRawWholeFaceCover (faceToGlued G)
open OriginalCrossedRawIntersectionPullback (range_face_inter)
open OriginalCrossedActualCommonFaceRestrictions (polynomialIso)

local instance chartRing (j : E11AffineChartIndex) :
    CommRing (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix j) (e11AffineChartMatrix_det_isUnit j)) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℂ _))

local instance faceRing (j : E11AffineChartIndex) (F : Finset (Fin 4)) :
    CommRing (E11AffineChartFaceLocalizationRing ℂ j F) :=
  inferInstanceAs (CommRing (Localization.Away (e11AffineChartFaceElement ℂ j F)))

local instance faceOpen (j : E11AffineChartIndex) (F : Finset (Fin 4)) :
    IsOpenImmersion (e11AffineChartFaceOpenι ℂ j F) := e11AffineChartFaceOpen_isOpenImmersion ℂ j F

def position (a f b g : Fin 4) := boundaryFace ∩ e11AffineChartOverlapFace (atlasIndex a f) (atlasIndex b g)

def rays (a f b g : Fin 4) : Finset RefinedRay :=
  boundaryFace.image (e11AffineChartGlobalCell (atlasIndex a f)) ∩
  boundaryFace.image (e11AffineChartGlobalCell (atlasIndex b g))

private theorem last_ray (a f : Fin 4) :
    e11AffineChartGlobalCell (atlasIndex a f) 3 =
      e11AffineChartGlobalCell (atlasIndex 0 0) 3 := by
  unfold atlasIndex
  rw [e11ExceptionalChart_localCell, e11ExceptionalChart_localCell]
  fin_cases a <;> fin_cases f <;> rfl

theorem position_image (a f b g : Fin 4) :
    (position a f b g).image (e11AffineChartGlobalCell (atlasIndex a f)) = rays a f b g := by
  ext r
  constructor
  · intro hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hboundary, hoverlap⟩ := Finset.mem_inter.mp hj
    have hr := (Finset.mem_filter.mp hoverlap).2
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr
    have hk3 : k ≠ 3 := by
      intro h
      subst k
      rw [last_ray b g, ← last_ray a f] at hk
      have he := e11AffineChartGlobalCell_injective (atlasIndex a f) hk
      subst j
      exact (by decide : (3 : Fin 4) ∉ boundaryFace) hboundary
    have hk' : k ∈ boundaryFace := by
      fin_cases k <;> first | decide | exact (hk3 rfl).elim
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, hboundary, rfl⟩,
      Finset.mem_image.mpr ⟨k, hk', hk⟩⟩
  · intro hr
    obtain ⟨hl, hh⟩ := Finset.mem_inter.mp hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hh
    refine Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr ⟨hj, ?_⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩⟩

abbrev RingOf (a f b g : Fin 4) := AddMonoidAlgebra ℂ (refinedFaceDualSemigroup (rays a f b g))
abbrev Face (a f b g : Fin 4) := Spec (CommRingCat.of (RingOf a f b g))

def inclusion {j : E11AffineChartIndex} {F : Finset (Fin 4)} {S : Finset RefinedRay}
    (h : S ⊆ F.image (e11AffineChartGlobalCell j)) :
    e11AffineChartFaceDualSemigroup j F →+ refinedFaceDualSemigroup S where
  toFun m := ⟨m.val, fun r hr => m.property r (h hr)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrictHom (j : E11AffineChartIndex) (F : Finset (Fin 4)) (S : Finset RefinedRay)
    (h : S ⊆ F.image (e11AffineChartGlobalCell j)) :
    E11AffineChartFaceLocalizationRing ℂ j F →+* AddMonoidAlgebra ℂ (refinedFaceDualSemigroup S) :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (inclusion h)).comp
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ j F).toRingHom

theorem left_subset (a f b g : Fin 4) (F : Finset (Fin 4)) (h : position a f b g ⊆ F) :
    rays a f b g ⊆ F.image (e11AffineChartGlobalCell (atlasIndex a f)) := by
  rw [← position_image]
  exact Finset.image_subset_image h

theorem right_subset (a f b g : Fin 4) (F : Finset (Fin 4)) (h : position b g a f ⊆ F) :
    rays a f b g ⊆ F.image (e11AffineChartGlobalCell (atlasIndex b g)) := by
  rw [rays, Finset.inter_comm, ← rays, ← position_image]
  exact Finset.image_subset_image h

def left (a f b g : Fin 4) :
    Face a f b g ⟶ E11AffineChartFaceOpen ℂ (atlasIndex a f) boundaryFace :=
  Spec.map (CommRingCat.ofHom (restrictHom (atlasIndex a f) boundaryFace _ (left_subset a f b g _ Finset.inter_subset_left)))

def right (a f b g : Fin 4) :
    Face a f b g ⟶ E11AffineChartFaceOpen ℂ (atlasIndex b g) boundaryFace :=
  Spec.map (CommRingCat.ofHom (restrictHom (atlasIndex b g) boundaryFace _ (right_subset a f b g _ Finset.inter_subset_left)))

def faceEquiv (j : E11AffineChartIndex) (F : Finset (Fin 4)) (S : Finset RefinedRay)
    (h : F.image (e11AffineChartGlobalCell j) = S) :
    e11AffineChartFaceDualSemigroup j F ≃+ refinedFaceDualSemigroup S where
  toFun := inclusion h.ge
  invFun m := ⟨m.val, fun r hr => m.property r (h ▸ hr)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl

def localIso (j : E11AffineChartIndex) (F : Finset (Fin 4)) (S : Finset RefinedRay)
    (h : F.image (e11AffineChartGlobalCell j) = S) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ (refinedFaceDualSemigroup S))) ≅ E11AffineChartFaceOpen ℂ j F :=
  Scheme.Spec.mapIso
    (((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ j F).trans
      (AddMonoidAlgebra.mapDomainRingEquiv ℂ (faceEquiv j F S h))).toCommRingCatIso.op)

/-- The map into the affine chart is independent of the intermediate face. -/
theorem restrict_chart (a f : Fin 4) (S : Finset RefinedRay) (F H : Finset (Fin 4))
    (hf : S ⊆ F.image (e11AffineChartGlobalCell (atlasIndex a f)))
    (hh : S ⊆ H.image (e11AffineChartGlobalCell (atlasIndex a f))) :
    Spec.map (CommRingCat.ofHom (restrictHom (atlasIndex a f) F S hf)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) F =
    Spec.map (CommRingCat.ofHom (restrictHom (atlasIndex a f) H S hh)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) H := by
  change Spec.map (CommRingCat.ofHom (restrictHom _ _ _ hf)) ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) =
    Spec.map (CommRingCat.ofHom (restrictHom _ _ _ hh)) ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h => Spec.map (CommRingCat.ofHom h))
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (polynomialIso a f).symm.surjective x
  have hmono (d : Fin 4 →₀ ℕ) (c : ℂ) :
      restrictHom _ _ _ hf (algebraMap _ _ ((polynomialIso a f).symm (MvPolynomial.monomial d c))) =
      restrictHom _ _ _ hh (algebraMap _ _ ((polynomialIso a f).symm (MvPolynomial.monomial d c))) := by
    change AddMonoidAlgebra.mapDomain (inclusion hf)
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex a f) F
        (algebraMap _ _ ((polynomialIso a f).symm (MvPolynomial.monomial d c)))) =
      AddMonoidAlgebra.mapDomain (inclusion hh)
        (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex a f) H
          (algebraMap _ _ ((polynomialIso a f).symm (MvPolynomial.monomial d c))))
    dsimp only [polynomialIso]
    rw [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
      e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    congr 1
  have he : ((restrictHom _ _ _ hf).comp (algebraMap _ _)).comp (polynomialIso a f).symm.toRingHom =
      ((restrictHom _ _ _ hh).comp (algebraMap _ _)).comp (polynomialIso a f).symm.toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      exact hmono 0 c
    · intro d
      exact hmono d 1
  exact RingHom.congr_fun he p

theorem left_chart (a f b g : Fin 4) :
    left a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace =
      (localIso _ _ _ (position_image a f b g)).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex a f) (position a f b g) :=
  restrict_chart a f _ _ _ _ (position_image a f b g).ge

theorem right_chart (a f b g : Fin 4) :
    right a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex b g) boundaryFace =
      (localIso _ _ _ ((position_image b g a f).trans (Finset.inter_comm _ _))).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex b g) (position b g a f) :=
  restrict_chart b g _ _ _ _ ((position_image b g a f).trans (Finset.inter_comm _ _)).ge

def overlapLeft (a f b g : Fin 4) :=
  restrictHom (atlasIndex a f) (e11AffineChartOverlapFace (atlasIndex a f) (atlasIndex b g))
    (rays a f b g) (left_subset a f b g _ Finset.inter_subset_right)

def overlapRight (a f b g : Fin 4) :=
  restrictHom (atlasIndex b g) (e11AffineChartOverlapFace (atlasIndex b g) (atlasIndex a f))
    (rays a f b g) (right_subset a f b g _ Finset.inter_subset_right)

theorem overlap_scheme (a f b g : Fin 4) :
    Spec.map (CommRingCat.ofHom (overlapLeft a f b g)) ≫
      (e11AffineChartOverlapSchemeIso ℂ (atlasIndex a f) (atlasIndex b g)).hom =
      Spec.map (CommRingCat.ofHom (overlapRight a f b g)) := by
  apply OriginalCrossedAtlasFaceMaps.spec_map_transition
  intro x
  let e := e11AffineChartOverlapDualSemigroupEquiv (atlasIndex a f) (atlasIndex b g)
  let l := inclusion (left_subset a f b g _ Finset.inter_subset_right)
  let r := inclusion (right_subset a f b g _ Finset.inter_subset_right)
  let A := e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex a f)
    (e11AffineChartOverlapFace (atlasIndex a f) (atlasIndex b g))
  let B := e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex b g)
    (e11AffineChartOverlapFace (atlasIndex b g) (atlasIndex a f))
  change AddMonoidAlgebra.mapDomain r
      (B (B.symm (AddMonoidAlgebra.mapDomain e (A x)))) =
      AddMonoidAlgebra.mapDomain l (A x)
  rw [RingEquiv.apply_symm_apply]
  have hm : r.comp e.toAddMonoidHom = l := by
    apply AddMonoidHom.ext
    intro m
    exact Subtype.ext rfl
  have hr := congrArg (AddMonoidAlgebra.mapDomainRingHom ℂ) hm
  rw [AddMonoidAlgebra.mapDomainRingHom_comp] at hr
  exact RingHom.congr_fun hr (A x)

theorem chart_indices (a f b g : Fin 4) :
    atlasIndex a f = atlasIndex b g → a = b ∧ f = g := by
  intro h
  have hval := congrArg Fin.val h
  change 80 + (exceptionalIndex a f).val = 80 + (exceptionalIndex b g).val at hval
  have hidx : exceptionalIndex a f = exceptionalIndex b g := Fin.ext (Nat.add_left_cancel hval)
  exact (by decide +kernel : ∀ a f b g : Fin 4,
    exceptionalIndex a f = exceptionalIndex b g → a = b ∧ f = g) a f b g hidx

theorem glued_agreement (a f b g : Fin 4) :
    left a f b g ≫ faceToGlued a f = right a f b g ≫ faceToGlued b g := by
  by_cases hi : atlasIndex a f = atlasIndex b g
  · obtain ⟨rfl, rfl⟩ := chart_indices a f b g hi
    rfl
  · have ht := OriginalCrossedRawSpanAgreement.transition_glued
      (exceptionalIndex a f) (exceptionalIndex b g)
    change (e11ToricFaceTransition ℂ (atlasIndex a f) (atlasIndex b g)).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex b g) _ ≫ G.ι (exceptionalIndex b g) =
      e11AffineChartFaceOpenι ℂ (atlasIndex a f) _ ≫ G.ι (exceptionalIndex a f) at ht
    rw [e11ToricFaceTransition, dif_neg hi] at ht
    have hl : left a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace =
        Spec.map (CommRingCat.ofHom (overlapLeft a f b g)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) _ :=
      restrict_chart a f _ _ _ _ _
    have hr : right a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex b g) boundaryFace =
        Spec.map (CommRingCat.ofHom (overlapRight a f b g)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex b g) _ :=
      restrict_chart b g _ _ _ _ _
    change left a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace ≫ G.ι _ =
      right a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex b g) boundaryFace ≫ G.ι _
    let L := Spec.map (CommRingCat.ofHom (overlapLeft a f b g))
    let R := Spec.map (CommRingCat.ofHom (overlapRight a f b g))
    let T := (e11AffineChartOverlapSchemeIso ℂ (atlasIndex a f) (atlasIndex b g)).hom
    let l := G.ι (exceptionalIndex a f)
    let r := G.ι (exceptionalIndex b g)
    let p := e11AffineChartFaceOpenι ℂ (atlasIndex a f) (e11AffineChartOverlapFace (atlasIndex a f) (atlasIndex b g))
    let q := e11AffineChartFaceOpenι ℂ (atlasIndex b g) (e11AffineChartOverlapFace (atlasIndex b g) (atlasIndex a f))
    have hL := (Category.assoc (left a f b g) _ l).symm.trans
      ((congrArg (fun m => m ≫ l) hl).trans (Category.assoc L p l))
    have hR := (Category.assoc (right a f b g) _ r).symm.trans
      ((congrArg (fun m => m ≫ r) hr).trans (Category.assoc R q r))
    have hM : L ≫ p ≫ l = R ≫ q ≫ r :=
      (congrArg (fun m => L ≫ m) ht.symm).trans
        ((Category.assoc L T (q ≫ r)).symm.trans
          (congrArg (fun m => m ≫ q ≫ r) (overlap_scheme a f b g)))
    exact hL.trans (hM.trans hR.symm)

def toRaw (a f b g : Fin 4) : Face a f b g ⟶ G.glued := left a f b g ≫ faceToGlued a f

instance toRaw_open (a f b g : Fin 4) : IsOpenImmersion (toRaw a f b g) := by
  change IsOpenImmersion (left a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace ≫ G.ι (exceptionalIndex a f))
  erw [← Category.assoc, left_chart]
  let e := localIso _ _ _ (position_image a f b g)
  letI : IsIso e.hom := e.isIso_hom
  have h := @IsOpenImmersion.comp _ _ _ e.hom
    (e11AffineChartFaceOpenι ℂ (atlasIndex a f) (position a f b g)) inferInstance
    (e11AffineChartFaceOpen_isOpenImmersion ℂ (atlasIndex a f) (position a f b g))
  exact @IsOpenImmersion.comp _ _ _ _ (G.ι (exceptionalIndex a f)) h
    (G.ι_isOpenImmersion (exceptionalIndex a f))

theorem overlap_range (a f b g : Fin 4) :
    Set.range (G.f (exceptionalIndex a f) (exceptionalIndex b g)) =
      Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex a f) (e11AffineChartOverlapFace (atlasIndex a f) (atlasIndex b g))) := by
  change Set.range ((e11ToricSchemeGlueData ℂ).f (atlasIndex a f) (atlasIndex b g)) = _
  exact (congrArg (fun m : _ ⟶ _ => Set.range m)
    (e11ToricOverlapIso_hom_faceOpenι ℂ (atlasIndex a f) (atlasIndex b g)).symm).trans
    (OriginalCrossedRawIntersectionPullback.range_iso_comp
      (e11ToricOverlapIso ℂ (atlasIndex a f) (atlasIndex b g)) _)

theorem raw_range (a f b g : Fin 4) : Set.range (toRaw a f b g) =
    Set.range (faceToGlued a f) ∩ Set.range (faceToGlued b g) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨left a f b g w, rfl⟩,
      ⟨right a f b g w, (congrArg (fun m => m w) (glued_agreement a f b g)).symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    let x := e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace u
    have hx : G.ι (exceptionalIndex a f) x = z := hu
    have hz : G.ι (exceptionalIndex a f) x ∈ Set.range (G.ι (exceptionalIndex b g)) :=
      ⟨e11AffineChartFaceOpenι ℂ (atlasIndex b g) boundaryFace v, hv.trans hx.symm⟩
    have hov := (scheme_glueData_ι_mem_range_iff G (exceptionalIndex b g) (exceptionalIndex a f) x).mp hz
    rw [overlap_range] at hov
    have hs : x ∈ Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex a f) (position a f b g)) := by
      rw [position, range_face_inter]
      exact ⟨⟨u, rfl⟩, hov⟩
    have hr : Set.range (left a f b g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex a f) boundaryFace) =
        Set.range (e11AffineChartFaceOpenι ℂ (atlasIndex a f) (position a f b g)) := by
      rw [left_chart, OriginalCrossedRawIntersectionPullback.range_iso_comp]
    rw [← hr] at hs
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, (congrArg (G.ι (exceptionalIndex a f)) hw).trans hx⟩

def rawIso (a f b g : Fin 4) : pullback (faceToGlued a f) (faceToGlued b g) ≅ Face a f b g :=
  pullbackIsoOfRangeInter _ _ (toRaw a f b g) (raw_range a f b g)

@[reassoc] theorem rawIso_fst (a f b g : Fin 4) : (rawIso a f b g).inv ≫ pullback.fst _ _ = left a f b g :=
  pullbackIsoOfRangeInter_inv_fst _ _ _ (raw_range a f b g) _ rfl

@[reassoc] theorem rawIso_snd (a f b g : Fin 4) : (rawIso a f b g).inv ≫ pullback.snd _ _ = right a f b g :=
  pullbackIsoOfRangeInter_inv_snd _ _ _ (raw_range a f b g) _ (glued_agreement a f b g).symm

theorem raw_isPullback (a f b g : Fin 4) : IsPullback (left a f b g) (right a f b g)
    (faceToGlued a f) (faceToGlued b g) := by
  apply (IsPullback.of_hasPullback (faceToGlued a f) (faceToGlued b g)).of_iso
    (rawIso a f b g) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← rawIso_fst, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← rawIso_snd, Iso.hom_inv_id_assoc]
  · simp
  · simp


end OriginalMixedRawFace
end
end E11Paper1




