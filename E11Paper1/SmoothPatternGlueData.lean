module

public import E11Paper1.SmoothConeGeometricOverlapSchemes

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-!
# Fixed-chart gluing data for the smooth eight-cell patterns

Charts are the literal polynomial spectra, overlaps are the literal
common-face localizations with their localization open immersions, and the
transitions are the supplied common-face transition isomorphisms. The
pullback of two overlaps inside a chart is identified with the localization
at the triple face, and the triple-pullback cocycle is deduced from the
matching-face ring cocycle.
-/

/-! ## Generic facts on open immersions and localizations -/

/-- Two open immersions whose ranges intersect in the range of a third open
immersion factoring through both: the pullback is that third scheme. -/
def pullbackIsoOfRangeInter {X₁ X₂ Y W : Scheme.{u}} (ι₁ : X₁ ⟶ Y) (ι₂ : X₂ ⟶ Y)
    [IsOpenImmersion ι₁] [IsOpenImmersion ι₂] (ι : W ⟶ Y) [IsOpenImmersion ι]
    (hr : Set.range ι = Set.range ι₁ ∩ Set.range ι₂) :
    pullback ι₁ ι₂ ≅ W :=
  IsOpenImmersion.isoOfRangeEq (pullback.fst ι₁ ι₂ ≫ ι₁) ι
    (by rw [IsOpenImmersion.range_pullback_to_base_of_left, hr])

theorem pullbackIsoOfRangeInter_inv_fst {X₁ X₂ Y W : Scheme.{u}} (ι₁ : X₁ ⟶ Y)
    (ι₂ : X₂ ⟶ Y) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂] (ι : W ⟶ Y)
    [IsOpenImmersion ι] (hr : Set.range ι = Set.range ι₁ ∩ Set.range ι₂)
    (a : W ⟶ X₁) (ha : a ≫ ι₁ = ι) :
    (pullbackIsoOfRangeInter ι₁ ι₂ ι hr).inv ≫ pullback.fst ι₁ ι₂ = a := by
  rw [← cancel_mono ι₁, Category.assoc, ha]
  exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

theorem pullbackIsoOfRangeInter_inv_snd {X₁ X₂ Y W : Scheme.{u}} (ι₁ : X₁ ⟶ Y)
    (ι₂ : X₂ ⟶ Y) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂] (ι : W ⟶ Y)
    [IsOpenImmersion ι] (hr : Set.range ι = Set.range ι₁ ∩ Set.range ι₂)
    (b : W ⟶ X₂) (hb : b ≫ ι₂ = ι) :
    (pullbackIsoOfRangeInter ι₁ ι₂ ι hr).inv ≫ pullback.snd ι₁ ι₂ = b := by
  rw [← cancel_mono ι₂, Category.assoc, hb, ← pullback.condition]
  exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

theorem range_localizationAwaySpecι {A : Type} [CommRing A] (f : A) :
    Set.range (localizationAwaySpecι A f) =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

theorem isIso_localizationAwaySpecι_of_isUnit {A : Type} [CommRing A] (f : A)
    (hf : IsUnit f) : IsIso (localizationAwaySpecι A f) := by
  let e : A ≃ₐ[A] Localization.Away f :=
    IsLocalization.atUnits A (Submonoid.powers f) (S := Localization.Away f)
      (by
        rintro _ ⟨n, rfl⟩
        exact hf.pow n)
  have he : CommRingCat.ofHom (algebraMap A (Localization.Away f)) =
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom := by
    ext x
    exact (e.commutes x).symm
  unfold localizationAwaySpecι
  rw [he]
  infer_instance

/-! ## Face opens of the polynomial chart -/

instance smoothFaceOpenι_isOpenImmersion_inst
    (R : Type) [CommRing R] (face : Finset (Fin 4)) :
    IsOpenImmersion (smoothFaceOpenι R face) :=
  smoothFaceOpenι_isOpenImmersion R face

theorem mem_basicOpen_faceComplementPolynomial (R : Type) [CommRing R]
    (face : Finset (Fin 4)) (p : PrimeSpectrum (MvPolynomial (Fin 4) R)) :
    p ∈ PrimeSpectrum.basicOpen (faceComplementPolynomial R face) ↔
      ∀ k ∉ face, MvPolynomial.X k ∉ p.asIdeal := by
  rw [PrimeSpectrum.mem_basicOpen, faceComplementPolynomial, Ideal.IsPrime.prod_mem_iff]
  simp

theorem range_smoothFaceOpenι_inter (R : Type) [CommRing R]
    (F₁ F₂ : Finset (Fin 4)) :
    Set.range (smoothFaceOpenι R (F₁ ∩ F₂)) =
      Set.range (smoothFaceOpenι R F₁) ∩ Set.range (smoothFaceOpenι R F₂) := by
  simp only [smoothFaceOpenι, range_localizationAwaySpecι]
  ext p
  change p ∈ PrimeSpectrum.basicOpen (faceComplementPolynomial R (F₁ ∩ F₂)) ↔
    p ∈ PrimeSpectrum.basicOpen (faceComplementPolynomial R F₁) ∧
      p ∈ PrimeSpectrum.basicOpen (faceComplementPolynomial R F₂)
  simp only [mem_basicOpen_faceComplementPolynomial, Finset.mem_inter, not_and_or]
  constructor
  · intro h
    exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩
  · rintro ⟨h₁, h₂⟩ k (hk | hk)
    · exact h₁ k hk
    · exact h₂ k hk

theorem faceComplementPolynomial_univ (R : Type) [CommRing R] :
    faceComplementPolynomial R Finset.univ = 1 := by
  simp [faceComplementPolynomial]

theorem isIso_smoothFaceOpenι_univ (R : Type) [CommRing R] :
    IsIso (smoothFaceOpenι R Finset.univ) := by
  unfold smoothFaceOpenι
  apply isIso_localizationAwaySpecι_of_isUnit
  rw [faceComplementPolynomial_univ]
  exact isUnit_one

/-- Restriction between face opens, as the spectrum of the existing
localization restriction. -/
def smoothFaceOpenRestrict (R : Type) [CommRing R] {small big : Finset (Fin 4)}
    (h : small ⊆ big) : SmoothFaceOpen R small ⟶ SmoothFaceOpen R big :=
  Spec.map (CommRingCat.ofHom (faceLocalizationRestriction R h))

@[reassoc]
theorem smoothFaceOpenRestrict_ι (R : Type) [CommRing R] {small big : Finset (Fin 4)}
    (h : small ⊆ big) :
    smoothFaceOpenRestrict R h ≫ smoothFaceOpenι R big = smoothFaceOpenι R small := by
  unfold smoothFaceOpenRestrict smoothFaceOpenι localizationAwaySpecι
  rw [← Spec.map_comp]
  congr 1
  ext1
  change (faceLocalizationRestriction R h).comp
      (algebraMap (MvPolynomial (Fin 4) R)
        (Localization.Away (faceComplementPolynomial R big))) = _
  unfold faceLocalizationRestriction
  exact IsLocalization.Away.lift_comp (x := faceComplementPolynomial R big) _

/-! ## Ring-level identities for the transitions -/

theorem smoothCellCommonRayFace_self (c : SmoothCell) :
    smoothCellCommonRayFace c c = Finset.univ := by
  ext k
  simp [smoothCellCommonRayFace]

theorem smoothMatchingFacesTransition_self (R : Type) [CommRing R]
    (c : SmoothCell) (hc hc' : IsUnit (smoothRelativeCellMatrix c).det)
    (f : Finset (Fin 4)) (h : f.image c = f.image c) :
    smoothMatchingFacesTransition R c hc c hc' f f h = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro x
  change (smoothCellFaceLocalizationEquiv R c hc' f).symm
      (AddMonoidAlgebra.mapDomainRingEquiv R (smoothMatchingFacesDualEquiv c c f f h)
        (smoothCellFaceLocalizationEquiv R c hc f x)) = x
  have hid : ∀ y : AddMonoidAlgebra R (smoothCellFaceDualSemigroup c f),
      AddMonoidAlgebra.mapDomainRingEquiv R (smoothMatchingFacesDualEquiv c c f f h) y = y := by
    intro y
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv]
    apply Finsupp.ext
    intro m
    rw [Finsupp.equivMapDomain_apply]
    rfl
  rw [hid]
  exact (smoothCellFaceLocalizationEquiv R c hc f).symm_apply_apply x

theorem smoothCommonFaceSchemeIso_self_hom (R : Type) [CommRing R]
    (c : SmoothCell) (hc hc' : IsUnit (smoothRelativeCellMatrix c).det) :
    (smoothCommonFaceSchemeIso R c hc c hc').hom = 𝟙 _ := by
  unfold smoothCommonFaceSchemeIso
  rw [← smoothMatchingFacesTransition_pair, smoothMatchingFacesTransition_self,
    specIsoOfRingEquiv_refl]
  rfl

theorem specIsoOfRingEquiv_hom_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (e : A ≃+* B) (f : B ≃+* C) :
    (specIsoOfRingEquiv e).hom ≫ (specIsoOfRingEquiv f).hom =
      (specIsoOfRingEquiv (e.trans f)).hom :=
  congrArg Iso.hom (specIsoOfRingEquiv_trans e f)

/-! ## The fixed-chart glue data of a certified pattern -/

section Pattern

variable (R : Type) [CommRing R] (P : List SmoothCell)

theorem smoothPatternGet_isUnit (hP : P ∈ smoothDistinctPatternCellLists)
    (i : Fin P.length) : IsUnit (smoothRelativeCellMatrix (P.get i)).det :=
  smoothDistinctPatternCell_isUnit_det (List.mem_flatten.mpr ⟨P, hP, List.get_mem P i⟩)

/-- The common-ray face of chart `i` towards chart `j`. -/
abbrev smoothPatternPairFace (i j : Fin P.length) : Finset (Fin 4) :=
  smoothCellCommonRayFace (P.get i) (P.get j)

/-- The common-ray face of chart `i` towards charts `j` and `k`. -/
abbrev smoothPatternTripleFace (i j k : Fin P.length) : Finset (Fin 4) :=
  smoothCellTripleRayFace (P.get i) (P.get j) (P.get k)

theorem smoothPatternTripleFace_image (i j k : Fin P.length) :
    (smoothPatternTripleFace P i j k).image (P.get i) =
      (smoothPatternTripleFace P j k i).image (P.get j) := by
  rw [smoothCellTripleRayFace_image, smoothCellTripleRayFace_image]
  ext r
  simp only [Finset.mem_inter]
  tauto

theorem smoothPatternTripleFace_sub_left (i j k : Fin P.length) :
    smoothPatternTripleFace P i j k ⊆ smoothPatternPairFace P i j :=
  Finset.inter_subset_left

theorem smoothPatternTripleFace_sub_right (i j k : Fin P.length) :
    smoothPatternTripleFace P i j k ⊆ smoothPatternPairFace P i k :=
  Finset.inter_subset_right

/-- The pullback of two overlaps inside chart `i` is the triple-face open. -/
def smoothPatternTriplePullbackIso (i j k : Fin P.length) :
    pullback (smoothFaceOpenι R (smoothPatternPairFace P i j))
        (smoothFaceOpenι R (smoothPatternPairFace P i k)) ≅
      SmoothFaceOpen R (smoothPatternTripleFace P i j k) :=
  pullbackIsoOfRangeInter _ _ (smoothFaceOpenι R (smoothPatternTripleFace P i j k))
    (range_smoothFaceOpenι_inter R _ _)

@[reassoc]
theorem smoothPatternTriplePullbackIso_inv_fst (i j k : Fin P.length) :
    (smoothPatternTriplePullbackIso R P i j k).inv ≫ pullback.fst _ _ =
      smoothFaceOpenRestrict R (smoothPatternTripleFace_sub_left P i j k) :=
  pullbackIsoOfRangeInter_inv_fst _ _ _ _ _ (smoothFaceOpenRestrict_ι R _)

@[reassoc]
theorem smoothPatternTriplePullbackIso_inv_snd (i j k : Fin P.length) :
    (smoothPatternTriplePullbackIso R P i j k).inv ≫ pullback.snd _ _ =
      smoothFaceOpenRestrict R (smoothPatternTripleFace_sub_right P i j k) :=
  pullbackIsoOfRangeInter_inv_snd _ _ _ _ _ (smoothFaceOpenRestrict_ι R _)

theorem smoothPatternTriplePullbackIso_fst (i j k : Fin P.length) :
    pullback.fst (smoothFaceOpenι R (smoothPatternPairFace P i j))
        (smoothFaceOpenι R (smoothPatternPairFace P i k)) =
      (smoothPatternTriplePullbackIso R P i j k).hom ≫
        smoothFaceOpenRestrict R (smoothPatternTripleFace_sub_left P i j k) := by
  rw [← smoothPatternTriplePullbackIso_inv_fst, Iso.hom_inv_id_assoc]

variable (hP : P ∈ smoothDistinctPatternCellLists)

/-- The actual transition between triple-face opens. -/
def smoothPatternTripleTransition (i j k : Fin P.length) :
    SmoothFaceOpen R (smoothPatternTripleFace P i j k) ≅
      SmoothFaceOpen R (smoothPatternTripleFace P j k i) :=
  specIsoOfRingEquiv (smoothMatchingFacesTransition R (P.get i)
    (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j)
    (smoothPatternTripleFace P i j k) (smoothPatternTripleFace P j k i)
    (smoothPatternTripleFace_image P i j k))

/-- The supplied pair transition. -/
abbrev smoothPatternPairTransition (i j : Fin P.length) :
    SmoothFaceOpen R (smoothPatternPairFace P i j) ≅
      SmoothFaceOpen R (smoothPatternPairFace P j i) :=
  smoothCommonFaceSchemeIso R (P.get i) (smoothPatternGet_isUnit P hP i)
    (P.get j) (smoothPatternGet_isUnit P hP j)

theorem specIsoOfRingEquiv_hom_eq {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (specIsoOfRingEquiv e).hom = Spec.map (CommRingCat.ofHom e.symm.toRingHom) :=
  rfl

theorem specIsoOfRingEquiv_square {A B C D : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (σ : A ≃+* B) (θ : C ≃+* D) (ri : C →+* A) (rj : D →+* B)
    (h : ∀ x, σ.symm (rj x) = ri (θ.symm x)) :
    (specIsoOfRingEquiv σ).hom ≫ Spec.map (CommRingCat.ofHom rj) =
      Spec.map (CommRingCat.ofHom ri) ≫ (specIsoOfRingEquiv θ).hom := by
  rw [specIsoOfRingEquiv_hom_eq, specIsoOfRingEquiv_hom_eq, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact h x

theorem smoothPatternTriple_ring_square (i j k : Fin P.length)
    (x : Localization.Away (faceComplementPolynomial R (smoothPatternPairFace P j i))) :
    (smoothMatchingFacesTransition R (P.get i)
      (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j)
      (smoothPatternTripleFace P i j k) (smoothPatternTripleFace P j k i)
      (smoothPatternTripleFace_image P i j k)).symm
        (faceLocalizationRestriction R (smoothPatternTripleFace_sub_right P j k i) x) =
      faceLocalizationRestriction R (smoothPatternTripleFace_sub_left P i j k)
        ((smoothCellCommonFaceTransition R (P.get i)
          (smoothPatternGet_isUnit P hP i) (P.get j)
          (smoothPatternGet_isUnit P hP j)).symm x) := by
  have hnat := RingHom.congr_fun (smoothMatchingFacesTransition_natural R (P.get i)
    (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j)
    (smoothPatternTripleFace_sub_left P i j k) (smoothPatternTripleFace_sub_right P j k i)
    (smoothPatternTripleFace_image P i j k) (smoothCellCommonRayFace_images_agree _ _))
  rw [smoothMatchingFacesTransition_pair] at hnat
  apply (smoothMatchingFacesTransition R (P.get i)
      (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j)
      (smoothPatternTripleFace P i j k) (smoothPatternTripleFace P j k i)
      (smoothPatternTripleFace_image P i j k)).injective
  rw [RingEquiv.apply_symm_apply]
  have h := hnat ((smoothCellCommonFaceTransition R (P.get i)
    (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j)).symm x)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.apply_symm_apply] at h
  exact h.symm

@[reassoc]
theorem smoothPatternTripleTransition_restrict (i j k : Fin P.length) :
    (smoothPatternTripleTransition R P hP i j k).hom ≫
        smoothFaceOpenRestrict R (smoothPatternTripleFace_sub_right P j k i) =
      smoothFaceOpenRestrict R (smoothPatternTripleFace_sub_left P i j k) ≫
        (smoothPatternPairTransition R P hP i j).hom :=
  specIsoOfRingEquiv_square _ _ _ _ (smoothPatternTriple_ring_square R P hP i j k)

@[reassoc]
theorem smoothPatternTripleTransition_cocycle (i j k : Fin P.length) :
    (smoothPatternTripleTransition R P hP i j k).hom ≫
        (smoothPatternTripleTransition R P hP j k i).hom ≫
          (smoothPatternTripleTransition R P hP k i j).hom = 𝟙 _ := by
  unfold smoothPatternTripleTransition
  rw [specIsoOfRingEquiv_hom_comp, specIsoOfRingEquiv_hom_comp,
    smoothMatchingFacesTransition_cocycle, smoothMatchingFacesTransition_cocycle,
    smoothMatchingFacesTransition_self, specIsoOfRingEquiv_refl]
  rfl

/-- The triple-pullback transition `t'`. -/
def smoothPatternGlueT' (i j k : Fin P.length) :
    pullback (smoothFaceOpenι R (smoothPatternPairFace P i j))
        (smoothFaceOpenι R (smoothPatternPairFace P i k)) ⟶
      pullback (smoothFaceOpenι R (smoothPatternPairFace P j k))
        (smoothFaceOpenι R (smoothPatternPairFace P j i)) :=
  (smoothPatternTriplePullbackIso R P i j k).hom ≫
    (smoothPatternTripleTransition R P hP i j k).hom ≫
      (smoothPatternTriplePullbackIso R P j k i).inv

theorem smoothPatternGlueT'_fac (i j k : Fin P.length) :
    smoothPatternGlueT' R P hP i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (smoothPatternPairTransition R P hP i j).hom := by
  unfold smoothPatternGlueT'
  rw [Category.assoc, Category.assoc, smoothPatternTriplePullbackIso_inv_snd,
    smoothPatternTripleTransition_restrict, smoothPatternTriplePullbackIso_fst,
    Category.assoc]

theorem smoothPatternGlueT'_cocycle (i j k : Fin P.length) :
    smoothPatternGlueT' R P hP i j k ≫ smoothPatternGlueT' R P hP j k i ≫
      smoothPatternGlueT' R P hP k i j = 𝟙 _ := by
  unfold smoothPatternGlueT'
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [smoothPatternTripleTransition_cocycle_assoc, Iso.hom_inv_id]

/-- Genuine scheme glue data: fixed polynomial charts, literal face-open
overlaps, localization open immersions and the supplied transitions. -/
def smoothPatternGlueData : Scheme.GlueData where
  J := Fin P.length
  U _ := Spec (CommRingCat.of (MvPolynomial (Fin 4) R))
  V ij := SmoothFaceOpen R (smoothPatternPairFace P ij.1 ij.2)
  f i j := smoothFaceOpenι R (smoothPatternPairFace P i j)
  f_id i := by
    show IsIso (smoothFaceOpenι R (smoothCellCommonRayFace (P.get i) (P.get i)))
    rw [smoothCellCommonRayFace_self]
    exact isIso_smoothFaceOpenι_univ R
  f_open _ _ := inferInstance
  t i j := (smoothPatternPairTransition R P hP i j).hom
  t_id i := smoothCommonFaceSchemeIso_self_hom R _ _ _
  t' i j k := smoothPatternGlueT' R P hP i j k
  t_fac i j k := smoothPatternGlueT'_fac R P hP i j k
  cocycle i j k := smoothPatternGlueT'_cocycle R P hP i j k

end Pattern

end

end E11Paper1
