module

public import E11Paper1.SmoothCharacterChartMaps
public import E11Paper1.ToricSchemeGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

/-!
# Morphisms of the fixed smooth-pattern gluing from chart and face maps

Chart ring maps together with lifts to the literal common-face localizations
that commute with the supplied common-face transitions glue to a morphism of
the FIXED glued pattern schemes (no alternative gluing is introduced).  The
lattice-character maps of `SmoothCharacterChartMaps` give such data for every
coefficient map and every lattice character.
-/

/-- Glued schemes are determined by their chart restrictions. -/
theorem scheme_glueData_hom_ext (D : Scheme.GlueData) {Z : Scheme} (f g : D.glued ⟶ Z)
    (h : ∀ i, D.ι i ≫ f = D.ι i ≫ g) : f = g :=
  D.openCover.hom_ext f g h

/-- A point of chart `j` lies in the image of chart `i` exactly when it lies in
the overlap `V j i`. -/
theorem scheme_glueData_ι_mem_range_iff (D : Scheme.GlueData) (i j : D.J)
    (z : D.U j) : D.ι j z ∈ Set.range (D.ι i) ↔ z ∈ Set.range (D.f j i) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, -, hv⟩ := (D.ι_eq_iff i j x z).mp hx
    exact ⟨D.t i j v, by simpa using hv⟩
  · rintro ⟨v, rfl⟩
    refine ⟨D.f i j (D.t j i v), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    simp only [Scheme.GlueData.glue_condition]

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-- A chart map with a localization lift gives the square of face opens. -/
theorem smoothFaceOpenι_spec_square (face : Finset (Fin 4))
    (Φ : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 4) R')
    (F : Localization.Away (faceComplementPolynomial R face) →+*
      Localization.Away (faceComplementPolynomial R' face))
    (hF : F.comp (algebraMap _ _) = (algebraMap _ _).comp Φ) :
    Spec.map (CommRingCat.ofHom F) ≫ smoothFaceOpenι R face =
      smoothFaceOpenι R' face ≫ Spec.map (CommRingCat.ofHom Φ) := by
  unfold smoothFaceOpenι localizationAwaySpecι
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact hF

section Pattern

variable (P : List SmoothCell) (hP : P ∈ smoothDistinctPatternCellLists)

/-- Gluing data for a morphism of fixed pattern schemes. -/
structure SmoothPatternChartMapData (R R' : Type) [CommRing R] [CommRing R'] where
  chart : Fin P.length → (MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 4) R')
  face : ∀ i j : Fin P.length,
    Localization.Away (faceComplementPolynomial R (smoothPatternPairFace P i j)) →+*
      Localization.Away (faceComplementPolynomial R' (smoothPatternPairFace P i j))
  face_lift : ∀ i j, (face i j).comp (algebraMap _ _) = (algebraMap _ _).comp (chart i)
  face_transition : ∀ i j x,
    smoothCellCommonFaceTransition R' (P.get i) (smoothPatternGet_isUnit P hP i)
        (P.get j) (smoothPatternGet_isUnit P hP j) (face i j x) =
      face j i (smoothCellCommonFaceTransition R (P.get i) (smoothPatternGet_isUnit P hP i)
        (P.get j) (smoothPatternGet_isUnit P hP j) x)

variable {P hP}

theorem smoothPatternGlueData_f (i j : Fin P.length) :
    (smoothPatternGlueData R P hP).f i j = smoothFaceOpenι R (smoothPatternPairFace P i j) :=
  rfl

theorem smoothPatternGlueData_t (i j : Fin P.length) :
    (smoothPatternGlueData R P hP).t i j = (smoothPatternPairTransition R P hP i j).hom :=
  rfl

@[reassoc]
theorem smoothPatternGlue_condition (i j : Fin P.length) :
    (smoothPatternPairTransition R P hP i j).hom ≫
        smoothFaceOpenι R (smoothPatternPairFace P j i) ≫ (smoothPatternGlueData R P hP).ι j =
      smoothFaceOpenι R (smoothPatternPairFace P i j) ≫ (smoothPatternGlueData R P hP).ι i :=
  (smoothPatternGlueData R P hP).glue_condition i j

@[reassoc]
theorem SmoothPatternChartMapData.transition_square
    (M : SmoothPatternChartMapData P hP R R') (i j : Fin P.length) :
    (smoothPatternPairTransition R' P hP i j).hom ≫
        Spec.map (CommRingCat.ofHom (M.face j i)) =
      Spec.map (CommRingCat.ofHom (M.face i j)) ≫
        (smoothPatternPairTransition R P hP i j).hom := by
  apply specIsoOfRingEquiv_square
  intro x
  apply (smoothCellCommonFaceTransition R' (P.get i) (smoothPatternGet_isUnit P hP i)
    (P.get j) (smoothPatternGet_isUnit P hP j)).injective
  rw [RingEquiv.apply_symm_apply, M.face_transition, RingEquiv.apply_symm_apply]

theorem SmoothPatternChartMapData.compatible (M : SmoothPatternChartMapData P hP R R')
    (i j : Fin P.length) :
    smoothFaceOpenι R' (smoothPatternPairFace P i j) ≫
        Spec.map (CommRingCat.ofHom (M.chart i)) ≫ (smoothPatternGlueData R P hP).ι i =
      ((smoothPatternPairTransition R' P hP i j).hom ≫
        smoothFaceOpenι R' (smoothPatternPairFace P j i)) ≫
          Spec.map (CommRingCat.ofHom (M.chart j)) ≫ (smoothPatternGlueData R P hP).ι j := by
  rw [← Category.assoc, ← smoothFaceOpenι_spec_square _ _ _ (M.face_lift i j),
    Category.assoc, ← smoothPatternGlue_condition, Category.assoc,
    ← Category.assoc (smoothFaceOpenι R' _),
    ← smoothFaceOpenι_spec_square _ _ _ (M.face_lift j i)]
  simp only [Category.assoc]
  rw [M.transition_square_assoc]

/-- The glued morphism of fixed pattern schemes. -/
def SmoothPatternChartMapData.glued (M : SmoothPatternChartMapData P hP R R') :
    (smoothPatternGlueData R' P hP).glued ⟶ (smoothPatternGlueData R P hP).glued :=
  glueCompatibleMorphisms (smoothPatternGlueData R' P hP)
    (fun i => Spec.map (CommRingCat.ofHom (M.chart i)) ≫
      (smoothPatternGlueData R P hP).ι i)
    (fun i j => M.compatible i j)

@[reassoc (attr := simp)]
theorem SmoothPatternChartMapData.ι_glued (M : SmoothPatternChartMapData P hP R R')
    (i : Fin P.length) :
    (smoothPatternGlueData R' P hP).ι i ≫ M.glued =
      Spec.map (CommRingCat.ofHom (M.chart i)) ≫ (smoothPatternGlueData R P hP).ι i := by
  unfold SmoothPatternChartMapData.glued
  exact ι_glueCompatibleMorphisms (smoothPatternGlueData R' P hP) _ _ i

/-- Composition of chart-map data. -/
def SmoothPatternChartMapData.comp (M : SmoothPatternChartMapData P hP R R')
    (N : SmoothPatternChartMapData P hP R' R'') : SmoothPatternChartMapData P hP R R'' where
  chart i := (N.chart i).comp (M.chart i)
  face i j := (N.face i j).comp (M.face i j)
  face_lift i j := by
    rw [RingHom.comp_assoc, M.face_lift, ← RingHom.comp_assoc, N.face_lift,
      RingHom.comp_assoc]
  face_transition i j x := by
    simp only [RingHom.comp_apply]
    rw [N.face_transition, M.face_transition]

theorem SmoothPatternChartMapData.glued_comp (M : SmoothPatternChartMapData P hP R R')
    (N : SmoothPatternChartMapData P hP R' R'') :
    N.glued ≫ M.glued = (M.comp N).glued := by
  apply scheme_glueData_hom_ext
  intro i
  change Fin P.length at i
  let f := Spec.map (CommRingCat.ofHom (N.chart i))
  let g := Spec.map (CommRingCat.ofHom (M.chart i))
  have hlast : (f ≫ g) ≫ (smoothPatternGlueData R P hP).ι i =
      (smoothPatternGlueData R'' P hP).ι i ≫ (M.comp N).glued := by
    exact (congrArg (fun m => m ≫ (smoothPatternGlueData R P hP).ι i)
      (Spec.map_comp (CommRingCat.ofHom (M.chart i))
        (CommRingCat.ofHom (N.chart i))).symm).trans ((M.comp N).ι_glued i).symm
  exact (N.ι_glued_assoc i M.glued).trans
    ((Category.assoc f ((smoothPatternGlueData R' P hP).ι i) M.glued).trans
      ((congrArg (f ≫ ·) (M.ι_glued i)).trans
        ((Category.assoc f g ((smoothPatternGlueData R P hP).ι i)).symm.trans hlast)))

/-- If every chart map is the identity, so is the glued map. -/
theorem SmoothPatternChartMapData.glued_eq_id (M : SmoothPatternChartMapData P hP R R)
    (h : ∀ i, M.chart i = RingHom.id _) : M.glued = 𝟙 _ := by
  apply scheme_glueData_hom_ext
  intro i
  change Fin P.length at i
  rw [M.ι_glued i, h i, Category.comp_id,
    show CommRingCat.ofHom (RingHom.id (MvPolynomial (Fin 4) R)) = 𝟙 _ from rfl,
    Spec.map_id, Category.id_comp]

/-! ## Lattice-character data -/

variable (P hP)

/-- The chart-map data of a coefficient map and a lattice character. -/
def smoothPatternCharacterMapData (φ : R →+* R') (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) :
    SmoothPatternChartMapData P hP R R' where
  chart i := smoothCellCharacterChartHom φ χ (P.get i) (smoothPatternGet_isUnit P hP i)
  face i _ := smoothCellFaceCharacterMap φ χ (P.get i) (smoothPatternGet_isUnit P hP i) _
  face_lift _ _ := smoothCellFaceCharacterMap_lift _ _ _ _ _
  face_transition _ _ x := smoothCellFaceCharacterMap_transition _ _ _ _ _ _ x

/-- The glued semilinear character morphism of the fixed pattern schemes. -/
abbrev smoothPatternCharacterGlued (φ : R →+* R') (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) :
    (smoothPatternGlueData R' P hP).glued ⟶ (smoothPatternGlueData R P hP).glued :=
  (smoothPatternCharacterMapData P hP φ χ).glued

@[reassoc]
theorem ι_smoothPatternCharacterGlued (φ : R →+* R')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (i : Fin P.length) :
    (smoothPatternGlueData R' P hP).ι i ≫ smoothPatternCharacterGlued P hP φ χ =
      Spec.map (CommRingCat.ofHom (smoothCellCharacterChartHom φ χ (P.get i)
        (smoothPatternGet_isUnit P hP i))) ≫ (smoothPatternGlueData R P hP).ι i :=
  SmoothPatternChartMapData.ι_glued _ i

theorem smoothPatternCharacterGlued_comp (φ : R →+* R') (φ' : R' →+* R'')
    (χ : Multiplicative (Fin 4 → ℤ) →* R'ˣ) (χ' : Multiplicative (Fin 4 → ℤ) →* R''ˣ) :
    smoothPatternCharacterGlued P hP φ' χ' ≫ smoothPatternCharacterGlued P hP φ χ =
      smoothPatternCharacterGlued P hP (φ'.comp φ) (χ' * (Units.map φ'.toMonoidHom).comp χ) := by
  apply scheme_glueData_hom_ext
  intro i
  change Fin P.length at i
  let f := Spec.map (CommRingCat.ofHom (smoothCellCharacterChartHom φ' χ' (P.get i)
    (smoothPatternGet_isUnit P hP i)))
  let g := Spec.map (CommRingCat.ofHom (smoothCellCharacterChartHom φ χ (P.get i)
    (smoothPatternGet_isUnit P hP i)))
  calc
    _ = (f ≫ (smoothPatternGlueData R' P hP).ι i) ≫ smoothPatternCharacterGlued P hP φ χ :=
      ι_smoothPatternCharacterGlued_assoc P hP φ' χ' i _
    _ = f ≫ ((smoothPatternGlueData R' P hP).ι i ≫ smoothPatternCharacterGlued P hP φ χ) :=
      Category.assoc _ _ _
    _ = f ≫ (g ≫ (smoothPatternGlueData R P hP).ι i) :=
      congrArg (f ≫ ·) (ι_smoothPatternCharacterGlued P hP φ χ i)
    _ = (f ≫ g) ≫ (smoothPatternGlueData R P hP).ι i := (Category.assoc _ _ _).symm
    _ = _ := by
      dsimp only [f, g]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        smoothCellCharacterChartHom_comp φ φ' χ χ' (P.get i) (smoothPatternGet_isUnit P hP i)]
      exact (ι_smoothPatternCharacterGlued P hP (φ'.comp φ) _ i).symm

theorem smoothPatternCharacterGlued_id :
    smoothPatternCharacterGlued P hP (RingHom.id R) 1 = 𝟙 _ := by
  apply scheme_glueData_hom_ext
  intro i
  change Fin P.length at i
  rw [ι_smoothPatternCharacterGlued P hP (RingHom.id R) 1 i,
    smoothCellCharacterChartHom_id, Category.comp_id]
  rw [show CommRingCat.ofHom (RingHom.id (MvPolynomial (Fin 4) R)) = 𝟙 _ from rfl,
    Spec.map_id, Category.id_comp]

end Pattern

end

end E11Paper1
