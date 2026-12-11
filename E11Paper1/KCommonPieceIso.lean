module

public import E11Paper1.BZeroSPOverlapGeneric

@[expose] public section

/-! Whole piece-covered open comparisons using two injective embeddings into
one common ring. The common rings of the two accepted models are not required
to map back to each other. All actual intersection unit conditions are retained. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Data of a piecewise comparison between two K-glued schemes. -/
structure KCommonPieceIsoData (D D' : KGlueInput) (L : Type) [CommRing L] where
  ε : D.K →+* L
  ε' : D'.K →+* L
  ε_inj : Function.Injective ε
  ε'_inj : Function.Injective ε'
  /-- The index type of the pieces. -/
  I : Type
  /-- The chart of `D` carrying piece `i`. -/
  c : I → D.J
  /-- The chart of `D'` carrying piece `i`. -/
  d : I → D'.J
  /-- The localizing elements of `D`. -/
  f : ∀ i, D.A (c i)
  /-- The localizing elements of `D'`. -/
  f' : ∀ i, D'.A (d i)
  /-- The common image of the `f i`. -/
  F : D.K
  /-- The common image of the `f' i`. -/
  F' : D'.K
  hF : ∀ i, D.φ (c i) (f i) = F
  hF' : ∀ i, D'.φ (d i) (f' i) = F'
  hFu : IsUnit F
  hF'u : IsUnit F'
  /-- The piece isomorphisms. -/
  e : ∀ i, Localization.Away (f' i) ≃+* Localization.Away (f i)
  hθ : ∀ i, (kLoc (ε.comp (D.φ (c i))) (f i)
      (by change IsUnit (ε (D.φ (c i) (f i))); rw [hF]; exact hFu.map ε)).comp (e i).toRingHom =
    kLoc (ε'.comp (D'.φ (d i))) (f' i)
      (by change IsUnit (ε' (D'.φ (d i) (f' i))); rw [hF']; exact hF'u.map ε')
  hu : ∀ i k, IsUnit (kRes (f i) (D.g (c i) (c k)) (e i (algebraMap _ _ (D'.g (d i) (d k)))))
  hu' : ∀ i k, IsUnit (kRes (f' i) (D'.g (d i) (d k)) ((e i).symm (algebraMap _ _ (D.g (c i) (c k)))))

namespace KCommonPieceIsoData

variable {D D' : KGlueInput} {L : Type} [CommRing L] (P : KCommonPieceIsoData D D' L)

theorem hθ' (i : P.I) :
    (kLoc (P.ε'.comp (D'.φ (P.d i))) (P.f' i)
      (D'.piece_unit P.d P.f' P.F' P.hF' P.ε' (P.hF'u.map P.ε') i)).comp (P.e i).symm.toRingHom =
    kLoc (P.ε.comp (D.φ (P.c i))) (P.f i)
      (D.piece_unit P.c P.f P.F P.hF P.ε (P.hFu.map P.ε) i) := by
  apply RingHom.ext
  intro a
  have h := RingHom.congr_fun (P.hθ i) ((P.e i).symm a)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply] using h.symm

/-- The open of `D.glued` covered by the pieces. -/
def W : D.glued.Opens := ⨆ i, (D.piece P.c P.f i).opensRange

/-- The open of `D'.glued` covered by the primed pieces. -/
def W' : D'.glued.Opens := ⨆ i, (D'.piece P.d P.f' i).opensRange

theorem piece_range (i : P.I) : Set.range (D.piece P.c P.f i) ⊆ P.W := fun _ hx =>
  (le_iSup (fun i => (D.piece P.c P.f i).opensRange) i :) hx

theorem piece'_range (i : P.I) : Set.range (D'.piece P.d P.f' i) ⊆ P.W' := fun _ hx =>
  (le_iSup (fun i => (D'.piece P.d P.f' i).opensRange) i :) hx

theorem W_cover (x : D.glued) (hx : x ∈ P.W) : ∃ i, x ∈ Set.range (D.piece P.c P.f i) := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

theorem W'_cover (x : D'.glued) (hx : x ∈ P.W') : ∃ i, x ∈ Set.range (D'.piece P.d P.f' i) := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

/-- The ring map of piece `i` into `D'`. -/
abbrev β (i : P.I) : D'.A (P.d i) →+* Localization.Away (P.f i) :=
  (P.e i).toRingHom.comp (algebraMap _ _)

/-- The ring map of primed piece `i` into `D`. -/
abbrev β' (i : P.I) : D.A (P.c i) →+* Localization.Away (P.f' i) :=
  (P.e i).symm.toRingHom.comp (algebraMap _ _)

theorem hβ (i : P.I) :
    (kLoc (P.ε.comp (D.φ (P.c i))) (P.f i)
      (D.piece_unit P.c P.f P.F P.hF P.ε (P.hFu.map P.ε) i)).comp (P.β i) =
      P.ε'.comp (D'.φ (P.d i)) := by
  have h := P.hθ i
  ext a
  have h2 := RingHom.congr_fun h (algebraMap _ _ a)
  simp only [RingHom.comp_apply, kLoc_algebraMap] at h2
  simp only [RingHom.comp_apply]
  rw [← h2]

theorem hβ' (i : P.I) :
    (kLoc (P.ε'.comp (D'.φ (P.d i))) (P.f' i)
      (D'.piece_unit P.d P.f' P.F' P.hF' P.ε' (P.hF'u.map P.ε') i)).comp
        (P.β' i) = P.ε.comp (D.φ (P.c i)) := by
  have h := P.hθ' i
  ext a
  have h2 := RingHom.congr_fun h (algebraMap _ _ a)
  simp only [RingHom.comp_apply, kLoc_algebraMap] at h2
  simp only [RingHom.comp_apply]
  rw [← h2]

/-- The comparison maps on the pieces. -/
abbrev g (i : P.I) : Spec (CommRingCat.of (Localization.Away (P.f i))) ⟶ D'.glued :=
  Spec.map (CommRingCat.ofHom (P.β i)) ≫ D'.ι (P.d i)

abbrev g' (i : P.I) : Spec (CommRingCat.of (Localization.Away (P.f' i))) ⟶ D.glued :=
  Spec.map (CommRingCat.ofHom (P.β' i)) ≫ D.ι (P.c i)

theorem g_eq (i : P.I) :
    P.g i = Spec.map (CommRingCat.ofHom (P.e i).toRingHom) ≫ D'.piece P.d P.f' i := by
  rw [g, KGlueInput.piece, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem g'_eq (i : P.I) :
    P.g' i = Spec.map (CommRingCat.ofHom (P.e i).symm.toRingHom) ≫ D.piece P.c P.f i := by
  rw [g', KGlueInput.piece, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem g_compat {Y : Scheme} (i k : P.I) (a : Y ⟶ Spec (CommRingCat.of (Localization.Away (P.f i))))
    (b : Y ⟶ Spec (CommRingCat.of (Localization.Away (P.f k))))
    (h : a ≫ D.piece P.c P.f i = b ≫ D.piece P.c P.f k) : a ≫ P.g i = b ≫ P.g k :=
  D.pieces_compat P.c P.f P.F P.hF D' P.ε (P.hFu.map P.ε)
    (fun i => P.ε_inj.comp (D.φ_inj (P.c i))) P.ε' P.d P.β P.hβ (fun i k => P.hu i k) i k a b h

theorem g'_compat {Y : Scheme} (i k : P.I)
    (a : Y ⟶ Spec (CommRingCat.of (Localization.Away (P.f' i))))
    (b : Y ⟶ Spec (CommRingCat.of (Localization.Away (P.f' k))))
    (h : a ≫ D'.piece P.d P.f' i = b ≫ D'.piece P.d P.f' k) : a ≫ P.g' i = b ≫ P.g' k :=
  D'.pieces_compat P.d P.f' P.F' P.hF' D P.ε' (P.hF'u.map P.ε')
    (fun i => P.ε'_inj.comp (D'.φ_inj (P.d i))) P.ε P.c P.β' P.hβ' (fun i k => P.hu' i k) i k a b h

/-- The glued comparison `W → D'.glued`. -/
def homRaw : P.W.toScheme ⟶ D'.glued :=
  pieceGlue P.W (D.piece P.c P.f) P.piece_range P.W_cover P.g (fun i k a b h => P.g_compat i k a b h)

/-- The glued comparison `W' → D.glued`. -/
def invRaw : P.W'.toScheme ⟶ D.glued :=
  pieceGlue P.W' (D'.piece P.d P.f') P.piece'_range P.W'_cover P.g'
    (fun i k a b h => P.g'_compat i k a b h)

theorem homRaw_piece (i : P.I) : opensLift P.W _ (P.piece_range i) ≫ P.homRaw = P.g i :=
  pieceMap_pieceGlue _ _ _ _ _ _ i

theorem invRaw_piece (i : P.I) : opensLift P.W' _ (P.piece'_range i) ≫ P.invRaw = P.g' i :=
  pieceMap_pieceGlue _ _ _ _ _ _ i

theorem homRaw_range : Set.range P.homRaw ⊆ P.W' := by
  rintro _ ⟨x, rfl⟩
  have hx : P.W.ι x ∈ P.W := by
    change P.W.ι x ∈ (P.W : Set D.glued); rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  obtain ⟨i, y, hy⟩ := P.W_cover _ hx
  have hx' : opensLift P.W _ (P.piece_range i) y = x := by
    apply P.W.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hy
  rw [← hx', ← Scheme.Hom.comp_apply, homRaw_piece, g_eq, Scheme.Hom.comp_apply]
  exact P.piece'_range i ⟨_, rfl⟩

theorem invRaw_range : Set.range P.invRaw ⊆ P.W := by
  rintro _ ⟨x, rfl⟩
  have hx : P.W'.ι x ∈ P.W' := by
    change P.W'.ι x ∈ (P.W' : Set D'.glued); rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  obtain ⟨i, y, hy⟩ := P.W'_cover _ hx
  have hx' : opensLift P.W' _ (P.piece'_range i) y = x := by
    apply P.W'.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hy
  rw [← hx', ← Scheme.Hom.comp_apply, invRaw_piece, g'_eq, Scheme.Hom.comp_apply]
  exact P.piece_range i ⟨_, rfl⟩

/-- The comparison `W → W'`. -/
def hom : P.W.toScheme ⟶ P.W'.toScheme := opensLift P.W' P.homRaw P.homRaw_range

/-- The comparison `W' → W`. -/
def inv : P.W'.toScheme ⟶ P.W.toScheme := opensLift P.W P.invRaw P.invRaw_range

@[reassoc]
theorem hom_ι : P.hom ≫ P.W'.ι = P.homRaw := opensLift_ι _ _ _

@[reassoc]
theorem inv_ι : P.inv ≫ P.W.ι = P.invRaw := opensLift_ι _ _ _

/-- **On every piece the comparison is `Spec (e i)`.** -/
@[reassoc]
theorem piece_hom (i : P.I) : opensLift P.W _ (P.piece_range i) ≫ P.hom =
    Spec.map (CommRingCat.ofHom (P.e i).toRingHom) ≫ opensLift P.W' _ (P.piece'_range i) := by
  rw [← cancel_mono P.W'.ι, Category.assoc, hom_ι, homRaw_piece, g_eq, Category.assoc, opensLift_ι]

@[reassoc]
theorem piece_inv (i : P.I) : opensLift P.W' _ (P.piece'_range i) ≫ P.inv =
    Spec.map (CommRingCat.ofHom (P.e i).symm.toRingHom) ≫ opensLift P.W _ (P.piece_range i) := by
  rw [← cancel_mono P.W.ι, Category.assoc, inv_ι, invRaw_piece, g'_eq, Category.assoc, opensLift_ι]

theorem spec_equiv_symm {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  ext x
  simp

theorem spec_symm_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  ext x
  simp

theorem hom_inv : P.hom ≫ P.inv = 𝟙 _ := by
  apply pieceGlue_hom_ext P.W (D.piece P.c P.f) P.piece_range P.W_cover
  intro i
  rw [piece_hom_assoc, piece_inv, ← Category.assoc, spec_equiv_symm, Category.id_comp,
    Category.comp_id]

theorem inv_hom : P.inv ≫ P.hom = 𝟙 _ := by
  apply pieceGlue_hom_ext P.W' (D'.piece P.d P.f') P.piece'_range P.W'_cover
  intro i
  rw [piece_inv_assoc, piece_hom, ← Category.assoc, spec_symm_equiv, Category.id_comp,
    Category.comp_id]

/-- **The isomorphism of the piece-covered opens.** -/
def iso : P.W.toScheme ≅ P.W'.toScheme where
  hom := P.hom
  inv := P.inv
  hom_inv_id := P.hom_inv
  inv_hom_id := P.inv_hom

/-- Morphisms out of `W` are determined on the pieces. -/
theorem W_hom_ext {T : Scheme} (a b : P.W.toScheme ⟶ T)
    (h : ∀ i, opensLift P.W _ (P.piece_range i) ≫ a = opensLift P.W _ (P.piece_range i) ≫ b) :
    a = b :=
  pieceGlue_hom_ext P.W (D.piece P.c P.f) P.piece_range P.W_cover a b h

theorem W'_hom_ext {T : Scheme} (a b : P.W'.toScheme ⟶ T)
    (h : ∀ i, opensLift P.W' _ (P.piece'_range i) ≫ a = opensLift P.W' _ (P.piece'_range i) ≫ b) :
    a = b :=
  pieceGlue_hom_ext P.W' (D'.piece P.d P.f') P.piece'_range P.W'_cover a b h

end KCommonPieceIsoData

end
end E11Paper1
