module

public import E11Paper1.KEmbeddingGlueData

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, generic tools

Reusable scheme-theoretic tools (no special geometry):

* `opensLift`, `twoOpenCover`, `twoGlue`, `twoGlue_hom_ext`: an open subscheme `W` of a scheme
  `X` covered (at ALL points) by the ranges of two open immersions `j₁ : Z₁ ⟶ X`, `j₂ : Z₂ ⟶ X`
  contained in `W` gets the induced open cover; morphisms out of `W` glue from morphisms out of
  `Z₁`, `Z₂` agreeing on every cone over `(j₁, j₂)` (i.e. on the actual intersection), and are
  determined by their restrictions.
* `isPullback_opens_of_range`: an open `W ⊆ X` which is the set-theoretic preimage of the range
  of an open immersion `j : O ⟶ Y` under `f : X ⟶ Y` sits in an ACTUAL pullback square.
* `isPullback_specAwayMul`: two principal opens `D(f)`, `D(g)` of `Spec A` intersect in
  `D(f g) = Spec A[1/(f g)]` (actual pullback square).
* point-level membership in principal opens under `Spec.map`.
-/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-! ## Open subschemes covered by two open immersions -/

section twoCover

variable {X : Scheme.{u}} (W : X.Opens) {Z₁ Z₂ : Scheme.{u}} (j₁ : Z₁ ⟶ X) (j₂ : Z₂ ⟶ X)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

/-- The lift of an open immersion with range inside `W` to the open subscheme `W`. -/
def opensLift {Z : Scheme.{u}} (j : Z ⟶ X) (h : Set.range j ⊆ W) : Z ⟶ W.toScheme :=
  IsOpenImmersion.lift W.ι j (by rw [Scheme.Opens.range_ι]; exact h)

@[reassoc (attr := simp)]
theorem opensLift_ι {Z : Scheme.{u}} (j : Z ⟶ X) (h : Set.range j ⊆ W) :
    opensLift W j h ≫ W.ι = j :=
  IsOpenImmersion.lift_fac _ _ _

instance {Z : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j] (h : Set.range j ⊆ W) :
    IsOpenImmersion (opensLift W j h) := by
  unfold opensLift; infer_instance

variable (h₁ : Set.range j₁ ⊆ W) (h₂ : Set.range j₂ ⊆ W)
  (hcov : ∀ x ∈ W, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)

/-- The maps of the two-piece cover. -/
def twoMap : (b : Bool) → (cond b Z₁ Z₂ ⟶ W.toScheme)
  | true => opensLift W j₁ h₁
  | false => opensLift W j₂ h₂

instance twoMap_isOpenImmersion (b : Bool) : IsOpenImmersion (twoMap W j₁ j₂ h₁ h₂ b) := by
  cases b <;> (unfold twoMap; infer_instance)

include hcov in
omit [IsOpenImmersion j₁] [IsOpenImmersion j₂] in
theorem twoMap_covers (x : W.toScheme) : ∃ b y, twoMap W j₁ j₂ h₁ h₂ b y = x := by
  have hx : W.ι x ∈ W := by
    show W.ι x ∈ (W : Set X)
    rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  rcases hcov _ hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine ⟨true, y, W.ι.isOpenEmbedding.injective ?_⟩
    change (opensLift W j₁ h₁ ≫ W.ι) y = _
    rw [opensLift_ι]; exact hy
  · refine ⟨false, y, W.ι.isOpenEmbedding.injective ?_⟩
    change (opensLift W j₂ h₂ ≫ W.ι) y = _
    rw [opensLift_ι]; exact hy

/-- **The two-piece open cover** of `W`. -/
def twoOpenCover : W.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => cond b Z₁ Z₂) (twoMap W j₁ j₂ h₁ h₂)
    (twoMap_covers W j₁ j₂ h₁ h₂ hcov)

variable {T : Scheme.{u}} (g₁ : Z₁ ⟶ T) (g₂ : Z₂ ⟶ T)
  (hg : ∀ {Z : Scheme.{u}} (a : Z ⟶ Z₁) (b : Z ⟶ Z₂), a ≫ j₁ = b ≫ j₂ → a ≫ g₁ = b ≫ g₂)

/-- The family of morphisms on the two pieces. -/
def twoFam : (b : Bool) → (cond b Z₁ Z₂ ⟶ T)
  | true => g₁
  | false => g₂

include hg in
theorem twoFam_compat (b b' : Bool) :
    pullback.fst (twoMap W j₁ j₂ h₁ h₂ b) (twoMap W j₁ j₂ h₁ h₂ b') ≫ twoFam g₁ g₂ b =
      pullback.snd _ _ ≫ twoFam g₁ g₂ b' := by
  have hc := pullback.condition (f := twoMap W j₁ j₂ h₁ h₂ b) (g := twoMap W j₁ j₂ h₁ h₂ b')
  cases b <;> cases b'
  · have : pullback.fst (twoMap W j₁ j₂ h₁ h₂ false) (twoMap W j₁ j₂ h₁ h₂ false) =
        pullback.snd _ _ := (cancel_mono _).1 hc
    rw [this]
  · refine (hg _ _ ?_).symm
    have := congrArg (· ≫ W.ι) hc
    simpa [twoMap, Category.assoc] using this.symm
  · refine hg _ _ ?_
    have := congrArg (· ≫ W.ι) hc
    simpa [twoMap, Category.assoc] using this
  · have : pullback.fst (twoMap W j₁ j₂ h₁ h₂ true) (twoMap W j₁ j₂ h₁ h₂ true) =
        pullback.snd _ _ := (cancel_mono _).1 hc
    rw [this]

include hg in
/-- **Gluing two compatible morphisms** out of the two pieces to a morphism out of `W`. -/
def twoGlue : W.toScheme ⟶ T :=
  (twoOpenCover W j₁ j₂ h₁ h₂ hcov).glueMorphisms (twoFam g₁ g₂)
    (twoFam_compat W j₁ j₂ h₁ h₂ g₁ g₂ hg)

@[reassoc]
theorem opensLift_twoGlue₁ :
    opensLift W j₁ h₁ ≫ twoGlue W j₁ j₂ h₁ h₂ hcov g₁ g₂ hg = g₁ :=
  Scheme.Cover.ι_glueMorphisms (twoOpenCover W j₁ j₂ h₁ h₂ hcov) (twoFam g₁ g₂) _ true

@[reassoc]
theorem opensLift_twoGlue₂ :
    opensLift W j₂ h₂ ≫ twoGlue W j₁ j₂ h₁ h₂ hcov g₁ g₂ hg = g₂ :=
  Scheme.Cover.ι_glueMorphisms (twoOpenCover W j₁ j₂ h₁ h₂ hcov) (twoFam g₁ g₂) _ false

omit [IsOpenImmersion j₁] [IsOpenImmersion j₂] in
include hcov in
/-- Morphisms out of `W` are determined by their restrictions to the two pieces. -/
theorem twoGlue_hom_ext [IsOpenImmersion j₁] [IsOpenImmersion j₂] (a b : W.toScheme ⟶ T)
    (e₁ : opensLift W j₁ h₁ ≫ a = opensLift W j₁ h₁ ≫ b)
    (e₂ : opensLift W j₂ h₂ ≫ a = opensLift W j₂ h₂ ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext (twoOpenCover W j₁ j₂ h₁ h₂ hcov) a b fun x => ?_
  cases x
  · exact e₂
  · exact e₁

end twoCover

/-! ## Preimages of open immersions are actual pullbacks -/

/-- If the open `W ⊆ X` is the preimage of the range of an open immersion `j : O ⟶ Y`, the
square `W → O`, `W → X`, `j`, `f` is an ACTUAL pullback square. -/
theorem isPullback_opens_of_range {X Y O : Scheme.{u}} (f : X ⟶ Y) (j : O ⟶ Y) [IsOpenImmersion j]
    (W : X.Opens) (hW : (W : Set X) = f ⁻¹' Set.range j)
    (h : Set.range (W.ι ≫ f) ⊆ Set.range j) :
    IsPullback (IsOpenImmersion.lift j (W.ι ≫ f) h) W.ι j f := by
  have hr : Set.range W.ι = Set.range (pullback.snd j f) := by
    rw [Scheme.Opens.range_ι, Scheme.Pullback.range_snd, hW]
  let e := IsOpenImmersion.isoOfRangeEq W.ι (pullback.snd j f) hr
  refine IsPullback.of_iso_pullback ⟨by simp⟩ e ?_ ?_
  · rw [← cancel_mono j, Category.assoc, pullback.condition, IsOpenImmersion.lift_fac]
    simp [e]
  · simp [e]

/-! ## Two principal opens of an affine scheme -/

section away

variable {A : Type} [CommRing A]

theorem range_specAway_comp (f g : A) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f * g))))) =
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) ∩
        Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) := by
  have h1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (f * g)) (f * g)
  have h2 := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have h3 := PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  change Set.range (PrimeSpectrum.comap _) = Set.range (PrimeSpectrum.comap _) ∩
    Set.range (PrimeSpectrum.comap _)
  simp only [CommRingCat.hom_ofHom]
  rw [h1, h2, h3, PrimeSpectrum.basicOpen_mul]
  rfl

theorem specAway_res (f g : A) :
    Spec.map (CommRingCat.ofHom (kRes f g)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f * g)))) := by
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext fun a => kRes_algebraMap _ _ a

theorem specAway_res' (f g : A) :
    Spec.map (CommRingCat.ofHom (kRes' f g)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f * g)))) := by
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext fun a => kRes'_algebraMap _ _ a

/-- **`D(f) ∩ D(g) = D(f g)`** as an actual pullback square in `Spec A`. -/
theorem isPullback_specAwayMul (f g : A) :
    IsPullback (Spec.map (CommRingCat.ofHom (kRes f g)))
      (Spec.map (CommRingCat.ofHom (kRes' f g)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) := by
  let e := pullbackIsoOfRangeInter
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f * g)))))
    (range_specAway_comp f g)
  refine IsPullback.of_iso_pullback ⟨by rw [specAway_res, specAway_res']⟩ e.symm ?_ ?_
  · exact pullbackIsoOfRangeInter_inv_fst _ _ _ (range_specAway_comp f g) _ (specAway_res f g)
  · exact pullbackIsoOfRangeInter_inv_snd _ _ _ (range_specAway_comp f g) _ (specAway_res' f g)

end away

/-! ## Ranges of the legs of a pullback square -/

theorem isPullback_range_fst {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) : Set.range fst = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨h.isoPullback.hom p, by rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨h.isoPullback.inv q, by rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]⟩

theorem isPullback_range_snd {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) : Set.range snd = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨h.isoPullback.hom p, by rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_snd]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨h.isoPullback.inv q, by rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd]⟩

/-! ## Points and principal opens -/

theorem spec_map_mem_basicOpen {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A)
    (y : Spec (CommRingCat.of B)) :
    Spec.map (CommRingCat.ofHom φ) y ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ↔
      y ∈ (PrimeSpectrum.basicOpen (φ a) : Set (PrimeSpectrum B)) := by
  rw [Spec.map_apply]
  exact Iff.rfl

theorem range_specAway (A : Type) [CommRing A] (f : A) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

end
end E11Paper1
