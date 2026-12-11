module

public import E11Paper1.BZeroPROverlapGeneric
public import E11Paper1.BZeroSecondSlopeResolutionOverlaps

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, generic tools

Reusable, geometry-free tools for comparing open subschemes of two schemes glued from affine
charts embedded in common rings (`KGlueInput`).

* `pieceOpenCover`, `pieceGlue`, `pieceGlue_hom_ext`: an open subscheme `W` covered (at ALL
  points) by the ranges of an arbitrary family of open immersions contained in `W`; morphisms out
  of `W` glue from compatible morphisms on the pieces (compatibility on every cone over two pieces,
  i.e. on the actual intersections), and are determined by their restrictions.
* `KGlueInput.spec_ι_eq_of_K`: two affine maps `Spec B → D.glued` through charts `i`, `j` agree as
  soon as their ring maps become equal after an injection `B ↪ L` and a ring map `D.K → L`, and the
  overlap element `g i j` becomes a unit in `B` (the actual glue condition of `D` is used).
* `KGlueInput.pieces_compat`: the cone compatibility needed by `pieceGlue` for pieces
  `Spec A_{c i}[1/f i] → D.glued` (all `f i` restrictions of ONE element `F` of `D.K`) and target
  maps `Spec A_{c i}[1/f i] → D'.glued` given by ring maps `β i`: it follows from ONE identity per
  piece in a common ring `L` and the unit conditions on the actual intersections.
* `hyp_ringHom_eq_of_raw`: ring maps out of a hypersurface chart agreeing on the image of a raw
  ring agree, if every coordinate times a raw element with unit image is raw.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-! ## Open subschemes covered by a family of open immersions -/

section pieceCover

variable {X : Scheme.{u}} (W : X.Opens) {ι : Type u} {Z : ι → Scheme.{u}} (j : ∀ i, Z i ⟶ X)
  [∀ i, IsOpenImmersion (j i)] (hj : ∀ i, Set.range (j i) ⊆ W)
  (hcov : ∀ x ∈ W, ∃ i, x ∈ Set.range (j i))

/-- The maps of the cover by pieces. -/
def pieceMap (i : ι) : Z i ⟶ W.toScheme := opensLift W (j i) (hj i)

instance pieceMap_isOpenImmersion (i : ι) : IsOpenImmersion (pieceMap W j hj i) := by
  unfold pieceMap; infer_instance

include hcov in
omit [∀ i, IsOpenImmersion (j i)] in
theorem pieceMap_covers (x : W.toScheme) : ∃ i y, pieceMap W j hj i y = x := by
  have hx : W.ι x ∈ W := by
    show W.ι x ∈ (W : Set X)
    rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  obtain ⟨i, y, hy⟩ := hcov _ hx
  refine ⟨i, y, W.ι.isOpenEmbedding.injective ?_⟩
  change (opensLift W (j i) (hj i) ≫ W.ι) y = _
  rw [opensLift_ι]; exact hy

/-- **The open cover of `W` by the pieces.** -/
def pieceOpenCover : W.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers ι Z (pieceMap W j hj) (pieceMap_covers W j hj hcov)

variable {T : Scheme.{u}} (g : ∀ i, Z i ⟶ T)
  (hg : ∀ {Y : Scheme.{u}} (i k : ι) (a : Y ⟶ Z i) (b : Y ⟶ Z k), a ≫ j i = b ≫ j k →
    a ≫ g i = b ≫ g k)

include hg in
omit [∀ i, IsOpenImmersion (j i)] in
theorem pieceFam_compat (i k : ι) :
    pullback.fst (pieceMap W j hj i) (pieceMap W j hj k) ≫ g i =
      pullback.snd (pieceMap W j hj i) (pieceMap W j hj k) ≫ g k := by
  refine hg i k _ _ ?_
  have hc := congrArg (· ≫ W.ι) (pullback.condition (f := pieceMap W j hj i)
    (g := pieceMap W j hj k))
  simpa [pieceMap, Category.assoc] using hc

include hg in
/-- **Gluing compatible morphisms** on the pieces to a morphism out of `W`. -/
def pieceGlue : W.toScheme ⟶ T :=
  (pieceOpenCover W j hj hcov).glueMorphisms g (pieceFam_compat W j hj g hg)

@[reassoc]
theorem pieceMap_pieceGlue (i : ι) :
    opensLift W (j i) (hj i) ≫ pieceGlue W j hj hcov g hg = g i :=
  Scheme.Cover.ι_glueMorphisms (pieceOpenCover W j hj hcov) g _ i

include hcov in
/-- Morphisms out of `W` are determined by their restrictions to the pieces. -/
theorem pieceGlue_hom_ext (a b : W.toScheme ⟶ T)
    (e : ∀ i, opensLift W (j i) (hj i) ≫ a = opensLift W (j i) (hj i) ≫ b) : a = b :=
  Scheme.Cover.hom_ext (pieceOpenCover W j hj hcov) a b e

end pieceCover

/-! ## Localization lemmas -/

section loc

variable {A K L : Type} [CommRing A] [CommRing K] [CommRing L]

theorem kLoc_comp_ringHom (φ : A →+* K) (ε : K →+* L) (h : A) (hu : IsUnit (φ h))
    (hu' : IsUnit ((ε.comp φ) h)) : ε.comp (kLoc φ h hu) = kLoc (ε.comp φ) h hu' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers h)
  ext a
  simp [kLoc_algebraMap]

theorem kLoc_ext {φ : A →+* K} {h : A} {hu : IsUnit (φ h)} (ψ : Localization.Away h →+* K)
    (hψ : ψ.comp (algebraMap A _) = φ) : ψ = kLoc φ h hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers h)
  rw [hψ]
  ext a
  simp [kLoc_algebraMap]

/-- A non-zero-divisor stays a non-zero-divisor in a localization away from any element. -/
theorem isRegular_algebraMap_away {x : A} (hx : IsRegular x) (y : A) :
    IsRegular (algebraMap A (Localization.Away y) x) := by
  apply isLeftRegular_iff_isRegular.mp
  intro z w hzw
  have key : ∀ z' : Localization.Away y, algebraMap A _ x * z' = 0 → z' = 0 := by
    intro z' hz'
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers y) z'
    rw [← IsLocalization.mk'_one (M := Submonoid.powers y), ← IsLocalization.mk'_mul, one_mul,
      IsLocalization.mk'_eq_zero_iff] at hz'
    obtain ⟨⟨m, hm⟩, hm'⟩ := hz'
    have : m * a = 0 := by
      apply hx.left
      simp only [mul_zero]
      rw [← hm']; ring
    exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨⟨m, hm⟩, this⟩
  have h1 : algebraMap A _ x * (z - w) = 0 := by
    rw [mul_sub]; exact sub_eq_zero.mpr hzw
  exact sub_eq_zero.mp (key _ h1)

end loc

/-! ## Ring maps out of hypersurface charts determined by a raw ring -/

theorem hyp_ringHom_eq_of_raw {F : HypAmbient} {R L : Type} [CommRing R] [Algebra ℂ R]
    [CommRing L] (ι : R →ₐ[ℂ] HypChartRing F) (ψ₁ ψ₂ : HypChartRing F →+* L)
    (hraw : ∀ r, ψ₁ (ι r) = ψ₂ (ι r))
    (hgen : ∀ k : Fin 5, ∃ m m' : R, hypX k * ι m = ι m' ∧ IsUnit (ψ₁ (ι m))) : ψ₁ = ψ₂ := by
  apply hypQuot_ringHom_ext
  · intro r
    rw [← ι.commutes r]
    exact hraw _
  · intro k
    obtain ⟨m, m', hm, hu⟩ := hgen k
    have h1 : ψ₁ (hypX k) * ψ₁ (ι m) = ψ₂ (hypX k) * ψ₁ (ι m) := by
      rw [← map_mul, hm, hraw, hraw m, ← map_mul, hm]
    exact hu.mul_left_injective h1

/-! ## Agreement of affine maps into a glued scheme, checked in a common ring -/

namespace KGlueInput

variable (D : KGlueInput)

theorem t_f (i j : D.J) :
    D.t i j ≫ D.f j i = Spec.map (CommRingCat.ofHom ((D.tau i j).toRingHom.comp
      (algebraMap (D.A j) (D.Ov j i)))) := by
  unfold t f
  rw [← Spec.map_comp]
  rfl

/-- **Two affine maps into `D.glued` agree** if their ring maps agree after an injection into a
common ring `L` receiving `D.K`, and the overlap element is a unit. -/
theorem spec_ι_eq_of_K {B L : Type} [CommRing B] [CommRing L] (κ : B →+* L)
    (hκ : Function.Injective κ) (θ : D.K →+* L) {i j : D.J} (βi : D.A i →+* B)
    (βj : D.A j →+* B) (hi : κ.comp βi = θ.comp (D.φ i)) (hj : κ.comp βj = θ.comp (D.φ j))
    (hu : IsUnit (βi (D.g i j))) :
    Spec.map (CommRingCat.ofHom βi) ≫ D.ι i = Spec.map (CommRingCat.ofHom βj) ≫ D.ι j := by
  set βi' : D.Ov i j →+* B := IsLocalization.Away.lift (D.g i j) hu
  have e1 : βi = βi'.comp (algebraMap (D.A i) (D.Ov i j)) :=
    (IsLocalization.Away.lift_comp _ _).symm
  have e2 : κ.comp βi' = θ.comp (D.loc2 i j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (D.g i j))
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← e1, hi]
    ext a
    simp [loc2_algebraMap]
  have e3 : βi'.comp ((D.tau i j).toRingHom.comp (algebraMap (D.A j) (D.Ov j i))) = βj := by
    ext a
    apply hκ
    have h4 := RingHom.congr_fun e2 (D.tau i j (algebraMap _ _ a))
    simp only [RingHom.comp_apply] at h4
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h4, loc2_tau, loc2_algebraMap]
    exact (RingHom.congr_fun hj a).symm
  have e4 : Spec.map (CommRingCat.ofHom βi) = Spec.map (CommRingCat.ofHom βi') ≫ D.f i j := by
    unfold f
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    conv_lhs => rw [e1]
  rw [e4, Category.assoc, ← D.glue_condition, ← Category.assoc (D.t i j), t_f,
    ← Category.assoc, ← Spec.map_comp, ← e3]
  rfl

section pieces

variable {I : Type} (c : I → D.J) (f : ∀ i, D.A (c i)) (F : D.K)
  (hF : ∀ i, D.φ (c i) (f i) = F)

/-- The piece `Spec A_{c i}[1/f i] → D.glued`. -/
def piece (i : I) : Spec (CommRingCat.of (Localization.Away (f i))) ⟶ D.glued :=
  Spec.map (CommRingCat.ofHom (algebraMap (D.A (c i)) (Localization.Away (f i)))) ≫ D.ι (c i)

instance piece_isOpenImmersion (i : I) : IsOpenImmersion (D.piece c f i) := by
  unfold piece; infer_instance

include hF in
theorem tau_f (i k : I) :
    D.tau (c i) (c k) (algebraMap _ _ (f k)) = algebraMap _ _ (f i) := by
  apply D.loc2_injective (c i) (c k)
  rw [loc2_tau, loc2_algebraMap, loc2_algebraMap, hF, hF]

include hF in
theorem rho_unit (i k : I) :
    IsUnit (((kRes' (f i) (D.g (c i) (c k))).comp ((D.tau (c i) (c k)).toRingHom.comp
      (algebraMap (D.A (c k)) (D.Ov (c k) (c i))))) (f k)) := by
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [D.tau_f c f F hF i k, kRes'_algebraMap]
  exact IsLocalization.Away.isUnit_of_dvd (f i * D.g (c i) (c k)) (Dvd.intro _ rfl)

/-- The transition `A_{c k}[1/f k] → A_{c i}[1/(f i · g)]` on the actual intersection. -/
def rho (i k : I) :
    Localization.Away (f k) →+* Localization.Away (f i * D.g (c i) (c k)) :=
  IsLocalization.Away.lift (f k) (D.rho_unit c f F hF i k)

theorem rho_comp (i k : I) :
    (D.rho c f F hF i k).comp (algebraMap _ _) = (kRes' (f i) (D.g (c i) (c k))).comp
      ((D.tau (c i) (c k)).toRingHom.comp (algebraMap (D.A (c k)) (D.Ov (c k) (c i)))) :=
  IsLocalization.Away.lift_comp _ _

include hF in
/-- **The cone decomposition**: any cone over two pieces factors through the actual intersection
`Spec A_{c i}[1/(f i · g)]`. -/
theorem piece_cone {Y : Scheme} (i k : I) (a : Y ⟶ Spec (CommRingCat.of (Localization.Away (f i))))
    (b : Y ⟶ Spec (CommRingCat.of (Localization.Away (f k))))
    (h : a ≫ D.piece c f i = b ≫ D.piece c f k) :
    ∃ n : Y ⟶ Spec (CommRingCat.of (Localization.Away (f i * D.g (c i) (c k)))),
      a = n ≫ Spec.map (CommRingCat.ofHom (kRes (f i) (D.g (c i) (c k)))) ∧
      b = n ≫ Spec.map (CommRingCat.ofHom (D.rho c f F hF i k)) := by
  have pb := D.overlap_isPullback (c i) (c k)
  have hc : (a ≫ Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (f i))))) ≫
      D.ι (c i) = (b ≫ Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (f k))))) ≫
        D.ι (c k) := by
    simpa only [piece, Category.assoc] using h
  set m := pb.lift _ _ hc
  have hm1 : m ≫ D.f (c i) (c k) =
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (f i)))) :=
    pb.lift_fst _ _ hc
  have hm2 : m ≫ D.t (c i) (c k) ≫ D.f (c k) (c i) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (f k)))) :=
    pb.lift_snd _ _ hc
  have pb2 := isPullback_specAwayMul (f i) (D.g (c i) (c k))
  have hc2 : a ≫ Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (f i)))) =
      m ≫ Spec.map (CommRingCat.ofHom (algebraMap (D.A (c i)) (D.Ov (c i) (c k)))) :=
    hm1.symm
  refine ⟨pb2.lift _ _ hc2, (pb2.lift_fst _ _ hc2).symm, ?_⟩
  have e : Spec.map (CommRingCat.ofHom (D.rho c f F hF i k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (D.A (c k)) (Localization.Away (f k)))) =
      Spec.map (CommRingCat.ofHom (kRes' (f i) (D.g (c i) (c k)))) ≫ D.t (c i) (c k) ≫
        D.f (c k) (c i) := by
    rw [D.t_f, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, rho_comp]
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
      (algebraMap (D.A (c k)) (Localization.Away (f k))))), ← hm2, Category.assoc, e]
  conv_lhs => rw [← pb2.lift_snd _ _ hc2]
  simp only [Category.assoc]

variable (D' : KGlueInput) {L : Type} [CommRing L] (ε : D.K →+* L) (hεF : IsUnit (ε F))
  (hεinj : ∀ i, Function.Injective (ε.comp (D.φ (c i)))) (θ : D'.K →+* L) (d : I → D'.J)
  (β : ∀ i, D'.A (d i) →+* Localization.Away (f i))

include hF hεF in
theorem piece_unit (i : I) : IsUnit ((ε.comp (D.φ (c i))) (f i)) := by
  rw [RingHom.comp_apply, hF]; exact hεF

include hF hεF hεinj in
/-- **Cone compatibility of target maps glued from ring maps on pieces.**  Hypotheses: one
identity in `L` per piece (`hβ`) and the unit conditions on the actual intersections (`hu`). -/
theorem pieces_compat
    (hβ : ∀ i, (kLoc (ε.comp (D.φ (c i))) (f i) (D.piece_unit c f F hF ε hεF i)).comp (β i) =
      θ.comp (D'.φ (d i)))
    (hu : ∀ i k, IsUnit (kRes (f i) (D.g (c i) (c k)) (β i (D'.g (d i) (d k)))))
    {Y : Scheme} (i k : I) (a : Y ⟶ Spec (CommRingCat.of (Localization.Away (f i))))
    (b : Y ⟶ Spec (CommRingCat.of (Localization.Away (f k))))
    (h : a ≫ D.piece c f i = b ≫ D.piece c f k) :
    a ≫ Spec.map (CommRingCat.ofHom (β i)) ≫ D'.ι (d i) =
      b ≫ Spec.map (CommRingCat.ofHom (β k)) ≫ D'.ι (d k) := by
  obtain ⟨n, rfl, rfl⟩ := D.piece_cone c f F hF i k a b h
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  have hu1 : IsUnit ((ε.comp (D.φ (c i))) (f i * D.g (c i) (c k))) := by
    rw [map_mul]
    exact (D.piece_unit c f F hF ε hεF i).mul (by
      rw [RingHom.comp_apply]; exact (D.g_unit _ _).map ε)
  set κ := kLoc (ε.comp (D.φ (c i))) (f i * D.g (c i) (c k)) hu1
  have hκ : Function.Injective κ := kLoc_injective _ (hεinj i) _ _
  have hκres : κ.comp (kRes (f i) (D.g (c i) (c k))) =
      kLoc (ε.comp (D.φ (c i))) (f i) (D.piece_unit c f F hF ε hεF i) :=
    kLoc_comp_kRes _ _ _ _ _
  have hκrho : κ.comp (D.rho c f F hF i k) =
      kLoc (ε.comp (D.φ (c k))) (f k) (D.piece_unit c f F hF ε hεF k) := by
    apply kLoc_ext
    rw [RingHom.comp_assoc, rho_comp, ← RingHom.comp_assoc, kLoc_comp_kRes' _ _ _
      (by rw [RingHom.comp_apply]; exact (D.g_unit _ _).map ε)]
    ext a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have := RingHom.congr_fun (kLoc_comp_ringHom (D.φ (c i)) ε (D.g (c i) (c k))
      (D.g_unit _ _) (by rw [RingHom.comp_apply]; exact (D.g_unit _ _).map ε))
      (D.tau (c i) (c k) (algebraMap _ _ a))
    simp only [RingHom.comp_apply] at this
    rw [← this]
    change ε (D.loc2 (c i) (c k) _) = _
    rw [loc2_tau, loc2_algebraMap]
  exact D'.spec_ι_eq_of_K κ hκ θ ((kRes (f i) (D.g (c i) (c k))).comp (β i))
    ((D.rho c f F hF i k).comp (β k))
    (by rw [← RingHom.comp_assoc, hκres, hβ])
    (by rw [← RingHom.comp_assoc, hκrho, hβ])
    (hu i k)

end pieces

end KGlueInput

end
end E11Paper1
