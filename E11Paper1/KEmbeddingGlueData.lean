module

public import E11Paper1.SmoothPatternGlueData
public import E11Paper1.ToricSchemeGluing

@[expose] public section

/-!
# Scheme glue data from affine charts embedded in a common ring

Generic tool.  Let `K` be a commutative ring and `A i` (`i : J`) commutative rings with INJECTIVE
ring maps `φ i : A i → K`.  For every ordered pair `(i, j)` let `g i j ∈ A i` with `φ i (g i j)` a
unit of `K` and `g i i` a unit of `A i`.  Let `kLoc i h : A i[1/h] → K` be the induced maps.
Suppose

* (pair)   `range (kLoc i (g i j)) = range (kLoc j (g j i))`,
* (triple) `range (kLoc i (g i j * g i k)) = range (kLoc j (g j k * g j i))`.

Then we build GENUINE `Scheme.GlueData`: charts `Spec (A i)`, overlaps the principal opens
`Spec (A i[1/g i j])`, transitions the unique ring isomorphisms compatible with the embeddings
into `K`, the literal triple pullbacks identified with `Spec (A i[1/(g i j · g i k)])`, and the
triple cocycle — all coherence identities follow from injectivity of the maps into `K`.

Compatible chart maps `S → A i` (equal after composing to `K`) glue to a morphism from the glued
scheme to `Spec S`.
-/

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-! ## Transfer isomorphisms between subrings of a common ring -/

section transfer

variable {K P Q : Type} [CommRing K] [CommRing P] [CommRing Q]

/-- The ring isomorphism between two rings injected into `K` with the same image. -/
def kTransfer (p : P →+* K) (q : Q →+* K) (hp : Function.Injective p)
    (hq : Function.Injective q) (h : p.range = q.range) : P ≃+* Q :=
  ((RingEquiv.ofBijective p.rangeRestrict
      ⟨fun _ _ hxy => hp (congrArg Subtype.val hxy), p.rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr h)).trans
    (RingEquiv.ofBijective q.rangeRestrict
      ⟨fun _ _ hxy => hq (congrArg Subtype.val hxy), q.rangeRestrict_surjective⟩).symm

theorem kTransfer_spec (p : P →+* K) (q : Q →+* K) (hp : Function.Injective p)
    (hq : Function.Injective q) (h : p.range = q.range) (x : P) :
    q (kTransfer p q hp hq h x) = p x := by
  set e := RingEquiv.ofBijective q.rangeRestrict
      ⟨fun _ _ hxy => hq (congrArg Subtype.val hxy), q.rangeRestrict_surjective⟩
  have : q (kTransfer p q hp hq h x) = ((e (kTransfer p q hp hq h x) : q.range) : K) := rfl
  rw [this, kTransfer, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rfl

end transfer

/-! ## Localizations embedded in `K` -/

section loc

variable {K A : Type} [CommRing K] [CommRing A]

/-- The induced map `A[1/h] → K`. -/
def kLoc (φ : A →+* K) (h : A) (hu : IsUnit (φ h)) : Localization.Away h →+* K :=
  IsLocalization.Away.lift h hu

theorem kLoc_algebraMap (φ : A →+* K) (h : A) (hu : IsUnit (φ h)) (a : A) :
    kLoc φ h hu (algebraMap A _ a) = φ a :=
  IsLocalization.Away.lift_eq h hu a

theorem kLoc_mk'_mul (φ : A →+* K) (h : A) (hu : IsUnit (φ h)) (a : A) (n : ℕ) :
    kLoc φ h hu (IsLocalization.mk' (Localization.Away h) a
      (⟨h ^ n, n, rfl⟩ : Submonoid.powers h)) * φ h ^ n = φ a := by
  have := congrArg (kLoc φ h hu) (IsLocalization.mk'_spec (Localization.Away h) a
    (⟨h ^ n, n, rfl⟩ : Submonoid.powers h))
  rw [map_mul, kLoc_algebraMap, kLoc_algebraMap, map_pow] at this
  exact this

theorem kLoc_injective (φ : A →+* K) (hφ : Function.Injective φ) (h : A) (hu : IsUnit (φ h)) :
    Function.Injective (kLoc φ h hu) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
  have h1 := kLoc_mk'_mul φ h hu a n
  rw [hx, zero_mul] at h1
  have : a = 0 := hφ (by rw [← h1, map_zero])
  subst this
  exact IsLocalization.mk'_zero _

/-- The saturation `{z | ∃ n a, φ a = φ(h)ⁿ z}`: the image of `A[1/h]` in `K`. -/
def kSat (φ : A →+* K) (h : A) : Set K := {z | ∃ n : ℕ, ∃ a : A, φ a = φ h ^ n * z}

theorem range_kLoc_eq (φ : A →+* K) (h : A) (hu : IsUnit (φ h)) :
    Set.range (kLoc φ h hu) = kSat φ h := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
    exact ⟨n, a, by rw [← kLoc_mk'_mul φ h hu a n, mul_comm]⟩
  · rintro ⟨n, a, ha⟩
    refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ n, n, rfl⟩ : Submonoid.powers h), ?_⟩
    have h1 := kLoc_mk'_mul φ h hu a n
    rw [ha, mul_comm (φ h ^ n)] at h1
    exact (hu.pow n).mul_left_injective h1

theorem kSat_mono_of_dvd (φ : A →+* K) {h₁ h₂ : A} (m : ℕ) (hd : h₁ ∣ h₂ ^ m) :
    kSat φ h₁ ⊆ kSat φ h₂ := by
  rintro z ⟨n, a, ha⟩
  obtain ⟨c, hc⟩ := hd
  refine ⟨m * n, a * c ^ n, ?_⟩
  have : φ h₂ ^ (m * n) = φ h₁ ^ n * φ c ^ n := by
    rw [pow_mul, ← map_pow, hc, map_mul, mul_pow]
  rw [this, map_mul, map_pow, ha]
  ring

theorem kLoc_range_eq_of_dvd (φ : A →+* K) {h₁ h₂ : A} (hu₁ : IsUnit (φ h₁)) (hu₂ : IsUnit (φ h₂))
    (m₁ m₂ : ℕ) (hd₁ : h₁ ∣ h₂ ^ m₁) (hd₂ : h₂ ∣ h₁ ^ m₂) :
    (kLoc φ h₁ hu₁).range = (kLoc φ h₂ hu₂).range := by
  apply SetLike.coe_injective
  change Set.range _ = Set.range _
  rw [range_kLoc_eq, range_kLoc_eq]
  exact (kSat_mono_of_dvd φ m₁ hd₁).antisymm (kSat_mono_of_dvd φ m₂ hd₂)

/-- The restriction `A[1/h] → A[1/(h h')]`. -/
def kRes (h h' : A) : Localization.Away h →+* Localization.Away (h * h') :=
  IsLocalization.Away.lift h (g := algebraMap A (Localization.Away (h * h')))
    (IsLocalization.Away.isUnit_of_dvd (h * h') (Dvd.intro h' rfl))

/-- The restriction `A[1/h'] → A[1/(h h')]`. -/
def kRes' (h h' : A) : Localization.Away h' →+* Localization.Away (h * h') :=
  IsLocalization.Away.lift h' (g := algebraMap A (Localization.Away (h * h')))
    (IsLocalization.Away.isUnit_of_dvd (h * h') (Dvd.intro_left h rfl))

theorem kRes_algebraMap (h h' : A) (a : A) : kRes h h' (algebraMap A _ a) = algebraMap A _ a :=
  IsLocalization.Away.lift_eq _ _ a

theorem kRes'_algebraMap (h h' : A) (a : A) : kRes' h h' (algebraMap A _ a) = algebraMap A _ a :=
  IsLocalization.Away.lift_eq _ _ a

theorem isUnit_mul_of_kLoc (φ : A →+* K) {h h' : A} (hu : IsUnit (φ h)) (hu' : IsUnit (φ h')) :
    IsUnit (φ (h * h')) := by rw [map_mul]; exact hu.mul hu'

theorem kLoc_comp_kRes (φ : A →+* K) (h h' : A) (hu : IsUnit (φ h)) (hu' : IsUnit (φ (h * h'))) :
    (kLoc φ (h * h') hu').comp (kRes h h') = kLoc φ h hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers h)
  ext a
  simp [kRes_algebraMap, kLoc_algebraMap]

theorem kLoc_comp_kRes' (φ : A →+* K) (h h' : A) (hu : IsUnit (φ h')) (hu' : IsUnit (φ (h * h'))) :
    (kLoc φ (h * h') hu').comp (kRes' h h') = kLoc φ h' hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers h')
  ext a
  simp [kRes'_algebraMap, kLoc_algebraMap]

end loc

/-! ## The input data -/

/-- Affine charts embedded in a common ring `K`, with overlap elements satisfying the pair and
triple image conditions. -/
structure KGlueInput where
  /-- The index type. -/
  J : Type
  /-- The common ring. -/
  K : Type
  [instK : CommRing K]
  /-- The chart rings. -/
  A : J → Type
  [instA : ∀ i, CommRing (A i)]
  /-- The embeddings. -/
  φ : ∀ i, A i →+* K
  /-- The overlap elements. -/
  g : ∀ i, J → A i
  φ_inj : ∀ i, Function.Injective (φ i)
  g_unit : ∀ i j, IsUnit (φ i (g i j))
  g_self : ∀ i, IsUnit (g i i)
  pair : ∀ i j, (kLoc (φ i) (g i j) (g_unit i j)).range = (kLoc (φ j) (g j i) (g_unit j i)).range
  triple : ∀ i j k,
    (kLoc (φ i) (g i j * g i k) (isUnit_mul_of_kLoc _ (g_unit i j) (g_unit i k))).range =
      (kLoc (φ j) (g j k * g j i) (isUnit_mul_of_kLoc _ (g_unit j k) (g_unit j i))).range

attribute [instance] KGlueInput.instK KGlueInput.instA

namespace KGlueInput

variable (D : KGlueInput)

/-- The pair overlap localization `A i[1/g i j]`. -/
abbrev Ov (i j : D.J) := Localization.Away (D.g i j)

/-- The triple overlap localization `A i[1/(g i j · g i k)]`. -/
abbrev Ov3 (i j k : D.J) := Localization.Away (D.g i j * D.g i k)

/-- The embedding of a pair overlap into `K`. -/
def loc2 (i j : D.J) : D.Ov i j →+* D.K := kLoc (D.φ i) (D.g i j) (D.g_unit i j)

/-- The embedding of a triple overlap into `K`. -/
def loc3 (i j k : D.J) : D.Ov3 i j k →+* D.K :=
  kLoc (D.φ i) (D.g i j * D.g i k) (isUnit_mul_of_kLoc _ (D.g_unit i j) (D.g_unit i k))

theorem loc2_injective (i j : D.J) : Function.Injective (D.loc2 i j) :=
  kLoc_injective _ (D.φ_inj i) _ _

theorem loc3_injective (i j k : D.J) : Function.Injective (D.loc3 i j k) :=
  kLoc_injective _ (D.φ_inj i) _ _

/-- The ring transition `A j[1/g j i] → A i[1/g i j]`, compatible with the embeddings. -/
def tau (i j : D.J) : D.Ov j i ≃+* D.Ov i j :=
  kTransfer (D.loc2 j i) (D.loc2 i j) (D.loc2_injective j i) (D.loc2_injective i j)
    (D.pair j i)

theorem loc2_tau (i j : D.J) (x : D.Ov j i) : D.loc2 i j (D.tau i j x) = D.loc2 j i x :=
  kTransfer_spec _ _ _ _ _ x

/-- The ring transition between triple overlaps `A j[1/(g j k g j i)] → A i[1/(g i j g i k)]`. -/
def tau3 (i j k : D.J) : D.Ov3 j k i ≃+* D.Ov3 i j k :=
  kTransfer (D.loc3 j k i) (D.loc3 i j k) (D.loc3_injective j k i) (D.loc3_injective i j k)
    (D.triple i j k).symm

theorem loc3_tau3 (i j k : D.J) (x : D.Ov3 j k i) :
    D.loc3 i j k (D.tau3 i j k x) = D.loc3 j k i x :=
  kTransfer_spec _ _ _ _ _ x

theorem loc3_res (i j k : D.J) (x : D.Ov i j) :
    D.loc3 i j k (kRes (D.g i j) (D.g i k) x) = D.loc2 i j x :=
  RingHom.congr_fun (kLoc_comp_kRes _ _ _ _
    (isUnit_mul_of_kLoc _ (D.g_unit i j) (D.g_unit i k))) x

theorem loc3_res' (i j k : D.J) (x : D.Ov i k) :
    D.loc3 i j k (kRes' (D.g i j) (D.g i k) x) = D.loc2 i k x :=
  RingHom.congr_fun (kLoc_comp_kRes' _ _ _ _
    (isUnit_mul_of_kLoc _ (D.g_unit i j) (D.g_unit i k))) x

theorem loc2_algebraMap (i j : D.J) (a : D.A i) : D.loc2 i j (algebraMap _ _ a) = D.φ i a :=
  kLoc_algebraMap _ _ _ a

/-! ## Schemes -/

/-- The chart schemes. -/
abbrev U (i : D.J) : Scheme := Spec (CommRingCat.of (D.A i))

/-- The overlap schemes. -/
abbrev V (i j : D.J) : Scheme := Spec (CommRingCat.of (D.Ov i j))

/-- The overlap open immersions. -/
def f (i j : D.J) : D.V i j ⟶ D.U i := Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance f_isOpenImmersion (i j : D.J) : IsOpenImmersion (D.f i j) := by
  unfold f; infer_instance

/-- The triple overlap open immersion. -/
def f3 (i j k : D.J) : Spec (CommRingCat.of (D.Ov3 i j k)) ⟶ D.U i :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance f3_isOpenImmersion (i j k : D.J) : IsOpenImmersion (D.f3 i j k) := by
  unfold f3; infer_instance

theorem range_f3 (i j k : D.J) :
    Set.range (D.f3 i j k) = Set.range (D.f i j) ∩ Set.range (D.f i k) := by
  have h1 := range_localizationAwaySpecι (D.g i j * D.g i k)
  have h2 := range_localizationAwaySpecι (D.g i j)
  have h3 := range_localizationAwaySpecι (D.g i k)
  change Set.range (localizationAwaySpecι _ _) = Set.range (localizationAwaySpecι _ _) ∩
    Set.range (localizationAwaySpecι _ _)
  rw [h1, h2, h3, PrimeSpectrum.basicOpen_mul]
  rfl

theorem res_f (i j k : D.J) :
    Spec.map (CommRingCat.ofHom (kRes (D.g i j) (D.g i k))) ≫ D.f i j = D.f3 i j k := by
  unfold f f3
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext fun a => kRes_algebraMap _ _ a

theorem res'_f (i j k : D.J) :
    Spec.map (CommRingCat.ofHom (kRes' (D.g i j) (D.g i k))) ≫ D.f i k = D.f3 i j k := by
  unfold f f3
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext fun a => kRes'_algebraMap _ _ a

/-- The literal pullback `V i j ×_{U i} V i k` is the triple overlap. -/
def pbIso (i j k : D.J) :
    pullback (D.f i j) (D.f i k) ≅ Spec (CommRingCat.of (D.Ov3 i j k)) :=
  pullbackIsoOfRangeInter _ _ (D.f3 i j k) (D.range_f3 i j k)

@[reassoc]
theorem pbIso_inv_fst (i j k : D.J) :
    (D.pbIso i j k).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (kRes (D.g i j) (D.g i k))) :=
  pullbackIsoOfRangeInter_inv_fst _ _ _ _ _ (D.res_f i j k)

@[reassoc]
theorem pbIso_inv_snd (i j k : D.J) :
    (D.pbIso i j k).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (kRes' (D.g i j) (D.g i k))) :=
  pullbackIsoOfRangeInter_inv_snd _ _ _ _ _ (D.res'_f i j k)

/-- The transition `t i j : V i j ⟶ V j i`. -/
def t (i j : D.J) : D.V i j ⟶ D.V j i := Spec.map (CommRingCat.ofHom (D.tau i j).toRingHom)

/-- The triple transition `t' i j k`. -/
def t' (i j k : D.J) : pullback (D.f i j) (D.f i k) ⟶ pullback (D.f j k) (D.f j i) :=
  (D.pbIso i j k).hom ≫ Spec.map (CommRingCat.ofHom (D.tau3 i j k).toRingHom) ≫
    (D.pbIso j k i).inv

theorem tau_self (i : D.J) : (D.tau i i).toRingHom = RingHom.id _ := by
  ext x
  exact D.loc2_injective i i (D.loc2_tau i i x)

theorem t_self (i : D.J) : D.t i i = 𝟙 _ := by
  rw [t, tau_self]
  exact Spec.map_id _

theorem f_self_isIso (i : D.J) : IsIso (D.f i i) :=
  isIso_localizationAwaySpecι_of_isUnit _ (D.g_self i)

theorem t'_fac (i j k : D.J) :
    D.t' i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.t i j := by
  rw [t', Category.assoc, Category.assoc, pbIso_inv_snd,
    show pullback.fst (D.f i j) (D.f i k) =
      (D.pbIso i j k).hom ≫ (D.pbIso i j k).inv ≫ pullback.fst _ _ by
        rw [Iso.hom_inv_id_assoc], pbIso_inv_fst, Category.assoc, t, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  ext1
  apply RingHom.ext
  intro x
  apply D.loc3_injective i j k
  change D.loc3 i j k (D.tau3 i j k (kRes' (D.g j k) (D.g j i) x)) =
    D.loc3 i j k (kRes (D.g i j) (D.g i k) (D.tau i j x))
  rw [loc3_tau3, loc3_res', loc3_res, loc2_tau]

theorem tau3_cocycle (i j k : D.J) :
    CommRingCat.ofHom (D.tau3 k i j).toRingHom ≫ CommRingCat.ofHom (D.tau3 j k i).toRingHom ≫
      CommRingCat.ofHom (D.tau3 i j k).toRingHom = 𝟙 _ := by
  ext1
  apply RingHom.ext
  intro x
  apply D.loc3_injective i j k
  change D.loc3 i j k (D.tau3 i j k (D.tau3 j k i (D.tau3 k i j x))) = D.loc3 i j k x
  rw [loc3_tau3, loc3_tau3, loc3_tau3]

theorem t'_cocycle (i j k : D.J) : D.t' i j k ≫ D.t' j k i ≫ D.t' k i j = 𝟙 _ := by
  have h2 : Spec.map (CommRingCat.ofHom (D.tau3 i j k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (D.tau3 j k i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (D.tau3 k i j).toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc, tau3_cocycle, Spec.map_id]
  simp only [t', Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h2, Iso.hom_inv_id]

/-- **The genuine scheme glue data.** -/
def glueData : Scheme.GlueData where
  J := D.J
  U := D.U
  V ij := D.V ij.1 ij.2
  f := D.f
  f_id := D.f_self_isIso
  f_open := inferInstance
  t := D.t
  t_id := D.t_self
  t' := D.t'
  t_fac := D.t'_fac
  cocycle := D.t'_cocycle

/-- The glued scheme. -/
abbrev glued : Scheme := D.glueData.glued

/-- The chart open immersions. -/
def ι (i : D.J) : D.U i ⟶ D.glued := D.glueData.ι i

instance ι_isOpenImmersion (i : D.J) : IsOpenImmersion (D.ι i) := by
  exact D.glueData.ι_isOpenImmersion i

/-- **All-point cover** of the glued scheme by the charts. -/
theorem ι_jointly_surjective (x : D.glued) : ∃ i y, D.ι i y = x :=
  D.glueData.ι_jointly_surjective x

/-- The glue condition. -/
theorem glue_condition (i j : D.J) : D.t i j ≫ D.f j i ≫ D.ι j = D.f i j ≫ D.ι i :=
  D.glueData.glue_condition i j

/-- **The overlaps are the actual intersections**: `V i j` is the pullback of the two chart
embeddings. -/
theorem overlap_isPullback (i j : D.J) :
    IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) :=
  ⟨⟨(D.glue_condition i j).symm⟩, ⟨D.glueData.vPullbackConeIsLimit i j⟩⟩

/-! ## Gluing compatible chart maps -/

variable {S : Type} [CommRing S] (σ : S →+* D.K) (π : ∀ i, S →+* D.A i)
  (hπ : ∀ i, (D.φ i).comp (π i) = σ)
include hπ

theorem desc_compatible (i j : D.J) :
    D.glueData.f i j ≫ Spec.map (CommRingCat.ofHom (π i)) =
      (D.glueData.t i j ≫ D.glueData.f j i) ≫ Spec.map (CommRingCat.ofHom (π j)) := by
  change D.f i j ≫ _ = (D.t i j ≫ D.f j i) ≫ _
  simp only [f, t, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply D.loc2_injective i j
  change D.loc2 i j (algebraMap _ _ (π i x)) = D.loc2 i j (D.tau i j (algebraMap _ _ (π j x)))
  rw [loc2_tau, loc2_algebraMap, loc2_algebraMap]
  exact (RingHom.congr_fun (hπ i) x).trans (RingHom.congr_fun (hπ j) x).symm

/-- The glued morphism to `Spec S`. -/
def desc : D.glued ⟶ Spec (CommRingCat.of S) :=
  glueCompatibleMorphisms D.glueData
    (fun i : D.J => Spec.map (CommRingCat.ofHom (R := S) (S := D.A i) (π i)))
    (D.desc_compatible σ π hπ)

@[reassoc]
theorem ι_desc (i : D.J) : D.ι i ≫ D.desc σ π hπ = Spec.map (CommRingCat.ofHom (π i)) :=
  ι_glueCompatibleMorphisms D.glueData _ _ i

end KGlueInput

end

end E11Paper1
