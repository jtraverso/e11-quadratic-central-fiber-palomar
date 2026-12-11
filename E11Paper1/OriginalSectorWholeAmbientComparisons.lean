module

public import E11Paper1.KEmbeddingGlueData
public import E11Paper1.OriginalSectorAffineComparisons
public import E11Paper1.OriginalSectorGraphRegularity
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

/-! Descent construction. Descent of common-ring glue data along
surjective chart maps. Applications must prove the new chart embeddings
injective; that hypothesis is not an axiom about the E11 models. -/
namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace KGlueQuotient

section localization
variable {A B K L : Type} [CommRing A] [CommRing B] [CommRing K] [CommRing L]

theorem awayMap_surjective (π : A →+* B) (hπ : Function.Surjective π) (x : A) :
    Function.Surjective (Localization.awayMap π x) := by
  apply Localization.awayMap_surjective_iff.mpr
  intro b
  obtain ⟨a, ha⟩ := hπ b
  exact ⟨a, 0, by simpa only [pow_zero, one_mul] using ha⟩

theorem awayMap_base (π : A →+* B) (x a : A) :
    Localization.awayMap π x (algebraMap A _ a) = algebraMap B _ (π a) := by
  change IsLocalization.map _ π _ (algebraMap A _ a) = _
  rw [IsLocalization.map_eq]

theorem loc_commutes (π : A →+* B) (φ : A →+* K) (ψ : B →+* L) (q : K →+* L)
    (hφ : q.comp φ = ψ.comp π) (x : A) (hu : IsUnit (φ x)) (hv : IsUnit (ψ (π x))) :
    q.comp (kLoc φ x hu) = (kLoc ψ (π x) hv).comp (Localization.awayMap π x) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext
  intro a
  change q (kLoc φ x hu (algebraMap A _ a)) =
    kLoc ψ (π x) hv (Localization.awayMap π x (algebraMap A _ a))
  rw [kLoc_algebraMap, awayMap_base, kLoc_algebraMap]
  exact RingHom.congr_fun hφ a

theorem loc_range (π : A →+* B) (hπ : Function.Surjective π) (φ : A →+* K)
    (ψ : B →+* L) (q : K →+* L) (hφ : q.comp φ = ψ.comp π)
    (x : A) (hu : IsUnit (φ x)) (hv : IsUnit (ψ (π x))) :
    Set.range (kLoc ψ (π x) hv) = q '' Set.range (kLoc φ x hu) := by
  have hc := loc_commutes π φ ψ q hφ x hu hv
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := awayMap_surjective π hπ x b
    exact ⟨kLoc φ x hu a, ⟨a, rfl⟩, RingHom.congr_fun hc a⟩
  · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
    exact ⟨Localization.awayMap π x a, (RingHom.congr_fun hc a).symm⟩

theorem loc_range_of_eq (π : A →+* B) (hπ : Function.Surjective π) (φ : A →+* K)
    (ψ : B →+* L) (q : K →+* L) (hφ : q.comp φ = ψ.comp π)
    (x : A) (y : B) (he : π x = y) (hu : IsUnit (φ x)) (hv : IsUnit (ψ y)) :
    Set.range (kLoc ψ y hv) = q '' Set.range (kLoc φ x hu) := by
  subst y
  exact loc_range π hπ φ ψ q hφ x hu hv

end localization

variable (D : KGlueInput) {L : Type} [CommRing L] (q : D.K →+* L)
  (B : D.J → Type) [∀ i, CommRing (B i)]
  (π : ∀ i, D.A i →+* B i) (hπ : ∀ i, Function.Surjective (π i))
  (φ : ∀ i, B i →+* L) (hφ : ∀ i, q.comp (D.φ i) = (φ i).comp (π i))
  (hinj : ∀ i, Function.Injective (φ i))

include q hφ in
theorem image_unit (i j : D.J) : IsUnit (φ i (π i (D.g i j))) := by
  have h := (D.g_unit i j).map q
  have he := RingHom.congr_fun (hφ i) (D.g i j)
  change q (D.φ i (D.g i j)) = φ i (π i (D.g i j)) at he
  rw [← he]
  exact h

def input : KGlueInput where
  J := D.J
  K := L
  A := B
  φ := φ
  φ_inj := hinj
  g i j := π i (D.g i j)
  g_unit i j := image_unit D q B π φ hφ i j
  g_self i := (D.g_self i).map (π i)
  pair i j := by
    apply SetLike.coe_injective
    change Set.range (kLoc (φ i) (π i (D.g i j)) _) =
      Set.range (kLoc (φ j) (π j (D.g j i)) _)
    rw [loc_range (π i) (hπ i) (D.φ i) (φ i) q (hφ i) _ (D.g_unit i j),
      loc_range (π j) (hπ j) (D.φ j) (φ j) q (hφ j) _ (D.g_unit j i)]
    exact congrArg (fun S : Set D.K => q '' S)
      (congrArg (fun S : Subring D.K => (S : Set D.K)) (D.pair i j))
  triple i j k := by
    apply SetLike.coe_injective
    change Set.range (kLoc (φ i) (π i (D.g i j) * π i (D.g i k)) _) =
      Set.range (kLoc (φ j) (π j (D.g j k) * π j (D.g j i)) _)
    have hi := loc_range_of_eq (π i) (hπ i) (D.φ i) (φ i) q (hφ i)
      (D.g i j * D.g i k) (π i (D.g i j) * π i (D.g i k)) (map_mul (π i) _ _)
      (by simpa only [map_mul] using (D.g_unit i j).mul (D.g_unit i k))
      (by simpa only [map_mul] using (image_unit D q B π φ hφ i j).mul (image_unit D q B π φ hφ i k))
    have hj := loc_range_of_eq (π j) (hπ j) (D.φ j) (φ j) q (hφ j)
      (D.g j k * D.g j i) (π j (D.g j k) * π j (D.g j i)) (map_mul (π j) _ _)
      (by simpa only [map_mul] using (D.g_unit j k).mul (D.g_unit j i))
      (by simpa only [map_mul] using (image_unit D q B π φ hφ j k).mul (image_unit D q B π φ hφ j i))
    calc
      _ = q '' Set.range (kLoc (D.φ i) (D.g i j * D.g i k) _) := hi
      _ = q '' Set.range (kLoc (D.φ j) (D.g j k * D.g j i) _) :=
        congrArg (fun S : Set D.K => q '' S)
          (congrArg (fun S : Subring D.K => (S : Set D.K)) (D.triple i j k))
      _ = _ := hj.symm

end KGlueQuotient
end
end E11Paper1


/-! The actual graph charts embed into one common quotient ring. The
injectivity is proved using regular coordinates on the whole charts.
Only the comparison ring uses the torus; the models retain their boundary. -/
namespace E11Paper1
noncomputable section
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorGraphEmbeddings
open OriginalSectorFaces OriginalSectorCartier OriginalSectorFaceRings
open OriginalSectorGraphRegularity

theorem regular_prod {A : Type} [CommRing A] {ι : Type} (S : Finset ι)
    (f : ι → A) (hf : ∀ l ∈ S, IsRegular (f l)) : IsRegular (∏ l ∈ S, f l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (isRegular_one : IsRegular (1 : A))
  | @insert l S hl ih =>
      rw [Finset.prod_insert hl]
      exact (hf l (Finset.mem_insert_self _ _)).mul
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem signed_monomial_regular (i : Fin 10) (c : Fin 15) (m : Fin 5 →₀ ℕ) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {OriginalSectorGraph.graphPolynomial i c})
      (UniversalSectorFan.signHom c (MvPolynomial.monomial m 1))) := by
  rw [UniversalSectorFan.signHom, MvPolynomial.aeval_monomial]
  simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, map_pow, map_mul]
  apply regular_prod
  intro l _
  apply IsRegular.pow
  apply IsRegular.mul
  · have hs : IsUnit (UniversalSectorFan.coordinateSign c l) := by
      unfold UniversalSectorFan.coordinateSign
      split_ifs <;> norm_num
    exact (hs.map ((Ideal.Quotient.mk (Ideal.span {OriginalSectorGraph.graphPolynomial i c})).comp
      (MvPolynomial.C : ℂ →+* HypAmbient))).isRegular
  · exact hyp_regular _ (graph_constant i c) l

theorem denominator_regular (i : Fin 10) (c : Fin 15) (w : Fin 5 → ℕ) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
      (UniversalSectorFan.monomialDenominator c w)) := by
  apply regular_of_equiv (OriginalSectorGraph.coefficientQuotient i c).toRingEquiv
  change IsRegular (OriginalSectorGraph.coefficientQuotient i c
    (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
      (UniversalSectorFan.monomialDenominator c w)))
  rw [OriginalSectorGraph.coefficientQuotient_mk]
  change IsRegular (Ideal.Quotient.mk _ (UniversalSectorFan.signHom c
    (UniversalSectorFan.positiveCoefficientEquiv c
      (AddMonoidAlgebra.single (UniversalSectorFan.denominator c w) 1))))
  rw [UniversalSectorFan.positiveCoefficientEquiv_single]
  exact signed_monomial_regular i c _

theorem localization_injective (i : Fin 10) (c : Fin 15) (f : Finset RayCode) :
    Function.Injective (algebraMap (OriginalSectorGlued.ChartRing i c)
      (OriginalSectorGraphFaces.Chart i c f)) := by
  apply (IsLocalization.injective_iff_isRegular
    (S := OriginalSectorGraphFaces.Chart i c f)
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
      (UniversalSectorFan.monomialDenominator c (weight i c f))))).mpr
  rintro ⟨_, n, rfl⟩
  exact (denominator_regular i c _).pow n

def emptyCharacters : UniversalSectorFan.dualMonoid (globalRays ∅) ≃+ UniversalSectorFan.Lattice where
  toFun := Subtype.val
  invFun m := ⟨m, by intro r hr; simp [globalRays] at hr⟩
  left_inv m := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def emptyRing : FaceRing ∅ ≃ₐ[ℂ] UniversalSectorFan.K :=
  AddMonoidAlgebra.domCongr ℂ ℂ emptyCharacters

theorem emptyRing_embed : emptyRing.toRingHom = UniversalSectorFan.embed (globalRays ∅) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    change emptyRing (AddMonoidAlgebra.single 0 a) = _
    rw [emptyRing, AddMonoidAlgebra.domCongr_single, UniversalSectorFan.embed_single]
    rfl
  · intro m
    change emptyRing (AddMonoidAlgebra.single m 1) = _
    rw [emptyRing, AddMonoidAlgebra.domCongr_single, UniversalSectorFan.embed_single]
    rfl

theorem empty_face (i j : Fin 10) : (∅ : Finset RayCode) ∈ facesOn i (sectorRays j) := by
  apply (mem_facesOn i _ ∅).mpr
  exact ⟨0, Finset.empty_subset _, by simp⟩

abbrev Common := OriginalSectorGraphFaces.Quotient 0 0 ∅ (Finset.empty_subset _)

def quotient : UniversalSectorFan.K →+* Common :=
  (Ideal.Quotient.mk _).comp emptyRing.symm.toRingHom

def quotientLocal (i : Fin 10) : UniversalSectorFan.K →+* Common :=
  quotient.comp (OriginalSectorSigned.toGlobal i).toRingHom

def embedding (i : Fin 10) (c : Fin 15) : OriginalSectorGlued.ChartRing i c →+* Common :=
  ((graphQuotientIso i 0 c 0 ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    (empty_face i 0)).toRingHom).comp
    ((OriginalSectorGraphFaces.chartIso i c ∅ (Finset.empty_subset _)).toRingHom.comp
      (algebraMap (OriginalSectorGlued.ChartRing i c) (OriginalSectorGraphFaces.Chart i c ∅)))

theorem embedding_injective (i : Fin 10) (c : Fin 15) : Function.Injective (embedding i c) := by
  intro x y h
  apply localization_injective i c ∅
  apply (OriginalSectorGraphFaces.chartIso i c ∅ (Finset.empty_subset _)).injective
  apply (graphQuotientIso i 0 c 0 ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    (empty_face i 0)).injective
  exact h

theorem embedding_mk (i : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    embedding i c (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) a) =
      quotientLocal i (UniversalSectorFan.embed (UniversalSectorFan.rays c) a) := by
  change graphQuotientIso i 0 c 0 ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    (empty_face i 0) (OriginalSectorGraphFaces.chartIso i c ∅ (Finset.empty_subset _)
      (algebraMap (OriginalSectorGlued.ChartRing i c) _ (Ideal.Quotient.mk _ a))) = _
  rw [OriginalSectorGraphFaces.chartIso_mk, graphQuotientIso_mk]
  change Ideal.Quotient.mk _ (iso i c ∅ (Finset.empty_subset _)
      (algebraMap (UniversalSectorFan.A c) _ a)) =
    Ideal.Quotient.mk _ (emptyRing.symm (OriginalSectorSigned.toGlobal i
      (UniversalSectorFan.embed (UniversalSectorFan.rays c) a)))
  apply congrArg (Ideal.Quotient.mk _)
  apply emptyRing.injective
  rw [AlgEquiv.apply_symm_apply]
  change emptyRing.toRingHom _ = _
  rw [emptyRing_embed]
  exact RingHom.congr_fun (embedding_comp i c ∅ (Finset.empty_subset _)) a

def input (i : Fin 10) : KGlueInput := by
  let π (c : Fin 15) : UniversalSectorFan.A c →+* OriginalSectorGlued.ChartRing i c :=
    Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
  exact KGlueQuotient.input UniversalSectorFan.input (quotientLocal i)
    (OriginalSectorGlued.ChartRing i) π
    (fun c => Ideal.Quotient.mk_surjective
      (I := Ideal.span {OriginalSectorGlued.graphEquation i c}))
    (embedding i) (fun c => by
      apply RingHom.ext
      intro a
      exact (embedding_mk i c a).symm)
    (embedding_injective i)

end OriginalSectorGraphEmbeddings
end
end E11Paper1


/-! Whole ambient open comparisons. All fifteen original-face pieces are
used, and compatibility is on their actual intersections. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
namespace OriginalSectorWholeAmbient
open OriginalSectorFaces OriginalSectorSigned OriginalSectorCartier
open OriginalSectorFaceChartMaps OriginalSectorFaceRestrictions

theorem restricted_separator_zero (i j : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ restrictedCodes i j c) :
    ∀ r ∈ globalRays f, UniversalSectorFan.pair r
      ((characterEquiv i).symm (UniversalSectorFan.separator c
        (OriginalSectorWeightedFaces.actualWeight i j c))) = 0 := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  have h := Finset.mem_filter.mp (hf ha)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h.1
  rw [rayCode_original, pairing_transport, AddEquiv.apply_symm_apply,
    UniversalSectorFan.separator_pairing]
  have hz := (OriginalSectorFaceOpens.weight_zero i j c l).mpr
    ((faceWeight_zero i j c l).mpr h.2)
  simp only [OriginalSectorWeightedFaces.actualWeight, Pi.add_apply, hz,
    zero_add, Nat.cast_zero]

theorem unit_of_global_monomial (i j : Fin 10) (c : Fin 15) (x : Piece i j c)
    (m : UniversalSectorFan.Lattice) (a : ℂˣ)
    (hm : ∀ r ∈ globalRays (restrictedCodes i j c), UniversalSectorFan.pair r m = 0)
    (he : embedding i j c x = AddMonoidAlgebra.single m a.val) : IsUnit x := by
  have hu := isUnit_of_embed_single _ (OriginalSectorWeightedFaces.actualIso i j c x)
    m a hm he
  have hmap := hu.map (OriginalSectorWeightedFaces.actualIso i j c).symm.toRingHom
  change IsUnit ((OriginalSectorWeightedFaces.actualIso i j c).symm
    (OriginalSectorWeightedFaces.actualIso i j c x)) at hmap
  simpa only [RingEquiv.symm_apply_apply] using hmap

theorem beta_reverse_element_unit (i j : Fin 10) (c : Fin 15) :
    IsUnit (beta i j c (element j i (matchingChart i j c))) := by
  let d := matchingChart i j c
  let m := UniversalSectorFan.separator d (OriginalSectorWeightedFaces.actualWeight j i d)
  apply unit_of_global_monomial i j c _ ((characterEquiv j).symm m) ((-1 : ℂˣ) ^ m 4)
    (restricted_separator_zero j i d _ (matchingChart_spec i j c))
  have h := RingHom.congr_fun (beta_global i j c) (element j i d)
  change embedding i j c (beta i j c (element j i d)) =
    toGlobal j (UniversalSectorFan.embed _ (element j i d)) at h
  rw [h]
  change toGlobal j (UniversalSectorFan.embed _
    (AddMonoidAlgebra.single (UniversalSectorFan.denominator d _) 1)) = _
  rw [UniversalSectorFan.embed_single, toGlobal_single, one_mul]
  rfl

def lift (i j : Fin 10) (c : Fin 15) :
    Piece j i (matchingChart i j c) →+* Piece i j c :=
  IsLocalization.Away.lift (element j i (matchingChart i j c)) (beta_reverse_element_unit i j c)

theorem lift_base (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A (matchingChart i j c)) :
    lift i j c (algebraMap _ _ a) = beta i j c a :=
  IsLocalization.Away.lift_eq _ _ a

theorem lift_global (i j : Fin 10) (c : Fin 15) :
    (embedding i j c).comp (lift i j c) = embedding j i (matchingChart i j c) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (element j i (matchingChart i j c)))
  apply RingHom.ext
  intro a
  change embedding i j c (lift i j c (algebraMap _ _ a)) =
    embedding j i (matchingChart i j c) (algebraMap _ _ a)
  rw [lift_base]
  exact (RingHom.congr_fun (beta_global i j c) a).trans
    (RingHom.congr_fun (embedding_base j i (matchingChart i j c)) a).symm

abbrev piece (i j : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (Piece i j c)) ⟶ UniversalSectorFan.Ambient :=
  UniversalSectorFan.input.piece (fun c => c) (element i j) c

instance piece_openImmersion (i j : Fin 10) (c : Fin 15) : IsOpenImmersion (piece i j c) :=
  UniversalSectorFan.input.piece_isOpenImmersion (fun c : Fin 15 => c) (element i j) c

def W (i j : Fin 10) : UniversalSectorFan.Ambient.Opens :=
  ⨆ c, (piece i j c).opensRange

theorem piece_range (i j : Fin 10) (c : Fin 15) : Set.range (piece i j c) ⊆ W i j :=
  fun _ hx => (le_iSup (fun c => (piece i j c).opensRange) c :) hx

theorem cover (i j : Fin 10) (x : UniversalSectorFan.Ambient) (hx : x ∈ W i j) :
    ∃ c, x ∈ Set.range (piece i j c) := TopologicalSpace.Opens.mem_iSup.mp hx

def homRaw (i j : Fin 10) : (W i j).toScheme ⟶ UniversalSectorFan.Ambient :=
  pieceGlue (W i j) (piece i j) (piece_range i j) (cover i j)
    (fun c => Spec.map (CommRingCat.ofHom (beta i j c)) ≫
      UniversalSectorFan.chart (matchingChart i j c))
    (fun c d a b h => beta_compat i j c d a b h)

theorem homRaw_piece (i j : Fin 10) (c : Fin 15) :
    opensLift (W i j) (piece i j c) (piece_range i j c) ≫ homRaw i j =
      Spec.map (CommRingCat.ofHom (beta i j c)) ≫
        UniversalSectorFan.chart (matchingChart i j c) :=
  pieceMap_pieceGlue (W i j) (piece i j) (piece_range i j) (cover i j)
    (fun d => Spec.map (CommRingCat.ofHom (beta i j d)) ≫
      UniversalSectorFan.chart (matchingChart i j d))
    (fun d e a b h => beta_compat i j d e a b h) c

theorem lift_piece (i j : Fin 10) (c : Fin 15) :
    Spec.map (CommRingCat.ofHom (lift i j c)) ≫ piece j i (matchingChart i j c) =
      Spec.map (CommRingCat.ofHom (beta i j c)) ≫
        UniversalSectorFan.chart (matchingChart i j c) := by
  let d := matchingChart i j c
  let φ := algebraMap (UniversalSectorFan.A d) (Piece j i d)
  have h : (lift i j c).comp φ = beta i j c :=
    RingHom.ext (lift_base i j c)
  have hSpec : Spec.map (CommRingCat.ofHom (lift i j c)) ≫
      Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom (beta i j c)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  change Spec.map (CommRingCat.ofHom (lift i j c)) ≫
    Spec.map (CommRingCat.ofHom φ) ≫ UniversalSectorFan.chart d = _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ UniversalSectorFan.chart d) hSpec)

theorem homRaw_range (i j : Fin 10) : Set.range (homRaw i j) ⊆ W j i := by
  rintro _ ⟨x, rfl⟩
  have hx : (W i j).ι x ∈ W i j := by
    change (W i j).ι x ∈ (W i j : Set UniversalSectorFan.Ambient)
    rw [← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  obtain ⟨c, y, hy⟩ := cover i j _ hx
  have hx' : opensLift (W i j) (piece i j c) (piece_range i j c) y = x := by
    apply (W i j).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, opensLift_ι]
    exact hy
  rw [← hx', ← Scheme.Hom.comp_apply, homRaw_piece, ← lift_piece, Scheme.Hom.comp_apply]
  exact piece_range j i (matchingChart i j c) ⟨_, rfl⟩

def hom (i j : Fin 10) : (W i j).toScheme ⟶ (W j i).toScheme :=
  opensLift (W j i) (homRaw i j) (homRaw_range i j)

@[reassoc]
theorem hom_ι (i j : Fin 10) : hom i j ≫ (W j i).ι = homRaw i j := opensLift_ι _ _ _

theorem hom_piece (i j : Fin 10) (c : Fin 15) :
    opensLift (W i j) (piece i j c) (piece_range i j c) ≫ hom i j =
      Spec.map (CommRingCat.ofHom (lift i j c)) ≫
        opensLift (W j i) (piece j i (matchingChart i j c))
          (piece_range j i (matchingChart i j c)) := by
  apply (cancel_mono (W j i).ι).mp
  simp only [Category.assoc, hom_ι, opensLift_ι]
  rw [homRaw_piece, lift_piece]

theorem return_chart_unit (i j : Fin 10) (c : Fin 15) :
    IsUnit (algebraMap (UniversalSectorFan.A c) (Piece i j c)
      (fanDenominator c (matchingChart j i (matchingChart i j c)))) := by
  let a := matchingChart j i (matchingChart i j c)
  let m := UniversalSectorFan.separator c (UniversalSectorFan.weight c a)
  have ha : restrictedCodes i j c ⊆ chartCodes i a :=
    (matchingChart_spec i j c).trans (target_subset j i (matchingChart i j c))
  apply unit_of_global_monomial i j c _ ((characterEquiv i).symm m) ((-1 : ℂˣ) ^ m 4)
    (separator_zero i c a _ (OriginalSectorWeightedFaces.restricted_subset i j c) ha)
  have h := RingHom.congr_fun (embedding_base i j c) (fanDenominator c a)
  change embedding i j c (algebraMap (UniversalSectorFan.A c) _ (fanDenominator c a)) =
    toGlobal i (UniversalSectorFan.embed _ (fanDenominator c a)) at h
  rw [h]
  change toGlobal i (UniversalSectorFan.embed _
    (AddMonoidAlgebra.single (UniversalSectorFan.denominator c _) 1)) = _
  rw [UniversalSectorFan.embed_single, toGlobal_single, one_mul]
  rfl

theorem return_piece (i j : Fin 10) (c : Fin 15) :
    Spec.map (CommRingCat.ofHom (lift i j c)) ≫
        Spec.map (CommRingCat.ofHom (beta j i (matchingChart i j c))) ≫
          UniversalSectorFan.chart (matchingChart j i (matchingChart i j c)) = piece i j c := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  symm
  apply UniversalSectorFan.input.spec_ι_eq_of_K (embedding i j c) (embedding_injective i j c)
    (toGlobal i).toRingHom (algebraMap (UniversalSectorFan.A c) _)
    ((lift i j c).comp (beta j i (matchingChart i j c)))
  · exact embedding_base i j c
  · erw [← RingHom.comp_assoc, lift_global, beta_global]
    rfl
  · exact return_chart_unit i j c

theorem hom_inv_id (i j : Fin 10) : hom i j ≫ hom j i = 𝟙 _ := by
  apply (cancel_mono (W i j).ι).mp
  apply pieceGlue_hom_ext (W i j) (piece i j) (piece_range i j) (cover i j)
  intro c
  simp only [Category.assoc, hom_ι, Category.id_comp]
  rw [← Category.assoc, hom_piece]
  simp only [Category.assoc]
  rw [homRaw_piece, return_piece, opensLift_ι]

def iso (i j : Fin 10) : (W i j).toScheme ≅ (W j i).toScheme where
  hom := hom i j
  inv := hom j i
  hom_inv_id := hom_inv_id i j
  inv_hom_id := hom_inv_id j i

end OriginalSectorWholeAmbient
end
end E11Paper1

/-! The actual quotient maps on the same ambient pieces. These squares
are the interface for restricting the whole ambient comparison to its graph. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorWholeGraph
open OriginalSectorFaces OriginalSectorFaceChartMaps OriginalSectorFaceRestrictions

def quotientMap (i j : Fin 10) (c : Fin 15) :
    Piece i j c →+* OriginalSectorWeightedFaces.GraphChart i j c :=
  localizedAmbientToOriginalQuotient (UniversalSectorFan.A c)
    (Ideal.span {OriginalSectorGlued.graphEquation i c}) (element i j c)

theorem quotientMap_base (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    quotientMap i j c (algebraMap (UniversalSectorFan.A c) _ a) =
      algebraMap (OriginalSectorGlued.ChartRing i c) _ (Ideal.Quotient.mk _ a) := by
  simp only [quotientMap, localizedAmbientToOriginalQuotient,
    IsLocalization.Away.lift_eq, RingHom.comp_apply]

theorem graphChartIso_quotientMap (i j : Fin 10) (c : Fin 15) :
    (OriginalSectorWeightedFaces.graphChartIso i j c).toRingHom.comp (quotientMap i j c) =
      (Ideal.Quotient.mk _).comp (OriginalSectorWeightedFaces.actualIso i j c).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (element i j c))
  apply RingHom.ext
  intro a
  change OriginalSectorWeightedFaces.graphChartIso i j c
      (quotientMap i j c (algebraMap (UniversalSectorFan.A c) _ a)) = _
  rw [quotientMap_base, OriginalSectorWeightedFaces.graphChartIso_mk]
  change _ = Ideal.Quotient.mk _
    (OriginalSectorWeightedFaces.actualIso i j c (algebraMap (UniversalSectorFan.A c) _ a))
  rw [OriginalSectorWeightedFaces.actualIso_base]

theorem graphBeta_mk (i j : Fin 10) (c : Fin 15)
    (a : UniversalSectorFan.A (matchingChart i j c)) :
    graphBeta i j c (Ideal.Quotient.mk _ a) = quotientMap i j c (beta i j c a) := by
  apply (OriginalSectorWeightedFaces.graphChartIso i j c).injective
  have h := RingHom.congr_fun (graphChartIso_quotientMap i j c) (beta i j c a)
  change OriginalSectorWeightedFaces.graphChartIso i j c
    (quotientMap i j c (beta i j c a)) =
      Ideal.Quotient.mk _ (OriginalSectorWeightedFaces.actualIso i j c (beta i j c a)) at h
  rw [h]
  change OriginalSectorWeightedFaces.graphChartIso i j c
    ((OriginalSectorWeightedFaces.graphChartIso i j c).symm
      (graphFaceMap i j c (Ideal.Quotient.mk _ a))) = _
  rw [RingEquiv.apply_symm_apply]
  change Ideal.Quotient.mk _ (target i j c a) =
    Ideal.Quotient.mk _ (OriginalSectorWeightedFaces.actualIso i j c
      ((OriginalSectorWeightedFaces.actualIso i j c).symm (target i j c a)))
  rw [RingEquiv.apply_symm_apply]

def piece (i j : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (OriginalSectorWeightedFaces.GraphChart i j c)) ⟶
      OriginalSectorGlued.Model i :=
  Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing i c) _)) ≫
    OriginalSectorGlued.chart i c

instance (i j : Fin 10) (c : Fin 15) : IsOpenImmersion (piece i j c) := by
  unfold piece
  infer_instance

theorem piece_projection (i j : Fin 10) (c : Fin 15) :
    piece i j c ≫ OriginalSectorGlued.projection i =
      Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
        OriginalSectorWholeAmbient.piece i j c := by
  rw [piece, Category.assoc, OriginalSectorGlued.chart_projection]
  change _ = Spec.map (CommRingCat.ofHom (quotientMap i j c)) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (UniversalSectorFan.A c) _)) ≫ UniversalSectorFan.chart c)
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (algebraMap (OriginalSectorGlued.ChartRing i c)
      (OriginalSectorWeightedFaces.GraphChart i j c)).comp
      (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})) =
      (quotientMap i j c).comp (algebraMap (UniversalSectorFan.A c) _) := by
    apply RingHom.ext
    intro a
    exact (quotientMap_base i j c a).symm
  rw [h]

end OriginalSectorWholeGraph
end
end E11Paper1
