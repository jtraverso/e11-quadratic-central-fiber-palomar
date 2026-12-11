module

public import E11Paper1.Chart4.BZeroSpGlobalComponentIdeals

@[expose] public section

/-!
# SPARSE-GLOBAL-COMPONENT-DESCENT, part 2 (SG2): quasi-coherence, radicality, closed subschemes

* The global component ideals are quasi-coherent in mathlib's sense: they are
  `Scheme.IdealSheafData`, whose defining field `map_ideal_basicOpen` is the quasi-coherence
  (localization) condition on every affine open and basic open; we restate it explicitly.
* Radicality in mathlib's API: `(bZeroSpGlobalComponentIdeal r).radical = bZeroSpGlobalComponentIdeal r`.
* The actual closed subschemes `(bZeroSpGlobalComponentIdeal r).subscheme` with their closed
  immersions into the SAME scheme `BZeroSparseResolved`, kernel equal to the global ideal.
* Canonical chart pullback isomorphisms
  `pullback (bZeroSpι c) (closed immersion) ≅ Spec (U_c ⧸ (bZeroSpComponentEq c r))` over the chart.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-! ## Generic ideal-sheaf facts -/

/-- Open restriction commutes with the radical of an ideal sheaf. -/
theorem idealSheaf_radical_comap_of_isOpenImmersion {X Y : Scheme} (f : X ⟶ Y)
    [IsOpenImmersion f] (I : Y.IdealSheafData) :
    I.radical.comap f = (I.comap f).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_radical]

/-- The radical of an affine ideal sheaf is the affine ideal sheaf of the radical. -/
theorem specIdealSheafOfIdeal_radical {A : Type} [CommRing A] (I : Ideal A) :
    (specIdealSheafOfIdeal I).radical = specIdealSheafOfIdeal I.radical := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [Scheme.IdealSheafData.radical_ideal, specIdealSheafOfIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_comp]
  have hb := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv
  exact (Ideal.map_radical_of_surjective hb.2
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hb.1]; exact bot_le)).symm

/-- A radical ideal gives a radical affine ideal sheaf. -/
theorem specIdealSheafOfIdeal_radical_of_isRadical {A : Type} [CommRing A] {I : Ideal A}
    (h : I.IsRadical) : (specIdealSheafOfIdeal I).radical = specIdealSheafOfIdeal I := by
  rw [specIdealSheafOfIdeal_radical, h.radical]

/-- Equal kernels of two closed immersions give a canonical isomorphism OVER the target. -/
def closedImmersionIsoOfKerEq {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker = g.ker) : X ≅ Y :=
  haveI : IsIso (IsClosedImmersion.lift g f h.symm.le) :=
    IsClosedImmersion.isIso_of_ker_eq f g _ (IsClosedImmersion.lift_fac g f h.symm.le) h
  asIso (IsClosedImmersion.lift g f h.symm.le)

@[reassoc]
theorem closedImmersionIsoOfKerEq_hom_comp {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker = g.ker) :
    (closedImmersionIsoOfKerEq f g h).hom ≫ g = f :=
  IsClosedImmersion.lift_fac g f h.symm.le

/-- On an affine chart, the closed subscheme of `specIdealSheafOfIdeal K` is `Spec (A ⧸ K)`. -/
def specIdealSheafSubschemeIso {A : Type} [CommRing A] (K : Ideal A)
    (I : (Spec (CommRingCat.of A)).IdealSheafData) (hI : I = specIdealSheafOfIdeal K) :
    I.subscheme ≅ Spec (CommRingCat.of (A ⧸ K)) :=
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  closedImmersionIsoOfKerEq I.subschemeι (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))
    (by rw [Scheme.IdealSheafData.ker_subschemeι, specQuotientKer_eq_specIdealSheafOfIdeal, hI])

@[reassoc]
theorem specIdealSheafSubschemeIso_hom_comp {A : Type} [CommRing A] (K : Ideal A)
    (I : (Spec (CommRingCat.of A)).IdealSheafData) (hI : I = specIdealSheafOfIdeal K) :
    (specIdealSheafSubschemeIso K I hI).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) = I.subschemeι := by
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact closedImmersionIsoOfKerEq_hom_comp _ _ _

/-! ## Radicality and quasi-coherence of the ten global component ideals -/

/-- Radicality on a sparse ideal sheaf is checked on the eight charts. -/
theorem bZeroSpIdealSheaf_radical_eq_of_charts (I : BZeroSparseResolved.IdealSheafData)
    (h : ∀ c, (I.comap (bZeroSpι c)).radical = I.comap (bZeroSpι c)) : I.radical = I :=
  bZeroSpIdealSheaf_ext fun c => by
    rw [idealSheaf_radical_comap_of_isOpenImmersion, h c]

/-- The chart component ideals are radical (present labels: smooth coordinate hypersurface of the
actual chart; absent labels: the unit ideal). -/
theorem bZeroSpComponentEq_span_isRadical (c : BZeroSpChart) (r : BZeroSpRay) :
    (Ideal.span {bZeroSpComponentEq c r}).IsRadical := by
  by_cases hr : r ∈ bZeroSpLabels c
  · rw [bZeroSpComponentEq_eq c r hr]
    exact sp_component_isRadical _ (bZeroSp_logNondeg c) _ (bZeroSpComponentIdx_toric c r hr)
  · rw [bZeroSpComponentEq_notMem c r hr, Ideal.span_singleton_one]
    exact fun _ _ => Submodule.mem_top

/-- **SG2, radicality** of every global component ideal, in mathlib's ideal-sheaf API. -/
theorem bZeroSpGlobalComponentIdeal_isRadical (r : BZeroSpRay) :
    (bZeroSpGlobalComponentIdeal r).radical = bZeroSpGlobalComponentIdeal r :=
  bZeroSpIdealSheaf_radical_eq_of_charts _ fun c => by
    rw [bZeroSpGlobalComponentIdeal_chart]
    exact specIdealSheafOfIdeal_radical_of_isRadical (bZeroSpComponentEq_span_isRadical c r)

/-- Radicality of the section ideal over EVERY affine open. -/
theorem bZeroSpGlobalComponentIdeal_ideal_isRadical (r : BZeroSpRay)
    (U : BZeroSparseResolved.affineOpens) :
    ((bZeroSpGlobalComponentIdeal r).ideal U).IsRadical := by
  rw [← bZeroSpGlobalComponentIdeal_isRadical r, Scheme.IdealSheafData.radical_ideal]
  exact Ideal.radical_isRadical _

/-- **SG2, quasi-coherence**: the localization condition on every affine open and basic open. -/
theorem bZeroSpGlobalComponentIdeal_quasiCoherent (r : BZeroSpRay)
    (U : BZeroSparseResolved.affineOpens) (f : Γ(BZeroSparseResolved, U)) :
    ((bZeroSpGlobalComponentIdeal r).ideal U).map
        (BZeroSparseResolved.presheaf.map (homOfLE (BZeroSparseResolved.basicOpen_le f)).op).hom =
      (bZeroSpGlobalComponentIdeal r).ideal (BZeroSparseResolved.affineBasicOpen f) :=
  (bZeroSpGlobalComponentIdeal r).map_ideal_basicOpen U f

/-! ## The closed component subschemes -/

/-- **The closed component subscheme of a ray** inside the existing `BZeroSparseResolved`. -/
abbrev BZeroSpComponentSubscheme (r : BZeroSpRay) : Scheme :=
  (bZeroSpGlobalComponentIdeal r).subscheme

/-- Its closed immersion into the SAME sparse resolution. -/
def bZeroSpComponentι (r : BZeroSpRay) : BZeroSpComponentSubscheme r ⟶ BZeroSparseResolved :=
  (bZeroSpGlobalComponentIdeal r).subschemeι

instance bZeroSpComponentι_isClosedImmersion (r : BZeroSpRay) :
    IsClosedImmersion (bZeroSpComponentι r) := by
  unfold bZeroSpComponentι; infer_instance

/-- The kernel of the closed immersion is the global component ideal. -/
theorem bZeroSpComponentι_ker (r : BZeroSpRay) :
    (bZeroSpComponentι r).ker = bZeroSpGlobalComponentIdeal r :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- **Canonical chart pullback isomorphism**: the preimage of the component subscheme in chart `c`
is `Spec (U_c ⧸ (bZeroSpComponentEq c r))`. -/
def bZeroSpComponentChartIso (r : BZeroSpRay) (c : BZeroSpChart) :
    pullback (bZeroSpι c) (bZeroSpComponentι r) ≅
      Spec (CommRingCat.of (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpComponentEq c r})) :=
  ((bZeroSpGlobalComponentIdeal r).comapIso (bZeroSpι c)).symm ≪≫
    specIdealSheafSubschemeIso _ _ (bZeroSpGlobalComponentIdeal_chart r c)

/-- **SG2, precise chart restriction of the immersion**: under the canonical isomorphism, the
pulled-back closed immersion is the quotient map `U_c ⧸ (bZeroSpComponentEq c r) ← U_c`. -/
@[reassoc]
theorem bZeroSpComponentChartIso_hom_comp (r : BZeroSpRay) (c : BZeroSpChart) :
    (bZeroSpComponentChartIso r c).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSpComponentEq c r}))) =
      pullback.fst (bZeroSpι c) (bZeroSpComponentι r) := by
  erw [bZeroSpComponentChartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    specIdealSheafSubschemeIso_hom_comp]
  exact Scheme.IdealSheafData.comapIso_inv_subschemeι _ _

/-- The chart pieces of the component subscheme (open immersions). -/
def bZeroSpComponentChartι (r : BZeroSpRay) (c : BZeroSpChart) :
    Spec (CommRingCat.of (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpComponentEq c r})) ⟶
      BZeroSpComponentSubscheme r :=
  (bZeroSpComponentChartIso r c).inv ≫ pullback.snd _ _

instance (r : BZeroSpRay) (c : BZeroSpChart) : IsOpenImmersion (bZeroSpComponentChartι r c) := by
  unfold bZeroSpComponentChartι; infer_instance

/-- The chart pieces are compatible with the chart embeddings. -/
@[reassoc]
theorem bZeroSpComponentChartι_comp (r : BZeroSpRay) (c : BZeroSpChart) :
    bZeroSpComponentChartι r c ≫ bZeroSpComponentι r =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSpComponentEq c r}))) ≫
        bZeroSpι c := by
  rw [bZeroSpComponentChartι, Category.assoc, ← pullback.condition, ← Category.assoc,
    ← bZeroSpComponentChartIso_hom_comp, Iso.inv_hom_id_assoc]

/-- The chart pieces cover every point of the component subscheme. -/
theorem bZeroSpComponentSubscheme_cover (r : BZeroSpRay) (z : BZeroSpComponentSubscheme r) :
    ∃ c y, bZeroSpComponentChartι r c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroSp_chart_cover (bZeroSpComponentι r z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨c, (bZeroSpComponentChartIso r c).hom w, ?_⟩
  change (pullback.snd (bZeroSpι c) (bZeroSpComponentι r))
    ((bZeroSpComponentChartIso r c).inv ((bZeroSpComponentChartIso r c).hom w)) = z
  rw [← Scheme.Hom.comp_apply (bZeroSpComponentChartIso r c).hom (bZeroSpComponentChartIso r c).inv,
    Iso.hom_inv_id]
  exact hw

/-- On a chart where the ray is absent, the preimage of the component subscheme is empty. -/
theorem bZeroSpComponentChart_absent_isEmpty (r : BZeroSpRay) (c : BZeroSpChart)
    (hr : r ∉ bZeroSpLabels c) :
    IsEmpty (pullback (bZeroSpι c) (bZeroSpComponentι r) : Scheme) := by
  have hq : Subsingleton (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpComponentEq c r}) := by
    rw [bZeroSpComponentEq_notMem c r hr, Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  refine ⟨fun x => ?_⟩
  let p : PrimeSpectrum (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpComponentEq c r}) :=
    (bZeroSpComponentChartIso r c).hom x
  exact p.2.ne_top (Subsingleton.elim _ _)

end
end E11Paper1.Chart4
