module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionBlowup
public import E11Paper1.ReesTwoGeneratorProj

@[expose] public section

/-!
# R-REES-GEOMETRIC-IDENTIFICATION, part 2 (RG1 + RG2): the genuine Rees blow-up of `(w, s)`

`S = BZeroThirdSlopeSubstRing` (the ACTUAL raw presentation of the third-slope quadratic chart),
`w = bZeroSubstW`, `s = bZeroSubstS`, `I = (w, s)`.

* RG1: `BZeroReesBlowup = Proj (⊕ₙ Iⁿ)` is mathlib's actual `Proj` of mathlib's actual
  `reesAlgebra I` with its canonical grading `reesGrade I`; `bZeroReesBlowupMap` is the canonical
  map to `Spec S`; `bZeroRees_chart_cover` shows that the degree-one standard opens of `wT` and
  `sT` cover every point (exceptional locus included).
* RG2: `bZeroReesEquivW : A_(wT) ≃+* R_w` and `bZeroReesEquivS : A_(sT) ≃+* R_s`, factoring
  through the fixed affine blow-up algebras `S[s/w]`, `S[w/s]` and the previously proved
  `bZeroResBlowupEquivW/S`.  They carry `A₀ = S` to the fixed chart maps `bZeroResFromSubst`
  (`bZeroReesEquivW_algebraMap`, `bZeroReesEquivS_algebraMap`), `sT/wT ↦ r`, `wT/sT ↦ v`, and the
  scheme-level charts commute with the fixed chart morphisms to `Spec S` (`bZeroReesChartW_over`,
  `bZeroReesChartS_over`, including the signs `w = -v² x₃`, `s = -v x₃` of the `s` chart, which are
  part of `bZeroResFromSubst .s`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## RG1: the Rees algebra, its `Proj`, the map to `Spec S`, the two-chart cover -/

/-- The ideal `I = (w, s)` of the actual third-slope chart presentation `S`. -/
abbrev bZeroReesIdeal : Ideal BZeroThirdSlopeSubstRing := Ideal.span {bZeroSubstW, bZeroSubstS}

theorem bZeroReesW_mem : bZeroSubstW ∈ bZeroReesIdeal := Ideal.subset_span (Set.mem_insert _ _)

theorem bZeroReesS_mem : bZeroSubstS ∈ bZeroReesIdeal :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem bZeroReesIdeal_eq_ws : bZeroReesIdeal = Ideal.span {bZeroSubstW, bZeroSubstS} := rfl

theorem bZeroReesIdeal_eq_sw : bZeroReesIdeal = Ideal.span {bZeroSubstS, bZeroSubstW} := by
  rw [bZeroReesIdeal, Set.pair_comm]

/-- The canonical grading of the genuine Rees algebra `⊕ₙ Iⁿ Tⁿ ⊆ S[T]`. -/
abbrev BZeroReesGrade : ℕ → Submodule BZeroThirdSlopeSubstRing (reesAlgebra bZeroReesIdeal) :=
  reesGrade bZeroReesIdeal

/-- **The genuine blow-up** `Proj (⊕ₙ Iⁿ)` (mathlib's `Proj`). -/
abbrev BZeroReesBlowup : Scheme := ReesBlowup bZeroReesIdeal

/-- **The canonical map** `Proj (Rees I) → Spec S`. -/
abbrev bZeroReesBlowupMap : BZeroReesBlowup ⟶ Spec (CommRingCat.of BZeroThirdSlopeSubstRing) :=
  reesBlowupMap bZeroReesIdeal

abbrev bZeroReesWT : reesAlgebra bZeroReesIdeal := reesT bZeroSubstW bZeroReesW_mem
abbrev bZeroReesST : reesAlgebra bZeroReesIdeal := reesT bZeroSubstS bZeroReesS_mem

/-- The degree-zero homogeneous localizations at `wT`, `sT` and `wT·sT`. -/
abbrev BZeroReesAwayW := Away BZeroReesGrade bZeroReesWT
abbrev BZeroReesAwayS := Away BZeroReesGrade bZeroReesST
abbrev BZeroReesAwayWS := Away BZeroReesGrade (bZeroReesWT * bZeroReesST)

/-- The two degree-one standard open immersions. -/
abbrev bZeroReesAwayιW : Spec (CommRingCat.of BZeroReesAwayW) ⟶ BZeroReesBlowup :=
  reesAwayι bZeroSubstW bZeroReesW_mem
abbrev bZeroReesAwayιS : Spec (CommRingCat.of BZeroReesAwayS) ⟶ BZeroReesBlowup :=
  reesAwayι bZeroSubstS bZeroReesS_mem

/-- **RG1 cover**: `D₊(wT) ∪ D₊(sT)` is ALL of `Proj` (exceptional locus included). -/
theorem bZeroRees_basicOpen_cover (x : BZeroReesBlowup) :
    x ∈ Proj.basicOpen BZeroReesGrade bZeroReesWT ∨ x ∈ Proj.basicOpen BZeroReesGrade bZeroReesST :=
  rees_basicOpen_cover bZeroReesIdeal_eq_ws bZeroReesW_mem bZeroReesS_mem x

theorem bZeroRees_chart_cover (x : BZeroReesBlowup) :
    (∃ y, bZeroReesAwayιW y = x) ∨ (∃ y, bZeroReesAwayιS y = x) :=
  rees_chart_cover bZeroReesIdeal_eq_ws bZeroReesW_mem bZeroReesS_mem x

theorem bZeroRees_algebraMap_zero (r : BZeroThirdSlopeSubstRing) :
    algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0) r = reesC r := by
  apply Subtype.ext; apply Subtype.ext
  change Polynomial.C r = Polynomial.monomial 0 r
  exact Eq.symm (Polynomial.monomial_zero_left (a := r))

/-! ## RG2: the chart rings are the fixed affine blow-up algebras and the fixed chart rings -/

theorem bZeroBlowupAlgebraW_iff (y : Localization.Away bZeroSubstW) :
    y ∈ reesChartAlgebra bZeroSubstW bZeroSubstS ↔ y ∈ bZeroBlowupAlgebraW := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (Or.inr rfl)
    | algebraMap r => exact Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨r, rfl⟩ | hx
      · exact Subalgebra.algebraMap_mem _ r
      · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin rfl
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply ℂ BZeroThirdSlopeSubstRing]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

theorem bZeroBlowupAlgebraS_iff (y : Localization.Away bZeroSubstS) :
    y ∈ reesChartAlgebra bZeroSubstS bZeroSubstW ↔ y ∈ bZeroBlowupAlgebraS := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (Or.inr rfl)
    | algebraMap r => exact Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨r, rfl⟩ | hx
      · exact Subalgebra.algebraMap_mem _ r
      · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin rfl
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply ℂ BZeroThirdSlopeSubstRing]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb

/-- The canonical chart map `A_(wT) → S[1/w]`, landing in the fixed `S[s/w]`. -/
def bZeroReesChartHomW : BZeroReesAwayW →+* bZeroBlowupAlgebraW :=
  (reesChartHom bZeroSubstW bZeroReesW_mem).codRestrict bZeroBlowupAlgebraW (fun x =>
    (bZeroBlowupAlgebraW_iff _).1 ((reesChartHom_mem_range_iff bZeroReesIdeal_eq_ws
      bZeroReesW_mem bZeroReesS_mem _).1 ⟨x, rfl⟩))

def bZeroReesChartHomS : BZeroReesAwayS →+* bZeroBlowupAlgebraS :=
  (reesChartHom bZeroSubstS bZeroReesS_mem).codRestrict bZeroBlowupAlgebraS (fun x =>
    (bZeroBlowupAlgebraS_iff _).1 ((reesChartHom_mem_range_iff bZeroReesIdeal_eq_sw
      bZeroReesS_mem bZeroReesW_mem _).1 ⟨x, rfl⟩))

theorem bZeroReesChartHomW_bijective : Function.Bijective bZeroReesChartHomW := by
  refine ⟨fun x y h => reesChartHom_injective _ _ (congrArg Subtype.val h), fun y => ?_⟩
  obtain ⟨x, hx⟩ := (reesChartHom_mem_range_iff bZeroReesIdeal_eq_ws bZeroReesW_mem
    bZeroReesS_mem _).2 ((bZeroBlowupAlgebraW_iff _).2 y.2)
  exact ⟨x, Subtype.ext hx⟩

theorem bZeroReesChartHomS_bijective : Function.Bijective bZeroReesChartHomS := by
  refine ⟨fun x y h => reesChartHom_injective _ _ (congrArg Subtype.val h), fun y => ?_⟩
  obtain ⟨x, hx⟩ := (reesChartHom_mem_range_iff bZeroReesIdeal_eq_sw bZeroReesS_mem
    bZeroReesW_mem _).2 ((bZeroBlowupAlgebraS_iff _).2 y.2)
  exact ⟨x, Subtype.ext hx⟩

/-- **RG2**: the degree-zero homogeneous localization `A_(wT)` IS the fixed affine blow-up
algebra `S[s/w]`. -/
def bZeroReesAwayEquivBlowupW : BZeroReesAwayW ≃+* bZeroBlowupAlgebraW :=
  RingEquiv.ofBijective _ bZeroReesChartHomW_bijective

/-- **RG2**: `A_(sT) ≃ S[w/s]`. -/
def bZeroReesAwayEquivBlowupS : BZeroReesAwayS ≃+* bZeroBlowupAlgebraS :=
  RingEquiv.ofBijective _ bZeroReesChartHomS_bijective

/-- The identification with `S[s/w]` preserves the fixed `S`-algebra structure. -/
theorem bZeroReesAwayEquivBlowupW_base (c : BZeroThirdSlopeSubstRing) :
    (bZeroReesAwayEquivBlowupW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) (reesC (I := bZeroReesIdeal) c)) :
      Localization.Away bZeroSubstW) = algebraMap _ _ c :=
  reesChartHom_reesC _ _ c

/-- The identification with `S[w/s]` preserves the fixed `S`-algebra structure. -/
theorem bZeroReesAwayEquivBlowupS_base (c : BZeroThirdSlopeSubstRing) :
    (bZeroReesAwayEquivBlowupS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) c)) :
      Localization.Away bZeroSubstS) = algebraMap _ _ c :=
  reesChartHom_reesC _ _ c

/-- **RG2**: `A_(wT) ≃ R_w = BZeroResChartRing .w`, via `bZeroResBlowupEquivW`. -/
def bZeroReesEquivW : BZeroReesAwayW ≃+* BZeroResChartRing .w :=
  bZeroReesAwayEquivBlowupW.trans bZeroResBlowupEquivW.symm.toRingEquiv

/-- **RG2**: `A_(sT) ≃ R_s = BZeroResChartRing .s`, via `bZeroResBlowupEquivS`. -/
def bZeroReesEquivS : BZeroReesAwayS ≃+* BZeroResChartRing .s :=
  bZeroReesAwayEquivBlowupS.trans bZeroResBlowupEquivS.symm.toRingEquiv

/-- The underlying ring maps of the chart identifications (and their inverses). -/
def bZeroReesHomW : BZeroReesAwayW →+* BZeroResChartRing .w := bZeroReesEquivW.toRingHom
def bZeroReesInvW : BZeroResChartRing .w →+* BZeroReesAwayW := bZeroReesEquivW.symm.toRingHom
def bZeroReesHomS : BZeroReesAwayS →+* BZeroResChartRing .s := bZeroReesEquivS.toRingHom
def bZeroReesInvS : BZeroResChartRing .s →+* BZeroReesAwayS := bZeroReesEquivS.symm.toRingHom

theorem bZeroReesHomW_apply (x : BZeroReesAwayW) : bZeroReesHomW x = bZeroReesEquivW x := rfl
theorem bZeroReesInvW_apply (y : BZeroResChartRing .w) :
    bZeroReesInvW y = bZeroReesEquivW.symm y := rfl
theorem bZeroReesHomS_apply (x : BZeroReesAwayS) : bZeroReesHomS x = bZeroReesEquivS x := rfl
theorem bZeroReesInvS_apply (y : BZeroResChartRing .s) :
    bZeroReesInvS y = bZeroReesEquivS.symm y := rfl

theorem bZeroReesHomW_comp_inv : bZeroReesHomW.comp bZeroReesInvW = RingHom.id _ :=
  RingHom.ext fun y => by
    rw [RingHom.comp_apply, bZeroReesInvW_apply, bZeroReesHomW_apply, RingEquiv.apply_symm_apply]
    rfl
theorem bZeroReesInvW_comp_hom : bZeroReesInvW.comp bZeroReesHomW = RingHom.id _ :=
  RingHom.ext fun y => by
    rw [RingHom.comp_apply, bZeroReesInvW_apply, bZeroReesHomW_apply, RingEquiv.symm_apply_apply]
    rfl
theorem bZeroReesHomS_comp_inv : bZeroReesHomS.comp bZeroReesInvS = RingHom.id _ :=
  RingHom.ext fun y => by
    rw [RingHom.comp_apply, bZeroReesInvS_apply, bZeroReesHomS_apply, RingEquiv.apply_symm_apply]
    rfl
theorem bZeroReesInvS_comp_hom : bZeroReesInvS.comp bZeroReesHomS = RingHom.id _ :=
  RingHom.ext fun y => by
    rw [RingHom.comp_apply, bZeroReesInvS_apply, bZeroReesHomS_apply, RingEquiv.symm_apply_apply]
    rfl

/-- `Spec` of a pair of mutually inverse ring maps. -/
theorem spec_map_comp_eq_id {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : B →+* A)
    (h : f.comp g = RingHom.id B) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) = 𝟙 _ := by
  rw [spec_map_comp_ofHom, h]
  exact Spec.map_id _

theorem isIso_spec_of_inverse {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : B →+* A)
    (h₁ : f.comp g = RingHom.id B) (h₂ : g.comp f = RingHom.id A) :
    IsIso (Spec.map (CommRingCat.ofHom f)) :=
  ⟨⟨Spec.map (CommRingCat.ofHom g), spec_map_comp_eq_id f g h₁, spec_map_comp_eq_id g f h₂⟩⟩

theorem bZeroReesEquivW_eq_iff (x : BZeroReesAwayW) (y : BZeroResChartRing .w) :
    bZeroReesEquivW x = y ↔ reesChartHom bZeroSubstW bZeroReesW_mem x = bZeroResToBlowupW y := by
  constructor
  · rintro rfl
    change _ = ((bZeroResBlowupEquivW (bZeroResBlowupEquivW.symm _) : bZeroBlowupAlgebraW) :
      Localization.Away bZeroSubstW)
    rw [AlgEquiv.apply_symm_apply]; rfl
  · intro h
    apply bZeroResBlowupEquivW.injective
    apply Subtype.ext
    change ((bZeroResBlowupEquivW (bZeroResBlowupEquivW.symm _) : bZeroBlowupAlgebraW) :
      Localization.Away bZeroSubstW) = bZeroResToBlowupW y
    rw [AlgEquiv.apply_symm_apply]; exact h

theorem bZeroReesEquivS_eq_iff (x : BZeroReesAwayS) (y : BZeroResChartRing .s) :
    bZeroReesEquivS x = y ↔ reesChartHom bZeroSubstS bZeroReesS_mem x = bZeroResToBlowupS y := by
  constructor
  · rintro rfl
    change _ = ((bZeroResBlowupEquivS (bZeroResBlowupEquivS.symm _) : bZeroBlowupAlgebraS) :
      Localization.Away bZeroSubstS)
    rw [AlgEquiv.apply_symm_apply]; rfl
  · intro h
    apply bZeroResBlowupEquivS.injective
    apply Subtype.ext
    change ((bZeroResBlowupEquivS (bZeroResBlowupEquivS.symm _) : bZeroBlowupAlgebraS) :
      Localization.Away bZeroSubstS) = bZeroResToBlowupS y
    rw [AlgEquiv.apply_symm_apply]; exact h

/-- **Exact base-ring compatibility, `w` chart**: `A₀ = S` goes to the fixed chart map. -/
theorem bZeroReesEquivW_reesC (c : BZeroThirdSlopeSubstRing) :
    bZeroReesEquivW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) (reesC (I := bZeroReesIdeal) c)) = bZeroResFromSubst .w c := by
  rw [bZeroReesEquivW_eq_iff, reesChartHom_reesC, ← AlgHom.comp_apply, bZeroResToBlowupW_comp]
  rfl

/-- **Exact base-ring compatibility, `s` chart**. -/
theorem bZeroReesEquivS_reesC (c : BZeroThirdSlopeSubstRing) :
    bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) c)) = bZeroResFromSubst .s c := by
  rw [bZeroReesEquivS_eq_iff, reesChartHom_reesC, ← AlgHom.comp_apply, bZeroResToBlowupS_comp]
  rfl

theorem bZeroReesEquivW_algebraMap (c : BZeroReesGrade 0) :
    bZeroReesEquivW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) c) =
      bZeroResFromSubst .w ((((c : reesAlgebra bZeroReesIdeal)) : Polynomial _).coeff 0) := by
  conv_lhs => rw [reesGrade_zero_eq c]
  exact bZeroReesEquivW_reesC _

theorem bZeroReesEquivS_algebraMap (c : BZeroReesGrade 0) :
    bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) c) =
      bZeroResFromSubst .s ((((c : reesAlgebra bZeroReesIdeal)) : Polynomial _).coeff 0) := by
  conv_lhs => rw [reesGrade_zero_eq c]
  exact bZeroReesEquivS_reesC _

/-- The fixed `S`-algebra structures are preserved: `S → A₀ → A_(wT) ≃ R_w` is `bZeroResFromSubst`. -/
theorem bZeroReesEquivW_comp_base :
    (bZeroReesHomW.comp ((fromZeroRingHom BZeroReesGrade _).comp
      (algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0)))) =
      (bZeroResFromSubst .w).toRingHom := by
  ext r
  · simp only [RingHom.comp_apply]
    rw [bZeroRees_algebraMap_zero]
    exact bZeroReesEquivW_reesC _
  · simp only [RingHom.comp_apply]
    rw [bZeroRees_algebraMap_zero]
    exact bZeroReesEquivW_reesC _

theorem bZeroReesEquivS_comp_base :
    (bZeroReesHomS.comp ((fromZeroRingHom BZeroReesGrade _).comp
      (algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0)))) =
      (bZeroResFromSubst .s).toRingHom := by
  ext r
  · simp only [RingHom.comp_apply]
    rw [bZeroRees_algebraMap_zero]
    exact bZeroReesEquivS_reesC _
  · simp only [RingHom.comp_apply]
    rw [bZeroRees_algebraMap_zero]
    exact bZeroReesEquivS_reesC _

/-- The ratio `sT/wT ∈ A_(wT)` goes to the slope coordinate `r` of the `w` chart. -/
theorem bZeroReesEquivW_ratio :
    bZeroReesEquivW (reesRatio bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem) = resX 3 := by
  rw [bZeroReesEquivW_eq_iff, reesChartHom_ratio, bZeroResToBlowupW_X]
  rfl

/-- The ratio `wT/sT ∈ A_(sT)` goes to the slope coordinate `v` of the `s` chart. -/
theorem bZeroReesEquivS_ratio :
    bZeroReesEquivS (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem) = resX 3 := by
  rw [bZeroReesEquivS_eq_iff, reesChartHom_ratio, bZeroResToBlowupS_X]
  rfl

/-! ## RG2 at scheme level -/

instance bZeroReesEquivW_isIso : IsIso (Spec.map (CommRingCat.ofHom bZeroReesHomW)) :=
  isIso_spec_of_inverse _ _ bZeroReesHomW_comp_inv bZeroReesInvW_comp_hom

instance bZeroReesEquivS_isIso : IsIso (Spec.map (CommRingCat.ofHom bZeroReesHomS)) :=
  isIso_spec_of_inverse _ _ bZeroReesHomS_comp_inv bZeroReesInvS_comp_hom

/-- The scheme isomorphism `Spec R_w ≅ Spec A_(wT)`. -/
def bZeroReesChartIsoW : BZeroResChartScheme .w ≅ Spec (CommRingCat.of BZeroReesAwayW) :=
  asIso (Spec.map (CommRingCat.ofHom bZeroReesHomW))

/-- The scheme isomorphism `Spec R_s ≅ Spec A_(sT)`. -/
def bZeroReesChartIsoS : BZeroResChartScheme .s ≅ Spec (CommRingCat.of BZeroReesAwayS) :=
  asIso (Spec.map (CommRingCat.ofHom bZeroReesHomS))

/-- The fixed `w` chart, embedded in `Proj` through `D₊(wT)`. -/
def bZeroReesChartW : BZeroResChartScheme .w ⟶ BZeroReesBlowup :=
  Spec.map (CommRingCat.ofHom bZeroReesHomW) ≫ bZeroReesAwayιW

/-- The fixed `s` chart, embedded in `Proj` through `D₊(sT)`. -/
def bZeroReesChartS : BZeroResChartScheme .s ⟶ BZeroReesBlowup :=
  Spec.map (CommRingCat.ofHom bZeroReesHomS) ≫ bZeroReesAwayιS

instance : IsOpenImmersion bZeroReesChartW := by unfold bZeroReesChartW; infer_instance
instance : IsOpenImmersion bZeroReesChartS := by unfold bZeroReesChartS; infer_instance

theorem bZeroReesAwayι_over (x : BZeroThirdSlopeSubstRing) (hx : x ∈ bZeroReesIdeal) :
    reesAwayι x hx ≫ bZeroReesBlowupMap =
      Spec.map (CommRingCat.ofHom ((fromZeroRingHom BZeroReesGrade _).comp
        (algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0)))) := by
  rw [bZeroReesBlowupMap, reesBlowupMap, reesAwayι, Proj.awayι_toSpecZero_assoc,
    spec_map_comp_ofHom]

/-- **RG2 commutation, `w` chart**: `Spec R_w ≅ Spec A_(wT) → Proj → Spec S` is the fixed chart
morphism `Spec (bZeroResFromSubst .w)`. -/
theorem bZeroReesChartW_over :
    bZeroReesChartW ≫ bZeroReesBlowupMap =
      Spec.map (CommRingCat.ofHom (bZeroResFromSubst .w).toRingHom) := by
  rw [bZeroReesChartW, Category.assoc, bZeroReesAwayι_over, spec_map_comp_ofHom,
    bZeroReesEquivW_comp_base]

/-- **RG2 commutation, `s` chart** (with the signs `w = -v²x₃`, `s = -v x₃` of the fixed map). -/
theorem bZeroReesChartS_over :
    bZeroReesChartS ≫ bZeroReesBlowupMap =
      Spec.map (CommRingCat.ofHom (bZeroResFromSubst .s).toRingHom) := by
  rw [bZeroReesChartS, Category.assoc, bZeroReesAwayι_over, spec_map_comp_ofHom,
    bZeroReesEquivS_comp_base]

/-- The `s`-chart signs, read through the identification: `w ↦ -(v² x₃)`, `s ↦ -(v x₃)`. -/
theorem bZeroReesEquivS_signs :
    bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) bZeroSubstW)) =
      -(resX 3 ^ 2 * resX 2) ∧
    bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) bZeroSubstS)) =
      -(resX 3 * resX 2) := by
  rw [bZeroReesEquivS_reesC, bZeroReesEquivS_reesC]
  exact ⟨fsS2, fsS4⟩

theorem bZeroReesEquivW_coords :
    bZeroReesEquivW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) (reesC (I := bZeroReesIdeal) bZeroSubstW)) = resX 2 ∧
    bZeroReesEquivW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) (reesC (I := bZeroReesIdeal) bZeroSubstS)) =
      resX 2 * resX 3 := by
  rw [bZeroReesEquivW_reesC, bZeroReesEquivW_reesC]
  exact ⟨fsW2, fsW4⟩

end
end E11Paper1.Chart4
