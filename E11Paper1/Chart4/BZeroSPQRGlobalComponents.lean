module

public import E11Paper1.Chart4.BZeroQRGlobalComponents
public import E11Paper1.Chart4.BZeroSpGlobalComponentGate

@[expose] public section

/-! The TEN individual component ideal sheaves and their closed subschemes
on the SAME existing fifteen-chart SPQR family. Descent proceeds on the
actual QR, PQR and SPQR gluings, including every absent label with unit ideal.
No identification with integral normalization/refinement is asserted. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

def bZeroPQRQRGlobalComponentIdeal : BZeroSSComponent →
    BZeroResolvedQRFamily.IdealSheafData
  | .Da => bZeroQRGlobalComponentIdeal .vStrict
  | .Dc => bZeroQRGlobalComponentIdeal .rStrict
  | .Eac => bZeroQRGlobalComponentIdeal .exceptional
  | _ => ⊤

theorem bZeroPQRQRGlobalComponentIdeal_chart (r : BZeroSSComponent) (c : BZeroQRChart) :
    (bZeroPQRQRGlobalComponentIdeal r).comap (bZeroQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroPQRQREq c r}) := by
  cases r <;> simp only [bZeroPQRQRGlobalComponentIdeal, bZeroPQRQREq,
    bZeroQRGlobalComponentIdeal_chart, Scheme.IdealSheafData.comap_top,
    Ideal.span_singleton_one, specIdealSheafOfIdeal_top]

private theorem spQR_span_map_singleton {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) : (Ideal.span {a}).map f = Ideal.span {f a} :=
  (Ideal.map_span f {a}).trans (congrArg Ideal.span Set.image_singleton)

private theorem spQR_map_eq_symm {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) {I : Ideal A} {J : Ideal B}
    (h : I.map e.toRingHom = J) : I = J.map e.symm.toRingHom := by
  have hh := congrArg (Ideal.map e.symm.toRingHom) h
  have hinv : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
    RingHom.ext fun a => e.symm_apply_apply a
  rw [Ideal.map_map, hinv, Ideal.map_id] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem bZeroPQRGlobalComponentIdeal_overlap (r : BZeroSSComponent) :
    (bZeroSSGlobalComponentIdeal r).comap bZeroPRPreimageP.ι =
      (bZeroPQRQRGlobalComponentIdeal r).comap bZeroPQRGlueToQR := by
  let C := twoOpenCover bZeroPRPreimageP bZeroPRjP1 bZeroPRjP4
    bZeroPRjP1_sub bZeroPRjP4_sub bZeroPRPreimageP_cover
  apply idealSheaf_eq_of_comap_openCover C
    (fun c => by cases c <;> exact inferInstanceAs (IsAffine (Spec _)))
  intro c
  cases c
  · have hf : opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub ≫
        bZeroPQRGlueToQR = Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫
          bZeroPRjRs ≫ bZeroResolvedQRInclR := by
      change opensLift _ _ _ ≫ (bZeroPRToR ≫ _ ≫ _) = _
      simp only [bZeroPRToR_4_assoc, opensLift_ι_assoc]
    change ((bZeroSSGlobalComponentIdeal r).comap bZeroPRPreimageP.ι).comap
        (opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub) =
      ((bZeroPQRQRGlobalComponentIdeal r).comap bZeroPQRGlueToQR).comap
        (opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub)
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      opensLift_ι, hf, bZeroPRjP4, bZeroPRjRs]
    simp only [Category.assoc]
    change (bZeroSSGlobalComponentIdeal r).comap (Spec.map _ ≫ bZeroSSι .u4) =
      (bZeroPQRQRGlobalComponentIdeal r).comap
        (Spec.map _ ≫ Spec.map _ ≫ bZeroQRChartι (some .s))
    rw [Scheme.IdealSheafData.comap_comp, bZeroSSGlobalComponentIdeal_chart,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      bZeroPQRQRGlobalComponentIdeal_chart,
      specIdealSheafOfIdeal_comap_specMap_any]
    erw [← Scheme.IdealSheafData.comap_comp, spec_map_comp_ofHom,
      specIdealSheafOfIdeal_comap_specMap_any]
    apply congrArg specIdealSheafOfIdeal
    let f := algebraMap (BZeroSSChartRing .u4) PRU4
    let g := algebraMap (BZeroResChartRing .s) PRRs
    let e := bZeroPRE4
    let x := bZeroSSComponentEq .u4 r
    let y := bZeroPQRQREq (some .s) r
    change (Ideal.span {x}).map f = (Ideal.span {y}).map (e.symm.toRingHom.comp g)
    have h : (Ideal.span {f x}).map e.toRingHom = Ideal.span {g y} :=
      bZeroPQR_PRs_componentIdeals r
    exact (spQR_span_map_singleton f x).trans ((spQR_map_eq_symm e h).trans
      ((congrArg (Ideal.map e.symm.toRingHom) (spQR_span_map_singleton g y)).symm.trans
        (Ideal.map_map g e.symm.toRingHom)))
  · have hf : opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub ≫
        bZeroPQRGlueToQR = Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
          bZeroPRjRw ≫ bZeroResolvedQRInclR := by
      change opensLift _ _ _ ≫ (bZeroPRToR ≫ _ ≫ _) = _
      simp only [bZeroPRToR_1_assoc, opensLift_ι_assoc]
    change ((bZeroSSGlobalComponentIdeal r).comap bZeroPRPreimageP.ι).comap
        (opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub) =
      ((bZeroPQRQRGlobalComponentIdeal r).comap bZeroPQRGlueToQR).comap
        (opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub)
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      opensLift_ι, hf, bZeroPRjP1, bZeroPRjRw]
    simp only [Category.assoc]
    change (bZeroSSGlobalComponentIdeal r).comap (Spec.map _ ≫ bZeroSSι .u1) =
      (bZeroPQRQRGlobalComponentIdeal r).comap
        (Spec.map _ ≫ Spec.map _ ≫ bZeroQRChartι (some .w))
    rw [Scheme.IdealSheafData.comap_comp, bZeroSSGlobalComponentIdeal_chart,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      bZeroPQRQRGlobalComponentIdeal_chart,
      specIdealSheafOfIdeal_comap_specMap_any]
    erw [← Scheme.IdealSheafData.comap_comp, spec_map_comp_ofHom,
      specIdealSheafOfIdeal_comap_specMap_any]
    apply congrArg specIdealSheafOfIdeal
    let f := algebraMap (BZeroSSChartRing .u1) PRU1
    let g := algebraMap (BZeroResChartRing .w) PRRw
    let e := bZeroPRE1
    let x := bZeroSSComponentEq .u1 r
    let y := bZeroPQRQREq (some .w) r
    change (Ideal.span {x}).map f = (Ideal.span {y}).map (e.symm.toRingHom.comp g)
    have h : (Ideal.span {f x}).map e.toRingHom = Ideal.span {g y} :=
      bZeroPQR_PRw_componentIdeals r
    exact (spQR_span_map_singleton f x).trans ((spQR_map_eq_symm e h).trans
      ((congrArg (Ideal.map e.symm.toRingHom) (spQR_span_map_singleton g y)).symm.trans
        (Ideal.map_map g e.symm.toRingHom)))

set_option backward.isDefEq.respectTransparency false in
theorem bZeroPQR_span_quasiCompact (b : Bool) :
    QuasiCompact ((spanGlueData bZeroPRPreimageP.ι bZeroPQRGlueToQR).ι b) := by
  haveI := bZeroResolvedPQRFamily_locallyNoetherian
  infer_instance

def bZeroPQRGlobalComponentIdeal (r : BZeroSSComponent) :
    BZeroResolvedPQRFamily.IdealSheafData :=
  spanComponentIdeal bZeroPRPreimageP.ι bZeroPQRGlueToQR
    (bZeroSSGlobalComponentIdeal r) (bZeroPQRQRGlobalComponentIdeal r)

theorem bZeroPQRGlobalComponentIdeal_P (r : BZeroSSComponent) :
    (bZeroPQRGlobalComponentIdeal r).comap bZeroResolvedPQRInclP =
      bZeroSSGlobalComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroPQRGlobalComponentIdeal_overlap r)
    bZeroPQR_span_quasiCompact false

theorem bZeroPQRGlobalComponentIdeal_QR (r : BZeroSSComponent) :
    (bZeroPQRGlobalComponentIdeal r).comap bZeroResolvedPQRInclQR =
      bZeroPQRQRGlobalComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroPQRGlobalComponentIdeal_overlap r)
    bZeroPQR_span_quasiCompact true

theorem bZeroPQRGlobalComponentIdeal_chart (r : BZeroSSComponent) (c : BZeroPQRChart) :
    (bZeroPQRGlobalComponentIdeal r).comap (bZeroPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroPQRCommonEq c r}) := by
  cases c with
  | inl c =>
    change (bZeroPQRGlobalComponentIdeal r).comap (bZeroSSι c ≫ bZeroResolvedPQRInclP) = _
    rw [Scheme.IdealSheafData.comap_comp, bZeroPQRGlobalComponentIdeal_P,
      bZeroSSGlobalComponentIdeal_chart]
    rfl
  | inr c =>
    change (bZeroPQRGlobalComponentIdeal r).comap (bZeroQRChartι c ≫ bZeroResolvedPQRInclQR) = _
    rw [Scheme.IdealSheafData.comap_comp, bZeroPQRGlobalComponentIdeal_QR,
      bZeroPQRQRGlobalComponentIdeal_chart]
    rfl

def bZeroSPQRPQRGlobalComponentIdeal (r : BZeroSpRay) :
    BZeroResolvedPQRFamily.IdealSheafData :=
  match bZeroSPRayLabel r with
  | some a => bZeroPQRGlobalComponentIdeal a
  | none => ⊤

theorem bZeroSPQRPQRGlobalComponentIdeal_chart (r : BZeroSpRay) (c : BZeroPQRChart) :
    (bZeroSPQRPQRGlobalComponentIdeal r).comap (bZeroPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRPQREq c r}) := by
  cases hr : bZeroSPRayLabel r <;>
    simp only [bZeroSPQRPQRGlobalComponentIdeal, bZeroSPQRPQREq, hr,
      bZeroPQRGlobalComponentIdeal_chart, Scheme.IdealSheafData.comap_top,
      Ideal.span_singleton_one, specIdealSheafOfIdeal_top]

theorem bZeroSPQRPQRGlobalComponentIdeal_P (r : BZeroSpRay) :
    (bZeroSPQRPQRGlobalComponentIdeal r).comap bZeroResolvedPQRInclP =
      match bZeroSPRayLabel r with
      | some a => bZeroSSGlobalComponentIdeal a
      | none => ⊤ := by
  cases hr : bZeroSPRayLabel r <;>
    simp only [bZeroSPQRPQRGlobalComponentIdeal, hr, bZeroPQRGlobalComponentIdeal_P,
      Scheme.IdealSheafData.comap_top]

theorem bZeroSPQRGlobalComponentIdeal_overlap (r : BZeroSpRay) :
    (bZeroSpGlobalComponentIdeal r).comap bZeroSPPreimageS.ι =
      (bZeroSPQRPQRGlobalComponentIdeal r).comap bZeroSPQRGlueToPQR := by
  let C := pieceOpenCover bZeroSPPreimageS bZeroSPjS bZeroSPjS_sub bZeroSPPreimageS_cover
  apply idealSheaf_eq_of_comap_openCover C (fun _ => inferInstanceAs (IsAffine (Spec _)))
  intro p
  have hf : opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫
      bZeroSPQRGlueToPQR =
      Spec.map (CommRingCat.ofHom (spoE p).toAlgHom.toRingHom) ≫
        bZeroSPjP p ≫ bZeroResolvedPQRInclP := by
    erw [bZeroSPQRGlueToPQR, ← Category.assoc, ← Category.assoc, bZeroSPIso_piece]
    simp only [bZeroSPgS, Category.assoc, opensLift_ι]
  change ((bZeroSpGlobalComponentIdeal r).comap bZeroSPPreimageS.ι).comap
      (opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p)) =
    ((bZeroSPQRPQRGlobalComponentIdeal r).comap bZeroSPQRGlueToPQR).comap
      (opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p))
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    opensLift_ι, hf]
  unfold bZeroSPjS bZeroSPjP
  simp only [Category.assoc]
  change (bZeroSpGlobalComponentIdeal r).comap (Spec.map _ ≫ bZeroSpι (spoS p)) =
    (bZeroSPQRPQRGlobalComponentIdeal r).comap
      (Spec.map _ ≫ Spec.map _ ≫ bZeroPQRChartι (.inl (spoP p)))
  rw [Scheme.IdealSheafData.comap_comp, bZeroSpGlobalComponentIdeal_chart,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    bZeroSPQRPQRGlobalComponentIdeal_chart,
    specIdealSheafOfIdeal_comap_specMap_any]
  erw [← Scheme.IdealSheafData.comap_comp, spec_map_comp_ofHom,
    specIdealSheafOfIdeal_comap_specMap_any]
  apply congrArg specIdealSheafOfIdeal
  let f := algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)
  let g := algebraMap (BZeroSSChartRing (spoP p)) (SPOP p)
  let e := (spoE p).toRingEquiv
  let x := bZeroSpComponentEq (spoS p) r
  let y := bZeroSPQRPQREq (.inl (spoP p)) r
  change (Ideal.span {x}).map f = (Ideal.span {y}).map (e.toRingHom.comp g)
  have h : (Ideal.span {f x}).map e.symm.toRingHom = Ideal.span {g y} :=
    bZeroSPQR_SP_componentIdeals p r
  exact (spQR_span_map_singleton f x).trans ((spQR_map_eq_symm e.symm h).trans
    ((congrArg (Ideal.map e.toRingHom) (spQR_span_map_singleton g y)).symm.trans
      (Ideal.map_map g e.toRingHom)))

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSPQR_span_quasiCompact (b : Bool) :
    QuasiCompact ((spanGlueData bZeroSPPreimageS.ι bZeroSPQRGlueToPQR).ι b) := by
  haveI := bZeroResolvedSPQRFamily_locallyNoetherian
  infer_instance

def bZeroSPQRGlobalComponentIdeal (r : BZeroSpRay) :
    BZeroResolvedSPQRFamily.IdealSheafData :=
  spanComponentIdeal bZeroSPPreimageS.ι bZeroSPQRGlueToPQR
    (bZeroSpGlobalComponentIdeal r) (bZeroSPQRPQRGlobalComponentIdeal r)

theorem bZeroSPQRGlobalComponentIdeal_S (r : BZeroSpRay) :
    (bZeroSPQRGlobalComponentIdeal r).comap bZeroResolvedSPQRInclS =
      bZeroSpGlobalComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroSPQRGlobalComponentIdeal_overlap r)
    bZeroSPQR_span_quasiCompact false

theorem bZeroSPQRGlobalComponentIdeal_PQR (r : BZeroSpRay) :
    (bZeroSPQRGlobalComponentIdeal r).comap bZeroResolvedSPQRInclPQR =
      bZeroSPQRPQRGlobalComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroSPQRGlobalComponentIdeal_overlap r)
    bZeroSPQR_span_quasiCompact true

/-- Exact restriction on ALL fifteen actual charts, for ALL ten labels. -/
theorem bZeroSPQRGlobalComponentIdeal_chart (r : BZeroSpRay) (c : BZeroSPQRChart) :
    (bZeroSPQRGlobalComponentIdeal r).comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r}) := by
  cases c with
  | inl c =>
    erw [bZeroSPQRChartι, Scheme.IdealSheafData.comap_comp,
      bZeroSPQRGlobalComponentIdeal_S, bZeroSpGlobalComponentIdeal_chart]
    rfl
  | inr c =>
    erw [bZeroSPQRChartι, Scheme.IdealSheafData.comap_comp,
      bZeroSPQRGlobalComponentIdeal_PQR, bZeroSPQRPQRGlobalComponentIdeal_chart]
    rfl

theorem bZeroSPQRGlobalComponentIdeal_unique (r : BZeroSpRay)
    (I : BZeroResolvedSPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})) :
    I = bZeroSPQRGlobalComponentIdeal r := by
  apply idealSheaf_eq_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroSPQRGlobalComponentIdeal_chart r c).symm

/-- Reconstruction from every chart, including charts where the ideal is unit. -/
theorem bZeroSPQRGlobalComponentIdeal_descent (r : BZeroSpRay) :
    bZeroSPQRGlobalComponentIdeal r =
      ⨅ c : BZeroSPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).map (bZeroSPQRChartι c) := by
  apply le_antisymm
  · apply le_iInf
    intro c
    rw [← bZeroSPQRGlobalComponentIdeal_chart r c]
    exact Scheme.IdealSheafData.le_map_comap _ _
  · apply idealSheaf_le_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
    intro c
    change (⨅ j : BZeroSPQRChart,
      (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq j r})).map
        (bZeroSPQRChartι j)).comap (bZeroSPQRChartι c) ≤
      (bZeroSPQRGlobalComponentIdeal r).comap (bZeroSPQRChartι c)
    exact (Scheme.IdealSheafData.le_map_iff_comap_le.mp (iInf_le _ c)).trans_eq
      (bZeroSPQRGlobalComponentIdeal_chart r c).symm

/-- Compatibility on EVERY canonical chart intersection, not a selected dense open. -/
theorem bZeroSPQRGlobalComponentIdeal_pullbackCompatible
    (r : BZeroSpRay) (c d : BZeroSPQRChart) :
    (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).comap
        (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d)) =
      (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq d r})).comap
        (pullback.snd (bZeroSPQRChartι c) (bZeroSPQRChartι d)) := by
  rw [← bZeroSPQRGlobalComponentIdeal_chart r c, ← bZeroSPQRGlobalComponentIdeal_chart r d,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    pullback.condition]

theorem bZeroSPQRGlobalComponentIdeal_coneCompatible (r : BZeroSpRay)
    (c d : BZeroSPQRChart) {Z : Scheme}
    (a : Z ⟶ Spec (CommRingCat.of (BZeroSPQRChartRing c)))
    (b : Z ⟶ Spec (CommRingCat.of (BZeroSPQRChartRing d)))
    (h : a ≫ bZeroSPQRChartι c = b ≫ bZeroSPQRChartι d) :
    (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).comap a =
      (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq d r})).comap b := by
  rw [← bZeroSPQRGlobalComponentIdeal_chart r c, ← bZeroSPQRGlobalComponentIdeal_chart r d,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h]

theorem bZeroQRCommonEq_isRadical (c : BZeroQRChart) (r : BZeroResComponent) :
    (Ideal.span {bZeroQRCommonEq c r}).IsRadical := by
  cases c with
  | none =>
    cases r with
    | rStrict =>
      exact (Ideal.isRadical_iff_quotient_reduced _).mpr bZeroThirdX2Central_reduced
    | exceptional =>
      rw [bZeroQRCommonEq, Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    | vStrict =>
      rw [bZeroQRCommonEq, Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
  | some c =>
    cases c <;> cases r <;> first
      | exact bZeroRes_component_isRadical _ 2 (Or.inl rfl)
      | exact bZeroRes_component_isRadical _ 3 (Or.inr rfl)
      | erw [bZeroQRCommonEq, bZeroResComponentEq, Ideal.span_singleton_one]
        exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)

theorem bZeroPQRCommonEq_isRadical (c : BZeroPQRChart) (r : BZeroSSComponent) :
    (Ideal.span {bZeroPQRCommonEq c r}).IsRadical := by
  cases c with
  | inl c => exact bZeroSSComponent_isRadical c r
  | inr c =>
    cases r with
    | Da => exact bZeroQRCommonEq_isRadical c .vStrict
    | Dc => exact bZeroQRCommonEq_isRadical c .rStrict
    | Eac => exact bZeroQRCommonEq_isRadical c .exceptional
    | Db =>
      change (Ideal.span {(1 : BZeroQRChartRing c)}).IsRadical
      rw [Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    | Eab =>
      change (Ideal.span {(1 : BZeroQRChartRing c)}).IsRadical
      rw [Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    | Ebc =>
      change (Ideal.span {(1 : BZeroQRChartRing c)}).IsRadical
      rw [Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)

theorem bZeroSPQRCommonEq_isRadical (c : BZeroSPQRChart) (r : BZeroSpRay) :
    (Ideal.span {bZeroSPQRCommonEq c r}).IsRadical := by
  cases c with
  | inl c => exact bZeroSpComponentEq_span_isRadical c r
  | inr c =>
    cases hr : bZeroSPRayLabel r with
    | some a =>
      simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
      exact bZeroPQRCommonEq_isRadical c a
    | none =>
      simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
      erw [Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSPQRGlobalComponentIdeal_radical (r : BZeroSpRay) :
    (bZeroSPQRGlobalComponentIdeal r).radical = bZeroSPQRGlobalComponentIdeal r := by
  apply idealSheaf_eq_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  change (bZeroSPQRGlobalComponentIdeal r).radical.comap (bZeroSPQRChartι c) =
    (bZeroSPQRGlobalComponentIdeal r).comap (bZeroSPQRChartι c)
  erw [idealSheaf_radical_comap_open, bZeroSPQRGlobalComponentIdeal_chart,
    specIdealSheafOfIdeal_radical_eq _ (bZeroSPQRCommonEq_isRadical c r)]

theorem bZeroPQRCommonEq_notMem (c : BZeroPQRChart) (r : BZeroSSComponent)
    (hr : r ∉ bZeroPQRCommonLabels c) : bZeroPQRCommonEq c r = 1 := by
  cases c with
  | inl c => exact bZeroSSComponentEq_notMem c r hr
  | inr c =>
    cases c with
    | none =>
      cases r <;> simp [bZeroPQRCommonLabels, bZeroQRCommonLabels, bZeroPRComponentLabel,
        bZeroPQRCommonEq, bZeroPQRQREq, bZeroQRCommonEq] at hr ⊢ <;> rfl
    | some c =>
      cases c <;> cases r <;>
        simp [bZeroPQRCommonLabels, bZeroQRCommonLabels, bZeroResLabels,
          bZeroPRComponentLabel, bZeroPQRCommonEq, bZeroPQRQREq,
          bZeroQRCommonEq, bZeroResComponentEq] at hr ⊢ <;> rfl

theorem bZeroSPQRCommonEq_notMem (c : BZeroSPQRChart) (r : BZeroSpRay)
    (hr : r ∉ bZeroSPQRCommonLabels c) : bZeroSPQRCommonEq c r = 1 := by
  cases c with
  | inl c => exact bZeroSpComponentEq_notMem c r hr
  | inr c =>
    cases he : bZeroSPRayLabel r with
    | none => simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, he] <;> rfl
    | some a =>
      have ha : a ∉ bZeroPQRCommonLabels c := by
        intro ha
        apply hr
        change r ∈ (bZeroPQRCommonLabels c).image bZeroSPQRSSRay
        exact Finset.mem_image.mpr ⟨a, ha,
          bZeroSPRayLabel_injective (bZeroSPQRSSRay a) r a (bZeroSPQRSSRay_label a) he⟩
      simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, he]
      exact bZeroPQRCommonEq_notMem c a ha

theorem bZeroSPQRGlobalComponentIdeal_absent (r : BZeroSpRay) (c : BZeroSPQRChart)
    (hr : r ∉ bZeroSPQRCommonLabels c) :
    (bZeroSPQRGlobalComponentIdeal r).comap (bZeroSPQRChartι c) = ⊤ := by
  rw [bZeroSPQRGlobalComponentIdeal_chart, bZeroSPQRCommonEq_notMem c r hr,
    Ideal.span_singleton_one, specIdealSheafOfIdeal_top]

abbrev bZeroSPQRGlobalComponentι (r : BZeroSpRay) :
    (bZeroSPQRGlobalComponentIdeal r).subscheme ⟶ BZeroResolvedSPQRFamily :=
  (bZeroSPQRGlobalComponentIdeal r).subschemeι

theorem bZeroSPQRGlobalComponentι_isClosedImmersion (r : BZeroSpRay) :
    IsClosedImmersion (bZeroSPQRGlobalComponentι r) := inferInstance

theorem bZeroSPQRGlobalComponentι_ker (r : BZeroSpRay) :
    (bZeroSPQRGlobalComponentι r).ker = bZeroSPQRGlobalComponentIdeal r :=
  Scheme.IdealSheafData.ker_subschemeι _

def bZeroSPQRGlobalComponentChartIso (r : BZeroSpRay) (c : BZeroSPQRChart) :
    pullback (bZeroSPQRChartι c) (bZeroSPQRGlobalComponentι r) ≅
      Spec (CommRingCat.of (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRCommonEq c r})) :=
  ((bZeroSPQRGlobalComponentIdeal r).comapIso (bZeroSPQRChartι c)).symm ≪≫
    specIdealSheafSubschemeIso _ _ (bZeroSPQRGlobalComponentIdeal_chart r c)

theorem bZeroSPQRGlobalComponentChartIso_toChart (r : BZeroSpRay) (c : BZeroSPQRChart) :
    (bZeroSPQRGlobalComponentChartIso r c).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSPQRCommonEq c r}))) =
      pullback.fst (bZeroSPQRChartι c) (bZeroSPQRGlobalComponentι r) := by
  simp only [bZeroSPQRGlobalComponentChartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    specIdealSheafSubschemeIso_hom_comp,
    Scheme.IdealSheafData.comapIso_inv_subschemeι]

def bZeroSPQRGlobalComponentChartι (r : BZeroSpRay) (c : BZeroSPQRChart) :
    Spec (CommRingCat.of (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRCommonEq c r})) ⟶
      (bZeroSPQRGlobalComponentIdeal r).subscheme :=
  (bZeroSPQRGlobalComponentChartIso r c).inv ≫ pullback.snd _ _

instance (r : BZeroSpRay) (c : BZeroSPQRChart) :
    IsOpenImmersion (bZeroSPQRGlobalComponentChartι r c) := by
  unfold bZeroSPQRGlobalComponentChartι
  infer_instance

theorem bZeroSPQRGlobalComponentChartι_comp (r : BZeroSpRay) (c : BZeroSPQRChart) :
    bZeroSPQRGlobalComponentChartι r c ≫ bZeroSPQRGlobalComponentι r =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSPQRCommonEq c r}))) ≫
        bZeroSPQRChartι c := by
  rw [bZeroSPQRGlobalComponentChartι, Category.assoc, ← pullback.condition, ← Category.assoc,
    ← bZeroSPQRGlobalComponentChartIso_toChart, Iso.inv_hom_id_assoc]

theorem bZeroSPQRGlobalComponentSubscheme_cover (r : BZeroSpRay)
    (z : (bZeroSPQRGlobalComponentIdeal r).subscheme) :
    ∃ c y, bZeroSPQRGlobalComponentChartι r c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroSPQRChart_cover (bZeroSPQRGlobalComponentι r z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨c, (bZeroSPQRGlobalComponentChartIso r c).hom w, ?_⟩
  change (pullback.snd (bZeroSPQRChartι c) (bZeroSPQRGlobalComponentι r))
    ((bZeroSPQRGlobalComponentChartIso r c).inv ((bZeroSPQRGlobalComponentChartIso r c).hom w)) = z
  rw [← Scheme.Hom.comp_apply (bZeroSPQRGlobalComponentChartIso r c).hom
    (bZeroSPQRGlobalComponentChartIso r c).inv, Iso.hom_inv_id]
  exact hw

theorem bZeroSPQRGlobalComponentChart_absent_isEmpty (r : BZeroSpRay) (c : BZeroSPQRChart)
    (hr : r ∉ bZeroSPQRCommonLabels c) :
    IsEmpty (pullback (bZeroSPQRChartι c) (bZeroSPQRGlobalComponentι r) : Scheme) := by
  have hq : Subsingleton (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRCommonEq c r}) := by
    rw [bZeroSPQRCommonEq_notMem c r hr, Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  refine ⟨fun x => ?_⟩
  let p : PrimeSpectrum (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRCommonEq c r}) :=
    (bZeroSPQRGlobalComponentChartIso r c).hom x
  exact p.2.ne_top (Subsingleton.elim _ _)

/-- Bounded point-1 consumer; no extra geometric or descent hypotheses. -/
theorem bZeroSPQRGlobalComponents_descent_complete :
    (∀ r c, (bZeroSPQRGlobalComponentIdeal r).comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})) ∧
    (∀ r, bZeroSPQRGlobalComponentIdeal r =
      ⨅ c : BZeroSPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).map (bZeroSPQRChartι c)) ∧
    (∀ r c d,
      (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).comap
          (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d)) =
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq d r})).comap
          (pullback.snd (bZeroSPQRChartι c) (bZeroSPQRChartι d))) ∧
    (∀ r, (bZeroSPQRGlobalComponentIdeal r).radical = bZeroSPQRGlobalComponentIdeal r) ∧
    (∀ r, IsClosedImmersion (bZeroSPQRGlobalComponentι r)) ∧
    (∀ r (z : (bZeroSPQRGlobalComponentIdeal r).subscheme),
      ∃ c y, bZeroSPQRGlobalComponentChartι r c y = z) ∧
    (∀ r c, (bZeroSPQRGlobalComponentChartIso r c).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSPQRCommonEq c r}))) =
      pullback.fst (bZeroSPQRChartι c) (bZeroSPQRGlobalComponentι r)) :=
  ⟨bZeroSPQRGlobalComponentIdeal_chart, bZeroSPQRGlobalComponentIdeal_descent,
    bZeroSPQRGlobalComponentIdeal_pullbackCompatible,
    bZeroSPQRGlobalComponentIdeal_radical, bZeroSPQRGlobalComponentι_isClosedImmersion,
    bZeroSPQRGlobalComponentSubscheme_cover, bZeroSPQRGlobalComponentChartIso_toChart⟩

end
end E11Paper1.Chart4
