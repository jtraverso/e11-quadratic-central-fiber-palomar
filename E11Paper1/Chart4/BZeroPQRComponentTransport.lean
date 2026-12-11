module

public import E11Paper1.Chart4.BZeroResolvedPQRFamily
public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapComponents

@[expose] public section

/-!
One six-label component atlas on the SAME P/Q/R family. All labels, including
absent components, are compared on both complete P/R comparison charts, Q/W,
W/S and all sixteen P transitions. This constructs neither a descended global
ideal sheaf nor the missing four-type family/normalization/refinement.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- Injective relabelling preserves the intrinsic local SNC proposition,
including the actual equations in the regular system of parameters. -/
theorem IsStrictNormalCrossingsAt.relabel {A ι κ : Type*} [CommRing A]
    [DecidableEq κ] {L : Finset ι} {g : ι → A} {p : Ideal A} [p.IsPrime]
    (h : IsStrictNormalCrossingsAt L g p) (f : ι → κ) (hf : Function.Injective f)
    (g' : κ → A) (he : ∀ r, g' (f r) = g r) :
    IsStrictNormalCrossingsAt (L.image f) g' p := by
  classical
  let α := {r // r ∈ L ∧ g r ∈ p}
  let β := {r // r ∈ L.image f ∧ g' r ∈ p}
  let e : α ≃ β := Equiv.ofBijective
    (fun r => ⟨f r.1, Finset.mem_image_of_mem f r.2.1, by rw [he]; exact r.2.2⟩)
    ⟨fun x y hxy => Subtype.ext (hf (congrArg Subtype.val hxy)), by
      intro y
      obtain ⟨r, hr, hrf⟩ := Finset.mem_image.mp y.2.1
      refine ⟨⟨r, hr, ?_⟩, Subtype.ext hrf⟩
      rw [← he, hrf]
      exact y.2.2⟩
  obtain ⟨n, y, hd, hs⟩ := h.parameters
  refine ⟨h.regular, ?_, n, y, ?_, ?_⟩
  · intro r hr hpr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    rw [he] at hpr ⊢
    exact h.unit_of_notMem a ha hpr
  · rw [← Nat.card_congr e]
    exact hd
  · have heq (r : α) : g' (e r).1 = g r.1 := he r.1
    have hrange : Set.range (Sum.elim
        (fun r : β => algebraMap A (Localization.AtPrime p) (g' r.1)) y) =
        Set.range (Sum.elim
          (fun r : α => algebraMap A (Localization.AtPrime p) (g r.1)) y) := by
      ext z
      constructor
      · rintro ⟨r | i, rfl⟩
        · refine ⟨Sum.inl (e.symm r), ?_⟩
          simp only [Sum.elim_inl]
          rw [← heq, e.apply_symm_apply]
        · exact ⟨Sum.inr i, rfl⟩
      · rintro ⟨r | i, rfl⟩
        · exact ⟨Sum.inl (e r), by simpa only [Sum.elim_inl] using congrArg (algebraMap A (Localization.AtPrime p)) (heq r)⟩
        · exact ⟨Sum.inr i, rfl⟩
    rw [hrange]
    exact hs

/-- Six P labels; QR labels inject as Da, Dc, Eac. All other equations are 1. -/
def bZeroPQRQREq (c : BZeroQRChart) : BZeroSSComponent → BZeroQRChartRing c
  | .Da => bZeroQRCommonEq c .vStrict
  | .Dc => bZeroQRCommonEq c .rStrict
  | .Eac => bZeroQRCommonEq c .exceptional
  | _ => 1

theorem bZeroPQRQREq_label (c : BZeroQRChart) (r : BZeroResComponent) :
    bZeroPQRQREq c (bZeroPRComponentLabel r) = bZeroQRCommonEq c r := by
  cases r <;> rfl

theorem bZeroPQRQREq_outside (c : BZeroQRChart) (r : BZeroSSComponent)
    (hr : r ∉ Set.range bZeroPRComponentLabel) : bZeroPQRQREq c r = 1 := by
  cases r <;> first
    | rfl
    | exact absurd ⟨.vStrict, rfl⟩ hr
    | exact absurd ⟨.rStrict, rfl⟩ hr
    | exact absurd ⟨.exceptional, rfl⟩ hr

def bZeroPQRCommonLabels : BZeroPQRChart → Finset BZeroSSComponent
  | .inl c => bZeroSSLabels c
  | .inr c => (bZeroQRCommonLabels c).image bZeroPRComponentLabel

def bZeroPQRCommonEq : (c : BZeroPQRChart) → BZeroSSComponent → BZeroPQRChartRing c
  | .inl c => bZeroSSComponentEq c
  | .inr c => bZeroPQRQREq c

theorem bZeroPQRCommonFiber_span (c : BZeroPQRChart) :
    Ideal.span {bZeroPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroPQRCommonLabels c, bZeroPQRCommonEq c r} := by
  cases c with
  | inl c => exact (bZeroSSFiberEq_span c).1
  | inr c =>
    dsimp only [bZeroPQRCommonLabels, bZeroPQRCommonEq]
    erw [Finset.prod_image (fun _ _ _ _ h => bZeroPRComponentLabel_injective h)]
    simp only [bZeroPQRQREq_label]
    exact bZeroQRCommonFiber_span c

set_option backward.isDefEq.respectTransparency false in
theorem bZeroPQRCommon_isStrictNormalCrossingsAt (c : BZeroPQRChart)
    (p : Ideal (BZeroPQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroPQRCommonLabels c) (bZeroPQRCommonEq c) p := by
  cases c with
  | inl c => exact bZeroSS_isStrictNormalCrossingsAt c p
  | inr c =>
    exact IsStrictNormalCrossingsAt.relabel (bZeroQRCommon_isStrictNormalCrossingsAt c p)
      bZeroPRComponentLabel bZeroPRComponentLabel_injective (bZeroPQRQREq c)
      (bZeroPQRQREq_label c)

/-- ALL six labels on the first actual P/R comparison, including unit components. -/
theorem bZeroPQR_PRw_componentIdeals (r : BZeroSSComponent) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u1) PRU1 (bZeroPQRCommonEq (.inl .u1) r)))).map bZeroPRE1 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) PRRw (bZeroPQRCommonEq (.inr (some .w)) r))) := by
  by_cases hr : r ∈ Set.range bZeroPRComponentLabel
  · obtain ⟨a, rfl⟩ := hr
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_label, bZeroQRCommonEq]
    exact
      bZeroPRE1_componentIdeal a
  · change (Ideal.span (Set.singleton (algebraMap _ PRU1 (bZeroSSComponentEq .u1 r)))).map bZeroPRE1 = _
    erw [Ideal.span_singleton_eq_top.mpr (bZeroPR_u1_other_units r hr), Ideal.map_top]
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_outside _ r hr]
    erw [map_one, Ideal.span_singleton_one] <;> rfl

theorem bZeroPQR_PRs_componentIdeals (r : BZeroSSComponent) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u4) PRU4 (bZeroPQRCommonEq (.inl .u4) r)))).map bZeroPRE4 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) PRRs (bZeroPQRCommonEq (.inr (some .s)) r))) := by
  by_cases hr : r ∈ Set.range bZeroPRComponentLabel
  · obtain ⟨a, rfl⟩ := hr
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_label, bZeroQRCommonEq]
    exact
      bZeroPRE4_componentIdeal a
  · change (Ideal.span (Set.singleton (algebraMap _ PRU4 (bZeroSSComponentEq .u4 r)))).map bZeroPRE4 = _
    erw [Ideal.span_singleton_eq_top.mpr (bZeroPR_u4_other_units r hr), Ideal.map_top]
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_outside _ r hr]
    erw [map_one, Ideal.span_singleton_one] <;> rfl

theorem bZeroPQR_QR_componentIdeals (r : BZeroSSComponent) :
    (Ideal.span {bZeroPQRCommonEq (.inr none) r}).map bZeroQRQToW =
      (Ideal.span {bZeroPQRCommonEq (.inr (some .w)) r}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing) := by
  by_cases hr : r ∈ Set.range bZeroPRComponentLabel
  · obtain ⟨a, rfl⟩ := hr
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_label]
    change (Ideal.span {bZeroQRCommonEq none a}).map bZeroQRQToW =
      (Ideal.span {bZeroResComponentEq .w a}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)
    exact bZeroQR_componentIdeals a
  · simp only [bZeroPQRCommonEq, bZeroPQRQREq_outside _ r hr]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top, Ideal.map_top]

theorem bZeroPQR_R_componentIdeals (r : BZeroSSComponent) :
    (Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)
      (bZeroPQRCommonEq (.inr (some .w)) r)))).map bZeroResOverlapEquiv =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) (BZeroResOverlap .s)
        (bZeroPQRCommonEq (.inr (some .s)) r))) := by
  by_cases hr : r ∈ Set.range bZeroPRComponentLabel
  · obtain ⟨a, rfl⟩ := hr
    simp only [bZeroPQRCommonEq, bZeroPQRQREq_label, bZeroQRCommonEq]
    exact
      bZeroQR_R_componentIdeals a
  · simp only [bZeroPQRCommonEq, bZeroPQRQREq_outside _ r hr]
    erw [map_one, map_one, Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]

theorem bZeroPQR_P_componentIdeals (i j : BZeroSSChart) (r : BZeroSSComponent) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing j) (Localization.Away (ssG j i))
      (bZeroPQRCommonEq (.inl j) r)))).map (bZeroSSFullRingTransition i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing i) (Localization.Away (ssG i j))
        (bZeroPQRCommonEq (.inl i) r))) := bZeroSSFull_componentIdeals i j r

theorem bZeroPQRChart_algebraSmooth (c : BZeroPQRChart) :
    Algebra.Smooth ℂ (BZeroPQRChartRing c) := by
  cases c with
  | inl c => exact bZeroSSChart_smooth c
  | inr c =>
    cases c with
    | none => exact bZeroChart1QuadChart_thirdX2_algebraSmooth
    | some side => exact bZeroResChart_smooth side

theorem bZeroPQRChart_noetherian (c : BZeroPQRChart) :
    IsNoetherianRing (BZeroPQRChartRing c) := by
  haveI := bZeroPQRChart_algebraSmooth c
  exact Algebra.FiniteType.isNoetherianRing ℂ _

/-- Every labelled intersection through a prime is a regular local domain
of EXACT codimension, and its labels give distinct local parameters. -/
theorem bZeroPQRCommon_stratum_regular (c : BZeroPQRChart)
    (p : Ideal (BZeroPQRChartRing c)) [p.IsPrime] (T : Finset BZeroSSComponent)
    (hT : T ⊆ bZeroPQRCommonLabels c) (hp : ∀ r ∈ T, bZeroPQRCommonEq c r ∈ p) :
    IsRegularLocalDomainQuotient
      (Ideal.span ((algebraMap (BZeroPQRChartRing c) (Localization.AtPrime p) ∘
        bZeroPQRCommonEq c) '' T)) ∧
    ringKrullDim (Localization.AtPrime p ⧸
      Ideal.span ((algebraMap (BZeroPQRChartRing c) (Localization.AtPrime p) ∘
        bZeroPQRCommonEq c) '' T)) + T.card = ringKrullDim (Localization.AtPrime p) ∧
    Set.InjOn (algebraMap (BZeroPQRChartRing c) (Localization.AtPrime p) ∘
      bZeroPQRCommonEq c) T := by
  haveI := bZeroPQRChart_noetherian c
  exact (bZeroPQRCommon_isStrictNormalCrossingsAt c p).stratum_regular T hT hp

/-- Closed bounded consumer: common labels, literal fibre, SNC and every
component ideal on the existing gluing edges; no new geometric hypotheses. -/
theorem bZeroPQRCommonComponents_complete :
    (∀ c, Ideal.span {bZeroPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroPQRCommonLabels c, bZeroPQRCommonEq c r}) ∧
    (∀ c (p : Ideal (BZeroPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroPQRCommonLabels c) (bZeroPQRCommonEq c) p) ∧
    (∀ r, (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u1) PRU1
      (bZeroPQRCommonEq (.inl .u1) r)))).map bZeroPRE1 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) PRRw (bZeroPQRCommonEq (.inr (some .w)) r)))) ∧
    (∀ r, (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u4) PRU4
      (bZeroPQRCommonEq (.inl .u4) r)))).map bZeroPRE4 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) PRRs (bZeroPQRCommonEq (.inr (some .s)) r)))) ∧
    (∀ r, (Ideal.span {bZeroPQRCommonEq (.inr none) r}).map bZeroQRQToW =
      (Ideal.span {bZeroPQRCommonEq (.inr (some .w)) r}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ∧
    (∀ r, (Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)
      (bZeroPQRCommonEq (.inr (some .w)) r)))).map bZeroResOverlapEquiv =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) (BZeroResOverlap .s)
        (bZeroPQRCommonEq (.inr (some .s)) r)))) ∧
    (∀ i j r, (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing j) (Localization.Away (ssG j i))
      (bZeroPQRCommonEq (.inl j) r)))).map (bZeroSSFullRingTransition i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing i) (Localization.Away (ssG i j))
        (bZeroPQRCommonEq (.inl i) r)))) ∧
    AlgebraicGeometry.IsReduced BZeroResolvedPQRZeroFiber :=
  ⟨bZeroPQRCommonFiber_span, fun c p _ => bZeroPQRCommon_isStrictNormalCrossingsAt c p,
    bZeroPQR_PRw_componentIdeals, bZeroPQR_PRs_componentIdeals,
    bZeroPQR_QR_componentIdeals, bZeroPQR_R_componentIdeals,
    bZeroPQR_P_componentIdeals, bZeroResolvedPQRZeroFiber_isReduced⟩

end
end E11Paper1.Chart4
