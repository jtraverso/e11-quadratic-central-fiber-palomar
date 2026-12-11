module

public import E11Paper1.Chart4.BZeroResolvedSPQRFamily
public import E11Paper1.Chart4.BZeroPQRComponentTransport
public import E11Paper1.Chart4.BZeroSpGlobalComponentIdeals

@[expose] public section

/-! One ten-ray component atlas on the SAME fifteen-chart S/P/Q/R family.
Absent components have unit equations, including all four unused SP rays.
This is labelled local transport, not individual global ideal-sheaf descent.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroSPQRSSRay : BZeroSSComponent → BZeroSpRay
  | .Da => .C
  | .Db => .B
  | .Dc => .D
  | .Eab => .BC
  | .Eac => .CD
  | .Ebc => .BD

theorem bZeroSPQRSSRay_label (r : BZeroSSComponent) :
    bZeroSPRayLabel (bZeroSPQRSSRay r) = some r := by
  cases r <;> rfl

theorem bZeroSPQRSSRay_injective : Function.Injective bZeroSPQRSSRay := by
  intro a b h
  have hh := congrArg bZeroSPRayLabel h
  simpa only [bZeroSPQRSSRay_label, Option.some.injEq] using hh

def bZeroSPQRPQREq (c : BZeroPQRChart) (r : BZeroSpRay) : BZeroPQRChartRing c :=
  match bZeroSPRayLabel r with
  | some a => bZeroPQRCommonEq c a
  | none => 1

theorem bZeroSPQRPQREq_label (c : BZeroPQRChart) (r : BZeroSSComponent) :
    bZeroSPQRPQREq c (bZeroSPQRSSRay r) = bZeroPQRCommonEq c r := by
  simp only [bZeroSPQRPQREq, bZeroSPQRSSRay_label]

theorem bZeroSPQRPQREq_unused (c : BZeroPQRChart) (r : BZeroSpRay)
    (hr : bZeroSPRayLabel r = none) : bZeroSPQRPQREq c r = 1 := by
  simp only [bZeroSPQRPQREq, hr]

def bZeroSPQRCommonLabels : BZeroSPQRChart → Finset BZeroSpRay
  | .inl c => bZeroSpLabels c
  | .inr c => (bZeroPQRCommonLabels c).image bZeroSPQRSSRay

def bZeroSPQRCommonEq : (c : BZeroSPQRChart) → BZeroSpRay → BZeroSPQRChartRing c
  | .inl c => bZeroSpComponentEq c
  | .inr c => bZeroSPQRPQREq c

theorem bZeroSPQRCommonFiber_span (c : BZeroSPQRChart) :
    Ideal.span {bZeroSPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroSPQRCommonLabels c, bZeroSPQRCommonEq c r} := by
  cases c with
  | inl c => exact bZeroSpFiberEq_span c
  | inr c =>
    dsimp only [bZeroSPQRCommonLabels, bZeroSPQRCommonEq]
    erw [Finset.prod_image (fun _ _ _ _ h => bZeroSPQRSSRay_injective h)]
    simp only [bZeroSPQRPQREq_label]
    exact bZeroPQRCommonFiber_span c

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSPQRCommon_isStrictNormalCrossingsAt (c : BZeroSPQRChart)
    (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSPQRCommonLabels c) (bZeroSPQRCommonEq c) p := by
  cases c with
  | inl c => exact bZeroSp_isStrictNormalCrossingsAt c p
  | inr c =>
    exact IsStrictNormalCrossingsAt.relabel (bZeroPQRCommon_isStrictNormalCrossingsAt c p)
      bZeroSPQRSSRay bZeroSPQRSSRay_injective (bZeroSPQRPQREq c)
      (bZeroSPQRPQREq_label c)

/-- Every one of the ten labels, including all four unused rays, on ALL
four affine comparisons covering the WHOLE S/P preimage. -/
theorem bZeroSPQR_SP_componentIdeals (p : BZeroSPPiece) (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)
      (bZeroSPQRCommonEq (.inl (spoS p)) r)))).map
      (spoE p).symm =
    Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing (spoP p)) (SPOP p)
      (bZeroSPQRCommonEq (.inr (.inl (spoP p))) r))) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr, bZeroPQRCommonEq]
    exact bZeroSP_componentIdeal p r a hr
  | none =>
    change (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)
      (bZeroSpComponentEq (spoS p) r)))).map
      (spoE p).symm = _
    erw [Ideal.span_singleton_eq_top.mpr (bZeroSP_unused_units p r hr), Ideal.map_top]
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    erw [map_one, Ideal.span_singleton_one]

theorem bZeroSPQR_PRw_componentIdeals (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u1) PRU1
      (bZeroSPQRCommonEq (.inr (.inl .u1)) r)))).map bZeroPRE1 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) PRRw
        (bZeroSPQRCommonEq (.inr (.inr (some .w))) r))) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    exact
      bZeroPQR_PRw_componentIdeals a
  | none =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    try erw [map_one, map_one]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]
    all_goals first | rfl | erw [Ideal.map_top]

theorem bZeroSPQR_PRs_componentIdeals (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u4) PRU4
      (bZeroSPQRCommonEq (.inr (.inl .u4)) r)))).map bZeroPRE4 =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) PRRs
        (bZeroSPQRCommonEq (.inr (.inr (some .s))) r))) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    exact
      bZeroPQR_PRs_componentIdeals a
  | none =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    try erw [map_one, map_one]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]
    all_goals first | rfl | erw [Ideal.map_top]

theorem bZeroSPQR_QR_componentIdeals (r : BZeroSpRay) :
    (Ideal.span {bZeroSPQRCommonEq (.inr (.inr none)) r}).map bZeroQRQToW =
      (Ideal.span {bZeroSPQRCommonEq (.inr (.inr (some .w))) r}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    exact
      bZeroPQR_QR_componentIdeals a
  | none =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    try erw [map_one, map_one]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]
    all_goals first | rfl | erw [Ideal.map_top]

theorem bZeroSPQR_R_componentIdeals (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)
      (bZeroSPQRCommonEq (.inr (.inr (some .w))) r)))).map bZeroResOverlapEquiv =
      Ideal.span (Set.singleton (algebraMap (BZeroResChartRing .s) (BZeroResOverlap .s)
        (bZeroSPQRCommonEq (.inr (.inr (some .s))) r))) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    exact
      bZeroPQR_R_componentIdeals a
  | none =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    try erw [map_one, map_one]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]
    all_goals first | rfl | erw [Ideal.map_top]

theorem bZeroSPQR_P_componentIdeals (i j : BZeroSSChart) (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing j) (Localization.Away (ssG j i))
      (bZeroSPQRCommonEq (.inr (.inl j)) r)))).map (bZeroSSFullRingTransition i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing i) (Localization.Away (ssG i j))
        (bZeroSPQRCommonEq (.inr (.inl i)) r))) := by
  cases hr : bZeroSPRayLabel r with
  | some a =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    exact
      bZeroPQR_P_componentIdeals i j a
  | none =>
    simp only [bZeroSPQRCommonEq, bZeroSPQRPQREq, hr]
    try erw [map_one, map_one]
    erw [Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]
    all_goals first | rfl | erw [Ideal.map_top]

/-- All 64 sparse ordered overlaps for EVERY ray, without presence hypotheses. -/
theorem bZeroSPQR_S_componentIdeals (i j : BZeroSpChart) (r : BZeroSpRay) :
    (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing j) (Localization.Away (spG j i))
      (bZeroSPQRCommonEq (.inl j) r)))).map (bZeroSpGlueInput.tau i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))
        (bZeroSPQRCommonEq (.inl i) r))) := by
  exact bZeroSpOverlapEq_transport i j r

theorem bZeroSPQRChart_algebraSmooth (c : BZeroSPQRChart) :
    Algebra.Smooth ℂ (BZeroSPQRChartRing c) := by
  cases c with
  | inl c => exact bZeroSpChart_smooth c
  | inr c => exact bZeroPQRChart_algebraSmooth c

theorem bZeroSPQRChart_noetherian (c : BZeroSPQRChart) :
    IsNoetherianRing (BZeroSPQRChartRing c) := by
  haveI := bZeroSPQRChart_algebraSmooth c
  exact Algebra.FiniteType.isNoetherianRing ℂ _

theorem bZeroSPQRCommon_stratum_regular (c : BZeroSPQRChart)
    (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime] (T : Finset BZeroSpRay)
    (hT : T ⊆ bZeroSPQRCommonLabels c) (hp : ∀ r ∈ T, bZeroSPQRCommonEq c r ∈ p) :
    IsRegularLocalDomainQuotient
      (Ideal.span ((algebraMap (BZeroSPQRChartRing c) (Localization.AtPrime p) ∘
        bZeroSPQRCommonEq c) '' T)) ∧
    ringKrullDim (Localization.AtPrime p ⧸
      Ideal.span ((algebraMap (BZeroSPQRChartRing c) (Localization.AtPrime p) ∘
        bZeroSPQRCommonEq c) '' T)) + T.card = ringKrullDim (Localization.AtPrime p) ∧
    Set.InjOn (algebraMap (BZeroSPQRChartRing c) (Localization.AtPrime p) ∘
      bZeroSPQRCommonEq c) T := by
  haveI := bZeroSPQRChart_noetherian c
  exact (bZeroSPQRCommon_isStrictNormalCrossingsAt c p).stratum_regular T hT hp

theorem bZeroSPQRComponentAtlas_complete :
    Function.Injective bZeroSPQRSSRay ∧
    (∀ c, Ideal.span {bZeroSPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroSPQRCommonLabels c, bZeroSPQRCommonEq c r}) ∧
    (∀ c (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSPQRCommonLabels c) (bZeroSPQRCommonEq c) p) ∧
    (∀ i j r,
      (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing j) (Localization.Away (spG j i))
        (bZeroSPQRCommonEq (.inl j) r)))).map (bZeroSpGlueInput.tau i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))
        (bZeroSPQRCommonEq (.inl i) r)))) ∧
    (∀ p r,
      (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)
        (bZeroSPQRCommonEq (.inl (spoS p)) r)))).map
        (spoE p).symm = Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing (spoP p)) (SPOP p)
          (bZeroSPQRCommonEq (.inr (.inl (spoP p))) r)))) :=
  ⟨bZeroSPQRSSRay_injective, bZeroSPQRCommonFiber_span,
    fun c p _ => bZeroSPQRCommon_isStrictNormalCrossingsAt c p,
    bZeroSPQR_S_componentIdeals, bZeroSPQR_SP_componentIdeals⟩

end
end E11Paper1.Chart4
