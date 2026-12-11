module

public import E11Paper1.Chart4.BZeroQuadraticQROverlap
public import E11Paper1.Chart4.HypersurfaceChartLogSNC

@[expose] public section

/-!
The literal central fibre of the already glued Q/R family. The three affine charts
are the unchanged quadratic Q chart and the two resolved R charts. This is not
a construction of the four-type family and makes no assertion about P or sparse.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

abbrev BZeroQRChart := Option BZeroResSide

def BZeroQRChartRing : BZeroQRChart → Type
  | none => BZeroChart1QuadChartRing .thirdX2
  | some side => BZeroResChartRing side

instance (c : BZeroQRChart) : CommRing (BZeroQRChartRing c) := by
  cases c <;> dsimp [BZeroQRChartRing] <;> infer_instance

instance (c : BZeroQRChart) : Algebra ℂ (BZeroQRChartRing c) := by
  cases c <;> dsimp [BZeroQRChartRing] <;> infer_instance

def bZeroQRChartι : (c : BZeroQRChart) →
    Spec (CommRingCat.of (BZeroQRChartRing c)) ⟶ BZeroResolvedQRFamily
  | none => bZeroResolvedQRInclQ
  | some side => bZeroResι side ≫ bZeroResolvedQRInclR

set_option backward.isDefEq.respectTransparency false in
instance (c : BZeroQRChart) : IsOpenImmersion (bZeroQRChartι c) := by
  cases c <;> dsimp [bZeroQRChartι] <;> infer_instance

theorem bZeroQRChart_cover (x : BZeroResolvedQRFamily) :
    ∃ c y, bZeroQRChartι c y = x := by
  rcases bZeroResolvedQR_cover x with ⟨q, hq⟩ | ⟨side, y, hy⟩
  · exact ⟨none, q, hq⟩
  · exact ⟨some side, y, hy⟩

def bZeroQRFiberEq : (c : BZeroQRChart) → BZeroQRChartRing c
  | none => AdjoinRoot.root _
  | some side => bZeroResFiberEq side

theorem bZeroQRChartι_parameter (c : BZeroQRChart) :
    bZeroQRChartι c ≫ bZeroResolvedQRParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroQRFiberEq c))) := by
  cases c with
  | none =>
    change bZeroResolvedQRInclQ ≫ bZeroResolvedQRToQuadFamily ≫ bZeroChart1QuadParameter = _
    rw [← Category.assoc, bZeroResolvedQRInclQ_toQuad]
    exact bZeroChart1QuadChartι_parameter .thirdX2
  | some side =>
    change (bZeroResι side ≫ bZeroResolvedQRInclR) ≫
      (bZeroResolvedQRToQuadFamily ≫ bZeroChart1QuadParameter) = _
    rw [Category.assoc, ← Category.assoc bZeroResolvedQRInclR,
      bZeroResolvedQRInclR_toQuad]
    exact bZeroResι_parameter' side

abbrev BZeroResolvedQRZeroFiber : Scheme :=
  pullback bZeroResolvedQRParameter (polynomialZeroLocusι ℂ)

def bZeroQRZeroFiberι (c : BZeroQRChart) :
    Spec (CommRingCat.of (BZeroQRChartRing c ⧸ Ideal.span {bZeroQRFiberEq c})) ⟶
      BZeroResolvedQRZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroQRChartι c) (bZeroQRChartι_parameter c)

set_option backward.isDefEq.respectTransparency false in
instance (c : BZeroQRChart) : IsOpenImmersion (bZeroQRZeroFiberι c) := by
  unfold bZeroQRZeroFiberι
  infer_instance

theorem bZeroQRZeroFiberι_toFamily (c : BZeroQRChart) :
    bZeroQRZeroFiberι c ≫ pullback.fst bZeroResolvedQRParameter (polynomialZeroLocusι ℂ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroQRFiberEq c}))) ≫
        bZeroQRChartι c := principalChartZeroFiberι_comp _ _ _ _

theorem bZeroQRZeroFiber_cover (z : BZeroResolvedQRZeroFiber) :
    ∃ c y, bZeroQRZeroFiberι c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroQRChart_cover
    (pullback.fst bZeroResolvedQRParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

theorem bZeroQRFiberChart_isReduced (c : BZeroQRChart) :
    _root_.IsReduced (BZeroQRChartRing c ⧸ Ideal.span {bZeroQRFiberEq c}) := by
  cases c with
  | none => exact bZeroThirdX2Central_reduced
  | some side => exact bZeroResFiberChart_isReduced side

theorem bZeroResolvedQRZeroFiber_isReduced :
    AlgebraicGeometry.IsReduced BZeroResolvedQRZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroQRChartRing c ⧸ Ideal.span {bZeroQRFiberEq c}) :=
    bZeroQRFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ bZeroQRZeroFiberι bZeroQRZeroFiber_cover

def BZeroQRComponent : BZeroQRChart → Type
  | none => Fin 1
  | some _ => BZeroResComponent

instance (c : BZeroQRChart) : DecidableEq (BZeroQRComponent c) := by
  cases c <;> dsimp [BZeroQRComponent] <;> infer_instance

def bZeroQRLabels : (c : BZeroQRChart) → Finset (BZeroQRComponent c)
  | none => (Finset.univ : Finset (Fin 1))
  | some side => bZeroResLabels side

def bZeroQRComponentEq : (c : BZeroQRChart) → BZeroQRComponent c → BZeroQRChartRing c
  | none => fun _ => AdjoinRoot.root _
  | some side => bZeroResComponentEq side

theorem bZeroQRFiberEq_span (c : BZeroQRChart) :
    Ideal.span {bZeroQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroQRLabels c, bZeroQRComponentEq c r} := by
  cases c with
  | none =>
      have h : (∏ r ∈ bZeroQRLabels none, bZeroQRComponentEq none r) =
          bZeroQRFiberEq none := by
        change (∏ _ : Fin 1, bZeroQRFiberEq none) = _
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      rw [h]
  | some side => exact (bZeroResFiberEq_span side).1

set_option backward.isDefEq.respectTransparency false in
/-- The actual reduced central divisor has a strict SNC atlas at every prime,
and the atlas covers every point of the SAME glued Q/R family and its literal fibre. -/
theorem bZeroQR_isStrictNormalCrossingsAt (c : BZeroQRChart)
    (p : Ideal (BZeroQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroQRLabels c) (bZeroQRComponentEq c) p := by
  cases c with
  | none => exact bZeroThirdX2Central_isStrictNormalCrossingsAt p
  | some side => exact bZeroRes_isStrictNormalCrossingsAt side p

theorem bZeroResolvedQRCentralFibre_complete :
    Smooth bZeroResolvedQRStructureMap ∧
    AlgebraicGeometry.IsReduced BZeroResolvedQRZeroFiber ∧
    (∀ x : BZeroResolvedQRFamily, ∃ c y, bZeroQRChartι c y = x) ∧
    (∀ z : BZeroResolvedQRZeroFiber, ∃ c y, bZeroQRZeroFiberι c y = z) ∧
    (∀ c, Ideal.span {bZeroQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroQRLabels c, bZeroQRComponentEq c r}) ∧
    (∀ c (p : Ideal (BZeroQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroQRLabels c) (bZeroQRComponentEq c) p) ∧
    (bZeroResolvedQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedQRParameter ≫ bZeroIncidenceSquareParameter) :=
  ⟨bZeroResolvedQRFamily_smooth, bZeroResolvedQRZeroFiber_isReduced,
    bZeroQRChart_cover, bZeroQRZeroFiber_cover, bZeroQRFiberEq_span,
    fun c p _ => bZeroQR_isStrictNormalCrossingsAt c p, bZeroResolvedQR_literal_square⟩

end
end E11Paper1.Chart4
