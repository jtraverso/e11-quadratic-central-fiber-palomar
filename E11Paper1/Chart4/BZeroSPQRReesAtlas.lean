module

public import E11Paper1.Chart4.BZeroSPQRReesAssembly

@[expose] public section

/-! The complete fixed fifteen-chart atlas of the assembled genuine Rees
model, its actual intersections and its literal parameter. The atlas is
transported through the proved iso; each map is then identified with the
canonical chart embedding of its independent sector construction.
All-point smoothness and strict SNC are transported on those same charts.
Scope remains the actual local B=0 quadratic family, not the global T1 gate. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 50000

namespace SPQRRees

def chart (c : BZeroSPQRChart) :
    Spec (CommRingCat.of (BZeroSPQRChartRing c)) ⟶ Model := bZeroSPQRChartι c ≫ phi.hom

theorem phi_chart (c : BZeroSPQRChart) : bZeroSPQRChartι c ≫ phi.hom = chart c := rfl

theorem chart_S (c : BZeroSpChart) : chart (.inl c) = bZeroSpReesChart c ≫ inclS := by
  change (bZeroSpι c ≫ bZeroResolvedSPQRInclS) ≫ phi.hom = _
  rw [Category.assoc, phi_S, ← Category.assoc, bZeroSpPhiS_ι]

set_option maxHeartbeats 500000 in
theorem chart_P (c : BZeroSSChart) : chart (.inr (.inl c)) = pirModChart c ≫ inclP := by
  have h : bZeroResolvedPQRInclP ≫ bZeroResolvedSPQRInclPQR ≫ phi.hom =
      pirPhi.hom ≫ inclP := by
    exact (congrArg (fun g => bZeroResolvedPQRInclP ≫ g) phi_PQR).trans
      (pqrPhi_P_assoc inclPQR)
  change ((bZeroSSι c ≫ bZeroResolvedPQRInclP) ≫ bZeroResolvedSPQRInclPQR) ≫
    phi.hom = pirModChart c ≫ inclP
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (fun g => bZeroSSι c ≫ g) h).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun g => g ≫ inclP) (pirPhi_ι c)))))

theorem chart_Q : chart (.inr (.inr none)) = inclQ := phi_Q

theorem chart_Rw : chart (.inr (.inr (some .w))) = bZeroReesChartW ≫ inclR := by
  change (bZeroResι .w ≫ bZeroResolvedSPQRInclR) ≫ phi.hom = _
  rw [Category.assoc, phi_R, ← Category.assoc]
  exact congrArg (fun f => f ≫ inclR) bZeroResι_w_phiHom

theorem chart_Rs : chart (.inr (.inr (some .s))) = bZeroReesChartS ≫ inclR := by
  change (bZeroResι .s ≫ bZeroResolvedSPQRInclR) ≫ phi.hom = _
  rw [Category.assoc, phi_R, ← Category.assoc]
  exact congrArg (fun f => f ≫ inclR) bZeroResι_s_phiHom

instance (c : BZeroSPQRChart) : IsOpenImmersion (chart c) := by
  rw [← phi_chart c]
  infer_instance

theorem phi_inv_chart (c : BZeroSPQRChart) : chart c ≫ phi.inv = bZeroSPQRChartι c := by
  rw [← phi_chart, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- EVERY scheme point, not merely closed points or the dense torus. -/
theorem chart_cover (x : Model) : ∃ c y, chart c y = x := by
  obtain ⟨c, y, hy⟩ := bZeroSPQRChart_cover (phi.inv x)
  refine ⟨c, y, ?_⟩
  rw [← phi_chart, Scheme.Hom.comp_apply, hy]
  exact congrArg (fun f => f x) phi.inv_hom_id

/-- The WHOLE intersection for every one of the 225 ordered chart pairs.
Canonical pullbacks are of the original fixed charts, before postcomposition. -/
theorem pair_isPullback (c d : BZeroSPQRChart) :
    IsPullback (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d))
      (pullback.snd (bZeroSPQRChartι c) (bZeroSPQRChartι d)) (chart c) (chart d) := by
  rw [← phi_chart c, ← phi_chart d]
  exact (IsPullback.of_hasPullback (bZeroSPQRChartι c) (bZeroSPQRChartι d)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) phi (by simp) (by simp) (by simp) (by simp)

/-- The fixed triple intersection before the global comparison. -/
abbrev Triple (c d e : BZeroSPQRChart) : Scheme :=
  pullback (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d) ≫ bZeroSPQRChartι c)
    (bZeroSPQRChartι e)

/-- All 3375 whole triple intersections remain actual pullbacks on the model. -/
theorem triple_isPullback (c d e : BZeroSPQRChart) :
    IsPullback (pullback.fst
      (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d) ≫ bZeroSPQRChartι c)
      (bZeroSPQRChartι e))
      (pullback.snd
        (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d) ≫ bZeroSPQRChartι c)
        (bZeroSPQRChartι e))
      (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d) ≫ chart c) (chart e) := by
  rw [← phi_chart c, ← phi_chart e, ← Category.assoc]
  exact (IsPullback.of_hasPullback
    (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d) ≫ bZeroSPQRChartι c)
    (bZeroSPQRChartι e)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) phi (by simp) (by simp) (by simp) (by simp)

theorem chart_parameter (c : BZeroSPQRChart) : chart c ≫ parameter =
    Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroSPQRFiberEq c))) := by
  rw [← phi_chart, Category.assoc, phi_parameter]
  exact bZeroSPQRChartι_parameter c

def affineOpenCover : Model.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroSPQRChart
    (fun c => Spec (CommRingCat.of (BZeroSPQRChartRing c))) chart chart_cover

set_option backward.isDefEq.respectTransparency false in
instance (c : affineOpenCover.I₀) : IsAffine (affineOpenCover.X c) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (BZeroSPQRChartRing c))))

set_option backward.isDefEq.respectTransparency false in
theorem smooth : Smooth structureMap := by
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth phi.hom]
  change Smooth (phi.hom ≫ toQuad ≫ bZeroChart1QuadStructureMap)
  rw [← Category.assoc, phi_toQuad]
  exact bZeroResolvedSPQRFamily_smooth

/-- Lift every point of the SAME original local quadratic target. -/
theorem onto_original_quad (z : BZeroChart1QuadraticFamily) :
    ∃ x : Model, toQuad x = z := by
  obtain ⟨x, hx⟩ := bZeroResolvedSPQR_surjective_points z
  refine ⟨phi.hom x, ?_⟩
  rw [← Scheme.Hom.comp_apply, phi_toQuad]
  exact hx

instance : Surjective toQuad := ⟨onto_original_quad⟩

theorem baseChange_surjective {T : Scheme} (g : T ⟶ BZeroChart1QuadraticFamily) :
    Surjective (pullback.snd toQuad g) := inferInstance

abbrev ZeroFiber : Scheme := pullback parameter (polynomialZeroLocusι ℂ)

def fiberChart (c : BZeroSPQRChart) :
    Spec (CommRingCat.of (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRFiberEq c})) ⟶
      ZeroFiber := principalChartZeroFiberι _ _ (chart c) (chart_parameter c)

instance (c : BZeroSPQRChart) : IsOpenImmersion (fiberChart c) := by
  unfold fiberChart; infer_instance

theorem fiberChart_cover (z : ZeroFiber) : ∃ c y, fiberChart c y = z := by
  obtain ⟨c, x, hx⟩ := chart_cover (pullback.fst parameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

theorem zeroFiber_reduced : AlgebraicGeometry.IsReduced ZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRFiberEq c}) :=
    bZeroSPQRFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ fiberChart fiberChart_cover

/-- The same literal fibre has strict SNC at EVERY prime in ALL fifteen charts. -/
theorem strictSNC (c : BZeroSPQRChart) (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p :=
  bZeroSPQR_isStrictNormalCrossingsAt c p

/-- Entire SPQR Rees-assembly subgate: no caller-supplied geometric inputs.
This does not assert absolute normalization, projectivity or the global T1 consumer. -/
theorem complete :
    phi.hom ≫ toQuad = bZeroResolvedSPQRToQuadFamily ∧
    phi.inv ≫ bZeroResolvedSPQRToQuadFamily = toQuad ∧
    (∀ c, bZeroSPQRChartι c ≫ phi.hom = chart c) ∧
    (∀ x : Model, ∃ c y, chart c y = x) ∧
    (∀ c d, IsPullback (pullback.fst (bZeroSPQRChartι c) (bZeroSPQRChartι d))
      (pullback.snd (bZeroSPQRChartι c) (bZeroSPQRChartι d)) (chart c) (chart d)) ∧
    Smooth structureMap ∧
    (∀ z : BZeroChart1QuadraticFamily, ∃ x : Model, toQuad x = z) ∧
    AlgebraicGeometry.IsReduced ZeroFiber ∧
    (∀ z : ZeroFiber, ∃ c y, fiberChart c y = z) ∧
    (∀ c (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p) ∧
    (toGlobal ≫ originalPencilGlobalFamilyParameter = parameter ≫ bZeroIncidenceSquareParameter) :=
  ⟨phi_toQuad, phi_inv_toQuad, phi_chart, chart_cover, pair_isPullback, smooth,
    onto_original_quad, zeroFiber_reduced, fiberChart_cover, fun c p _ => strictSNC c p,
    literal_square⟩

end SPQRRees
end
end E11Paper1.Chart4
