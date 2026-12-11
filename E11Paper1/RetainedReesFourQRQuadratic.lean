module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSPIntersection

@[expose] public section

/-! The original complete Q/R overlap, with its explicit quadratic transition. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
namespace RetainedReesQR

abbrev QuadQ := BZeroChart1QuadChartRing .thirdX2

def ofR : BZeroThirdChartRing .slope →ₐ[ℂ] BZeroQuadWOpenRing :=
  (IsScalarTower.toAlgHom ℂ BZeroThirdSlopeQuadRing BZeroQuadWOpenRing).comp
    (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .thirdSlope)) BZeroThirdSlopeQuadRing)

theorem ofR_apply (x : BZeroThirdChartRing .slope) :
    ofR x = algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing (AdjoinRoot.of _ x) := rfl

theorem ofR_unit : ∀ y : Submonoid.powers bZeroRw, IsUnit (ofR y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit bZeroThirdSlopeQuadW).pow n

def psiR : BZeroROverlapQ →ₐ[ℂ] BZeroQuadWOpenRing := IsLocalization.liftAlgHom ofR_unit

theorem psiR_base (x : BZeroThirdChartRing .slope) : psiR (algebraMap _ _ x) = ofR x :=
  IsLocalization.lift_eq _ _

theorem theta_root_condition :
    (Polynomial.X ^ 2 - Polynomial.C (chartX 4 : BZeroThirdChartRing .x2)).eval₂
      (psiR.comp bZeroQtoRw).toRingHom
      (algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing (AdjoinRoot.root _)) = 0 := by
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  rw [← map_pow, quadraticEquation_root_sq]
  erw [Polynomial.eval₂_C]
  change _ - psiR (bZeroQtoRw (chartX 4)) = 0
  rw [bZeroQtoRw_X]
  change _ - psiR (algebraMap _ _ (chartX 4)) = 0
  rw [psiR_base, ofR_apply]
  exact sub_self _

def theta : QuadQ →ₐ[ℂ] BZeroQuadWOpenRing :=
  AdjoinRoot.liftAlgHom _ (psiR.comp bZeroQtoRw) _ theta_root_condition

theorem theta_of (x : BZeroThirdChartRing .x2) : theta (AdjoinRoot.of _ x) = psiR (bZeroQtoRw x) :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ x

theorem theta_root : theta (AdjoinRoot.root _) =
    algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing (AdjoinRoot.root _) := by
  simp [theta, AdjoinRoot.liftAlgHom, AdjoinRoot.lift_root]

theorem ofR_comp : (algebraMap BZeroThirdSlopeQuadRing BZeroQuadWOpenRing).comp (AdjoinRoot.of _) =
    psiR.toRingHom.comp (algebraMap (BZeroThirdChartRing .slope) BZeroROverlapQ) :=
  RingHom.ext fun x => (psiR_base x).symm

theorem theta_comp_of : theta.toRingHom.comp (AdjoinRoot.of _) = psiR.toRingHom.comp bZeroQtoRw.toRingHom :=
  RingHom.ext fun x => theta_of x

theorem quad_glue : bZeroQuadWOpenι ≫ bZeroChart1QuadChartι .thirdSlope =
    Spec.map (CommRingCat.ofHom theta.toRingHom) ≫ bZeroChart1QuadChartι .thirdX2 := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, quadChartι_toModified', quadChartι_toModified',
      bZeroQuadWOpenι, ← Category.assoc, ← Category.assoc,
      spec_map_comp_ofHom, spec_map_comp_ofHom, ofR_comp, theta_comp_of]
    have eR : Spec.map (CommRingCat.ofHom (algebraMap (BZeroThirdChartRing .slope) BZeroROverlapQ)) =
        Spec.map (CommRingCat.ofHom bZeroQREquiv.toRingHom) ≫ bZeroQRInclR := by
      rw [bZeroQRInclR, ← Category.assoc, spec_map_ringEquiv_comp_symm', Category.id_comp]
    have eQ : Spec.map (CommRingCat.ofHom bZeroQREquiv.toRingHom) ≫ bZeroQRInclQ =
        Spec.map (CommRingCat.ofHom bZeroQtoRw.toRingHom) := by
      unfold bZeroQRInclQ
      rw [spec_map_comp_ofHom]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (RingHom.ext fun x => bZeroQREquiv_algebraMap x)
    have h := (congrArg (fun f => f ≫ bZeroChart1RawChartι .thirdSlope) eR).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => Spec.map (CommRingCat.ofHom bZeroQREquiv.toRingHom) ≫ f)
          bZeroChart1Raw_pullback_QR.w.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ bZeroChart1RawChartι .thirdX2) eQ))))
    exact (congrArg (fun f => f ≫ bZeroChart1RawChartι .thirdSlope)
      (spec_map_comp_ofHom (algebraMap (BZeroThirdChartRing .slope) BZeroROverlapQ)
        psiR.toRingHom).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => Spec.map (CommRingCat.ofHom psiR.toRingHom) ≫ f) h).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ bZeroChart1RawChartι .thirdX2)
              (spec_map_comp_ofHom bZeroQtoRw.toRingHom psiR.toRingHom)))))
  · rw [Category.assoc, Category.assoc, quadChartι_parameter', quadChartι_parameter',
      bZeroQuadWOpenι, spec_map_comp_ofHom, spec_map_comp_ofHom]
    congr 2
    have h1 := principalParameterHom_comp_algHom
      (IsScalarTower.toAlgHom ℂ BZeroThirdSlopeQuadRing BZeroQuadWOpenRing) (AdjoinRoot.root _)
    have h2 := principalParameterHom_comp_algHom theta (AdjoinRoot.root _)
    rw [theta_root] at h2
    exact h1.trans h2.symm

def toQ : QuadQ →ₐ[ℂ] BZeroResolvedWOpenRing := bZeroQuadWOpenResolutionEquiv.toAlgHom.comp theta

theorem resolved_glue : Spec.map (CommRingCat.ofHom toQ.toRingHom) ≫ bZeroChart1QuadChartι .thirdX2 =
    bZeroResolvedWOpenι ≫ bZeroResToQuadFamily := by
  calc
    _ = bZeroQuadWOpenResolutionIso.hom ≫
        (Spec.map (CommRingCat.ofHom theta.toRingHom) ≫ bZeroChart1QuadChartι .thirdX2) := by
      change _ = Spec.map (CommRingCat.ofHom bZeroQuadWOpenResolutionEquiv.toRingEquiv.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom theta.toRingHom) ≫ _)
      rw [← Category.assoc, spec_map_comp_ofHom]
      rfl
    _ = bZeroQuadWOpenResolutionIso.hom ≫ (bZeroQuadWOpenι ≫ bZeroChart1QuadChartι .thirdSlope) :=
      congrArg (fun f => bZeroQuadWOpenResolutionIso.hom ≫ f) quad_glue.symm
    _ = _ := by rw [← Category.assoc, bZeroQuadWOpenResolutionIso_toQuad, Category.assoc]; rfl

def overlapIso : Spec (CommRingCat.of BZeroResolvedWOpenRing) ≅ BZeroQuadraticQROverlap :=
  bZeroQuadWOpenResolutionIso ≪≫ bZeroQuadQROverlapWOpenIso.symm

@[reassoc]
theorem overlapIso_toR : overlapIso.hom ≫ bZeroQuadQRInclR =
    bZeroResolvedWOpenι ≫ bZeroResToQuadChart := by
  have h : bZeroQuadQROverlapWOpenIso.inv ≫ bZeroQuadQRInclR = bZeroQuadWOpenι := by
    rw [← bZeroQuadQROverlapWOpenIso_toR, Iso.inv_hom_id_assoc]
  change (bZeroQuadWOpenResolutionIso.hom ≫ bZeroQuadQROverlapWOpenIso.inv) ≫ _ = _
  rw [Category.assoc, h, bZeroQuadWOpenResolutionIso_toQuad]

@[reassoc]
theorem overlapIso_toQ : overlapIso.hom ≫ bZeroQuadQRInclQ = Spec.map (CommRingCat.ofHom toQ.toRingHom) := by
  have hc : Spec.map (CommRingCat.ofHom toQ.toRingHom) ≫ bZeroChart1QuadChartι .thirdX2 =
      (bZeroResolvedWOpenι ≫ bZeroResToQuadChart) ≫ bZeroChart1QuadChartι .thirdSlope :=
    resolved_glue.trans (Category.assoc _ _ _).symm
  let f : Spec (CommRingCat.of BZeroResolvedWOpenRing) ⟶ BZeroQuadraticQROverlap :=
    pullback.lift (Spec.map (CommRingCat.ofHom toQ.toRingHom))
      (bZeroResolvedWOpenι ≫ bZeroResToQuadChart) hc
  have hf : overlapIso.hom = f := by
    apply (cancel_mono bZeroQuadQRInclR).mp
    rw [overlapIso_toR]
    exact (pullback.lift_snd _ _ _).symm
  rw [hf]
  exact pullback.lift_fst _ _ _

@[reassoc]
theorem overlapIso_toResolved : overlapIso.hom ≫ bZeroQuadQRInclResolvedR = bZeroResolvedWOpenι := by
  change (bZeroQuadWOpenResolutionIso.hom ≫ bZeroQuadQROverlapWOpenIso.inv) ≫
    (bZeroQuadQROverlapWOpenIso.hom ≫ bZeroQuadWOpenResolutionIso.inv ≫ bZeroResolvedWOpenι) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

end RetainedReesQR
end
end E11Paper1.Chart4
