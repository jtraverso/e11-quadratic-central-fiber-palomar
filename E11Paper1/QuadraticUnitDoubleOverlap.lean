module

public import E11Paper1.QuadraticSemilinearInvolution
public import Mathlib.RingTheory.Polynomial.Quotient

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {R : Type} [CommRing R]

theorem quadraticSplitFactors_coprime (w : Rˣ) [Invertible (2 : R)] :
    IsCoprime (Ideal.span {X - C (w : R)}) (Ideal.span {X - C (-(w : R))}) := by
  apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
  apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
  convert (isUnit_of_invertible (2 : R)).mul w.isUnit using 1
  ring

theorem quadraticSplitIdeal (q : R) (w : Rˣ) (hw : (w : R) ^ 2 = q) :
    Ideal.span {X ^ 2 - C q} =
      Ideal.span {X - C (w : R)} * Ideal.span {X - C (-(w : R))} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  congr 1
  rw [← hw, map_pow, map_neg]
  ring

/-- A quadratic equation with a chosen unit root splits into its two sheets
when two is invertible. No field or reducedness hypothesis is required. -/
def quadraticSplitEquiv (q : R) (w : Rˣ) (hw : (w : R) ^ 2 = q) [Invertible (2 : R)] :
    QuadraticEquationAlgebra q ≃+* R × R :=
  (Ideal.quotEquivOfEq (quadraticSplitIdeal q w hw)).trans
    ((Ideal.quotientMulEquivQuotientProd _ _ (quadraticSplitFactors_coprime w)).trans
      (RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv (w : R)).toRingEquiv
        (Polynomial.quotientSpanXSubCAlgEquiv (-(w : R))).toRingEquiv))

theorem quadraticSplitEquiv_mk (q : R) (w : Rˣ) (hw : (w : R) ^ 2 = q)
    [Invertible (2 : R)] (p : Polynomial R) :
    quadraticSplitEquiv q w hw (AdjoinRoot.mk _ p) = (p.eval (w : R), p.eval (-(w : R))) := by
  apply Prod.ext <;>
    simp [quadraticSplitEquiv, Ideal.quotientMulEquivQuotientProd_fst,
      Ideal.quotientMulEquivQuotientProd_snd, AdjoinRoot.mk] <;> rfl

@[simp] theorem quadraticSplitEquiv_of (q : R) (w : Rˣ) (hw : (w : R) ^ 2 = q)
    [Invertible (2 : R)] (a : R) :
    quadraticSplitEquiv q w hw (AdjoinRoot.of _ a) = (a, a) := by
  change quadraticSplitEquiv q w hw (AdjoinRoot.mk _ (C a)) = _
  rw [quadraticSplitEquiv_mk]
  simp

@[simp] theorem quadraticSplitEquiv_root (q : R) (w : Rˣ) (hw : (w : R) ^ 2 = q)
    [Invertible (2 : R)] :
    quadraticSplitEquiv q w hw (AdjoinRoot.root _) = ((w : R), -(w : R)) := by
  change quadraticSplitEquiv q w hw (AdjoinRoot.mk _ X) = _
  rw [quadraticSplitEquiv_mk]
  simp

variable (u : Rˣ) [Invertible (2 : R)]

def quadraticUnitCoverInvertibleTwo : Invertible (2 : QuadraticUnitCover u) :=
  (show IsUnit (2 : QuadraticUnitCover u) from by
    have h := (isUnit_of_invertible (2 : R)).map (algebraMap R (QuadraticUnitCover u))
    rw [map_ofNat] at h
    exact h).invertible

/-- Coordinate algebra of the double overlap of the unit-root cover. -/
def quadraticUnitDoubleOverlapEquiv :
    QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) (u : R)) ≃+*
      QuadraticUnitCover u × QuadraticUnitCover u := by
  letI := quadraticUnitCoverInvertibleTwo u
  exact quadraticSplitEquiv _ (quadraticUnitCoverRootUnit u) (quadraticUnitCoverRootUnit_sq u)

@[simp] theorem quadraticUnitDoubleOverlapEquiv_of (a : QuadraticUnitCover u) :
    quadraticUnitDoubleOverlapEquiv u (AdjoinRoot.of _ a) = (a, a) := by
  letI := quadraticUnitCoverInvertibleTwo u
  exact quadraticSplitEquiv_of _ (quadraticUnitCoverRootUnit u) (quadraticUnitCoverRootUnit_sq u) a

@[simp] theorem quadraticUnitDoubleOverlapEquiv_root :
    quadraticUnitDoubleOverlapEquiv u (AdjoinRoot.root _) =
      (AdjoinRoot.root (quadraticUnitPolynomial u), -AdjoinRoot.root (quadraticUnitPolynomial u)) := by
  letI := quadraticUnitCoverInvertibleTwo u
  unfold quadraticUnitDoubleOverlapEquiv
  rw [quadraticSplitEquiv_root]
  simp only [quadraticUnitCoverRootUnit, IsUnit.unit_spec]

/-- The second projection is identity on one sheet and the deck involution
on the other. This verifies the actual overlap maps, not just the ring type. -/
theorem quadraticUnitDoubleOverlapEquiv_second (x : QuadraticUnitCover u) :
    quadraticUnitDoubleOverlapEquiv u
      (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) (u : R) x) =
        (x, quadraticUnitDeckEquiv u x) := by
  have h : (quadraticUnitDoubleOverlapEquiv u).toRingHom.comp
      (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) (u : R)) =
      (RingHom.id (QuadraticUnitCover u)).prod (quadraticUnitDeckEquiv u).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change quadraticUnitDoubleOverlapEquiv u
        (quadraticEquationBaseChangeHom _ _ (AdjoinRoot.of _ a)) =
          (AdjoinRoot.of _ a, quadraticUnitDeckEquiv u (AdjoinRoot.of _ a))
      rw [quadraticEquationBaseChangeHom_of, quadraticUnitDoubleOverlapEquiv_of]
      exact Prod.ext rfl ((quadraticUnitDeckEquiv u).commutes a).symm
    · change quadraticUnitDoubleOverlapEquiv u
        (quadraticEquationBaseChangeHom _ _ (AdjoinRoot.root _)) =
          (AdjoinRoot.root _, quadraticUnitDeckEquiv u (AdjoinRoot.root _))
      rw [quadraticEquationBaseChangeHom_root, quadraticUnitDoubleOverlapEquiv_root,
        quadraticUnitDeckEquiv_root]
  exact RingHom.congr_fun h x

/-- The categorical self-intersection of the cover, identified with the
spectrum of two copies of its coordinate ring. -/
def quadraticUnitDoubleOverlapIso :
    pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) ≅
      Spec (CommRingCat.of (QuadraticUnitCover u × QuadraticUnitCover u)) :=
  (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) (u : R)).isoPullback.symm ≪≫
    (Scheme.Spec.mapIso (quadraticUnitDoubleOverlapEquiv u).toCommRingCatIso.op).symm

theorem quadraticUnitDoubleOverlapIso_inv_fst :
    (quadraticUnitDoubleOverlapIso u).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        ((RingHom.id (QuadraticUnitCover u)).prod (RingHom.id (QuadraticUnitCover u)))) := by
  let e : Spec (CommRingCat.of (QuadraticEquationAlgebra
      (algebraMap R (QuadraticUnitCover u) (u : R)))) ≅
      pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) :=
    (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) (u : R)).isoPullback
  change (Spec.map (CommRingCat.ofHom (quadraticUnitDoubleOverlapEquiv u).toRingHom) ≫
    e.hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc]
  have h := (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) (u : R)).isoPullback_hom_fst
  change e.hom ≫
    pullback.fst (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) at h
  rw [h]
  change Spec.map (CommRingCat.ofHom (quadraticUnitDoubleOverlapEquiv u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) = _
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticUnitDoubleOverlapEquiv_of u

theorem quadraticUnitDoubleOverlapIso_inv_snd :
    (quadraticUnitDoubleOverlapIso u).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        ((RingHom.id (QuadraticUnitCover u)).prod (quadraticUnitDeckEquiv u).toRingHom)) := by
  let e : Spec (CommRingCat.of (QuadraticEquationAlgebra
      (algebraMap R (QuadraticUnitCover u) (u : R)))) ≅
      pullback (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) :=
    (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) (u : R)).isoPullback
  change (Spec.map (CommRingCat.ofHom (quadraticUnitDoubleOverlapEquiv u).toRingHom) ≫
    e.hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc]
  have h := (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) (u : R)).isoPullback_hom_snd
  change e.hom ≫
    pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u) =
      Spec.map (CommRingCat.ofHom
        (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) (u : R))) at h
  rw [h]
  change Spec.map (CommRingCat.ofHom (quadraticUnitDoubleOverlapEquiv u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) (u : R))) = _
  rw [← Spec.map_comp]
  apply congrArg (fun g => Spec.map g)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact quadraticUnitDoubleOverlapEquiv_second u

end
end E11Paper1
