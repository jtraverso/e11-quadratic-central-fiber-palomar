module

public import E11Paper1.D1AffinePencilOpen
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
attribute [local instance] Polynomial.algebra
set_option synthInstance.maxHeartbeats 200000

/-! Localization of the ORIGINAL polynomial quotient at a coefficient.
The coefficient equivalence and its FULL source-map identity are required;
both are constructed for the original toric faces in the consumer. -/

variable {R S : Type} [CommRing R] [CommRing S]

def polynomialFaceAmbientEquiv (x : R) (e : Localization.Away x ≃+* S) :
    Localization.Away (C x) ≃+* S[X] :=
  (rawPencilAmbientEquiv x).toRingEquiv.trans (Polynomial.mapEquiv e)

theorem polynomialFaceAmbientEquiv_map
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (f : R[X]) :
    polynomialFaceAmbientEquiv x e (algebraMap R[X] (Localization.Away (C x)) f) =
      f.map g := by
  change (Polynomial.mapEquiv e)
    (rawPencilAmbientEquiv x (algebraMap R[X] (Localization.Away (C x)) f)) = _
  rw [rawPencilAmbientEquiv_map]
  change (f.map (algebraMap R (Localization.Away x))).map e.toRingHom = _
  rw [Polynomial.map_map, he]

theorem polynomialFaceAmbientIdeal_map
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (p : R[X]) :
    Ideal.span (Set.singleton (p.map g)) =
      ((Ideal.span (Set.singleton p)).map (algebraMap R[X] (Localization.Away (C x)))).map
        (polynomialFaceAmbientEquiv x e).toRingHom := by
  rw [Ideal.map_span, Ideal.map_span]
  let a := algebraMap R[X] (Localization.Away (C x))
  let b := (polynomialFaceAmbientEquiv x e).toRingHom
  apply congrArg Ideal.span
  calc
    _ = {b (a p)} := congrArg Set.singleton (polynomialFaceAmbientEquiv_map g x e he p).symm
    _ = Set.image b {a p} := Set.image_singleton.symm
    _ = Set.image b (Set.image a {p}) := congrArg (Set.image b) Set.image_singleton.symm

abbrev PolynomialQuotientFaceOpen (p : R[X]) (x : R) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {p}) (C x))

abbrev PolynomialFaceQuotient (g : R →+* S) (p : R[X]) :=
  S[X] ⧸ Ideal.span {p.map g}

def polynomialQuotientFaceEquiv
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (p : R[X]) :
    PolynomialQuotientFaceOpen p x ≃+* PolynomialFaceQuotient g p :=
  (localizationQuotientRingEquiv R[X] (Ideal.span {p}) (C x)).trans
    (Ideal.quotientEquiv _ _ (polynomialFaceAmbientEquiv x e)
      (polynomialFaceAmbientIdeal_map g x e he p))

theorem polynomialQuotientFaceEquiv_mk
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g)
    (p f : R[X]) :
    polynomialQuotientFaceEquiv g x e he p
      (algebraMap (R[X] ⧸ Ideal.span {p}) (PolynomialQuotientFaceOpen p x)
        (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk _ (f.map g) := by
  change Ideal.quotientEquiv _ _ (polynomialFaceAmbientEquiv x e)
    (polynomialFaceAmbientIdeal_map g x e he p)
    (localizationQuotientRingEquiv R[X] (Ideal.span {p}) (C x)
      (algebraMap (R[X] ⧸ Ideal.span {p}) (PolynomialQuotientFaceOpen p x)
        (Ideal.Quotient.mk _ f))) = _
  let eQ := Ideal.quotientEquiv _ _ (polynomialFaceAmbientEquiv x e)
    (polynomialFaceAmbientIdeal_map g x e he p)
  refine (congrArg eQ (localizationQuotientRingEquiv_mk R[X] _ (C x) f)).trans ?_
  exact (Ideal.quotientEquiv_mk _ _ (polynomialFaceAmbientEquiv x e)
    (polynomialFaceAmbientIdeal_map g x e he p) _).trans
      (congrArg (Ideal.Quotient.mk _) (polynomialFaceAmbientEquiv_map g x e he f))

theorem polynomialQuotientFaceEquiv_parameter
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (p : R[X]) :
    polynomialQuotientFaceEquiv g x e he p
      (algebraMap (R[X] ⧸ Ideal.span {p}) (PolynomialQuotientFaceOpen p x)
        (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X := by
  rw [polynomialQuotientFaceEquiv_mk, Polynomial.map_X]

def polynomialQuotientToFaceHom
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (p : R[X]) :
    (R[X] ⧸ Ideal.span {p}) →+* PolynomialFaceQuotient g p :=
  (polynomialQuotientFaceEquiv g x e he p).toRingHom.comp
    (algebraMap (R[X] ⧸ Ideal.span {p}) (PolynomialQuotientFaceOpen p x))

theorem polynomialQuotientToFaceHom_mk
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g)
    (p f : R[X]) :
    polynomialQuotientToFaceHom g x e he p (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map g) :=
  polynomialQuotientFaceEquiv_mk g x e he p f

theorem polynomialQuotientToFaceHom_isOpenImmersion
    (g : R →+* S) (x : R) (e : Localization.Away x ≃+* S)
    (he : e.toRingHom.comp (algebraMap R (Localization.Away x)) = g) (p : R[X]) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (polynomialQuotientToFaceHom g x e he p))) := by
  unfold polynomialQuotientToFaceHom
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  haveI : IsIso (CommRingCat.ofHom
      (polynomialQuotientFaceEquiv g x e he p).toRingHom) :=
    inferInstanceAs (IsIso (polynomialQuotientFaceEquiv g x e he p).toCommRingCatIso.hom)
  infer_instance

end
end E11Paper1
