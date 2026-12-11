module

public import E11Paper1.UnimodularAffineToricChart
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/-!
# A principal boundary is a scheme-theoretic zero fibre

This local statement constructs the base parameter rather than merely
gluing the ideals of its zero loci. It does not claim that these parameters
are compatible on the ambient E11 fan.
-/

/-- Evaluation at a chosen local boundary element defines the base map. -/
def principalParameterHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) : Polynomial R →+* A :=
  Polynomial.eval₂RingHom (algebraMap R A) b

/-- The map between zero loci induced by evaluation of the parameter. -/
def principalZeroFiberHom {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) :
    (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R)}) →+*
      (A ⧸ Ideal.span {b}) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk (Ideal.span {b})).comp (principalParameterHom b)) (by
      intro a ha
      apply RingHom.mem_ker.mp
      refine (Ideal.span_le.mpr ?_) ha
      intro p hp
      have hp' : p = Polynomial.X := Set.mem_singleton_iff.mp hp
      subst p
      simp [principalParameterHom])

/-- Quotienting by the evaluated parameter is the pushout of the base
zero locus. This is the universal property, not only a set-level equation. -/
theorem principalZeroFiber_isPushout {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) :
    IsPushout (CommRingCat.ofHom (principalParameterHom (R := R) b))
      (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial R)})))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))
      (CommRingCat.ofHom (principalZeroFiberHom (R := R) b)) := by
  have hcomm :
      CommRingCat.ofHom (principalParameterHom (R := R) b) ≫
          CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})) =
        CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span {(Polynomial.X : Polynomial R)})) ≫
          CommRingCat.ofHom (principalZeroFiberHom (R := R) b) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change Ideal.Quotient.mk _ (principalParameterHom b p) =
      principalZeroFiberHom b (Ideal.Quotient.mk _ p)
    simp [principalZeroFiberHom]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hcomm) ?_
  refine PushoutCocone.IsColimit.mk hcomm (fun s => ?_) ?_ ?_ ?_
  · exact CommRingCat.ofHom (Ideal.Quotient.lift _ s.inl.hom (by
      intro a ha
      apply RingHom.mem_ker.mp
      refine (Ideal.span_le.mpr ?_) ha
      intro x hx
      have hx' : x = b := Set.mem_singleton_iff.mp hx
      subst x
      have h := congrArg (fun f => f.hom Polynomial.X) s.condition
      change s.inl.hom (principalParameterHom b Polynomial.X) =
        s.inr.hom (Ideal.Quotient.mk _ Polynomial.X) at h
      simpa [principalParameterHom, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.subset_span] using h))
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, Ideal.Quotient.lift_mk]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := congrArg (fun f => f.hom p) s.condition
    change s.inl.hom (principalParameterHom b p) =
      s.inr.hom (Ideal.Quotient.mk _ p) at h
    simpa [CommRingCat.hom_comp, principalZeroFiberHom] using h
  · intro s m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := congrArg (fun f => f.hom a) hm
    change m.hom (Ideal.Quotient.mk _ a) = s.inl.hom a at h
    simpa using h

/-- The principal closed subscheme is the literal scheme-theoretic fibre
over the base zero locus. -/
theorem principalZeroFiber_isPullback {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))))
      (Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := R) b)))
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b)))
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R)})))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (principalZeroFiber_isPushout b)

/-- The distinguished boundary of every unimodular toric chart is a
scheme-theoretic zero fibre of its explicitly constructed local parameter. -/
theorem unimodularAffineToricBoundary_isZeroFiber
    (R : Type u) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    IsPullback (unimodularAffineToricBoundaryι R A hA)
      (Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := R)
        (unimodularAffineToricBoundaryElement R A hA))))
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (unimodularAffineToricBoundaryElement R A hA))))
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R)})))) :=
  principalZeroFiber_isPullback _

end

end E11Paper1
