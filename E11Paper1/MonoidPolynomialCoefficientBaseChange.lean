module

public import E11Paper1.AffineIdealBaseChange
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-! The exact finite coefficient-pin quotient of a monoid algebra represents
its actual affine coefficient pullback. No radical or reduction is used. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
namespace MonoidPolynomialCoefficientBaseChange
variable {K R M ι : Type} [CommRing K] [CommRing R] [Algebra K R] [AddCommMonoid M]
  (x : ι → M) (g : MvPolynomial ι K →ₐ[K] R)
abbrev Ambient := AddMonoidAlgebra R M

def sourceBase : MvPolynomial ι K →+* AddMonoidAlgebra K M :=
  (MvPolynomial.aeval (fun j => AddMonoidAlgebra.single (x j) 1)).toRingHom

def relation (j : ι) : Ambient (R := R) (M := M) :=
  AddMonoidAlgebra.single (x j) 1 - algebraMap R _ (g (MvPolynomial.X j))
def pinIdeal : Ideal (Ambient (R := R) (M := M)) := Ideal.span (Set.range (relation x g))
abbrev Target := Ambient (R := R) (M := M) ⧸ pinIdeal x g

def fromSource : AddMonoidAlgebra K M →+* Target x g :=
  (Ideal.Quotient.mk _).comp (AddMonoidAlgebra.mapRingHom M (algebraMap K R))
def scalar : R →+* Target x g := (Ideal.Quotient.mk _).comp (algebraMap R _)

theorem fromSource_single (m : M) (a : K) : fromSource x g (AddMonoidAlgebra.single m a) =
    Ideal.Quotient.mk _ (AddMonoidAlgebra.single m (algebraMap K R a)) := by
  simp [fromSource, AddMonoidAlgebra.mapRingHom]

theorem coefficient_square : (fromSource x g).comp (sourceBase x) = (scalar x g).comp g.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, sourceBase, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_C]
    change fromSource x g (AddMonoidAlgebra.single 0 a) = scalar x g (g (algebraMap K _ a))
    rw [g.commutes]
    exact fromSource_single x g 0 a
  · intro j
    simp only [RingHom.comp_apply, sourceBase, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    rw [fromSource_single, map_one]
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk _ (AddMonoidAlgebra.single (x j) 1) -
      Ideal.Quotient.mk _ (algebraMap R _ (g (MvPolynomial.X j))) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)

def rawDesc (s : PushoutCocone (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom)) :
    Ambient (R := R) (M := M) →+* s.pt :=
  AddMonoidAlgebra.liftNCRingHom s.inr.hom
    (s.inl.hom.toMonoidHom.comp (AddMonoidAlgebra.of K M)) (fun _ _ => Commute.all _ _)

theorem rawDesc_single (s : PushoutCocone (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom))
    (m : M) (a : R) : rawDesc x g s (AddMonoidAlgebra.single m a) =
      s.inr.hom a * s.inl.hom (AddMonoidAlgebra.single m 1) := by
  rw [rawDesc, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem rawDesc_scalar (s : PushoutCocone (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom))
    (a : R) : rawDesc x g s (algebraMap R _ a) = s.inr.hom a := by
  change rawDesc x g s (AddMonoidAlgebra.single 0 a) = _
  rw [rawDesc_single]
  simp only [← AddMonoidAlgebra.one_def, map_one, mul_one]

theorem rawDesc_source (s : PushoutCocone (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom)) :
    (rawDesc x g s).comp (AddMonoidAlgebra.mapRingHom M (algebraMap K R)) = s.inl.hom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
    change rawDesc x g s (algebraMap R _ (algebraMap K R a)) = _
    rw [rawDesc_scalar]
    have h := congrArg (fun f => f.hom (MvPolynomial.C a)) s.condition
    change s.inl.hom (sourceBase x (MvPolynomial.C a)) = s.inr.hom (g (MvPolynomial.C a)) at h
    simp only [sourceBase, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C] at h
    change s.inl.hom (AddMonoidAlgebra.single 0 a) = s.inr.hom (g (algebraMap K _ a)) at h
    rw [g.commutes] at h
    exact h.symm
  · intro m
    simp only [RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, map_one, rawDesc_single, one_mul]

def desc (s : PushoutCocone (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom)) : Target x g →+* s.pt :=
  Ideal.Quotient.lift _ (rawDesc x g s) (by
    change pinIdeal x g ≤ RingHom.ker (rawDesc x g s)
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change rawDesc x g s (relation x g j) = 0
    rw [relation, map_sub, rawDesc_single, map_one, one_mul, rawDesc_scalar]
    have h := congrArg (fun f => f.hom (MvPolynomial.X j)) s.condition
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      sourceBase, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
      sub_eq_zero] using h)

theorem isPushout : IsPushout (CommRingCat.ofHom (sourceBase x)) (CommRingCat.ofHom g.toRingHom)
    (CommRingCat.ofHom (fromSource x g)) (CommRingCat.ofHom (scalar x g)) := by
  have hc : CommRingCat.ofHom (sourceBase x) ≫ CommRingCat.ofHom (fromSource x g) =
      CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (scalar x g) := by
    exact CommRingCat.hom_ext (coefficient_square x g)
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc) ?_
  refine PushoutCocone.IsColimit.mk hc (fun s => CommRingCat.ofHom (desc x g s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    change (desc x g s).comp (fromSource x g) = _
    rw [fromSource, ← RingHom.comp_assoc, desc, Ideal.Quotient.lift_comp_mk]
    exact rawDesc_source x g s
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change desc x g s (Ideal.Quotient.mk _ (algebraMap R _ a)) = _
    rw [desc, Ideal.Quotient.lift_mk, rawDesc_scalar]
  · intro s m hm hn
    apply CommRingCat.hom_ext
    have he : m.hom.comp (Ideal.Quotient.mk (pinIdeal x g)) = rawDesc x g s := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro a
        have h := congrArg (fun f => f.hom a) hn
        change m.hom (scalar x g a) = s.inr.hom a at h
        change m.hom (Ideal.Quotient.mk _ (algebraMap R _ a)) = rawDesc x g s (algebraMap R _ a)
        rw [rawDesc_scalar]
        exact h
      · intro z
        have h := congrArg (fun f => f.hom (AddMonoidAlgebra.single z 1)) hm
        change m.hom (fromSource x g (AddMonoidAlgebra.single z 1)) = s.inl.hom (AddMonoidAlgebra.single z 1) at h
        rw [fromSource_single, map_one] at h
        simpa only [RingHom.comp_apply, rawDesc_single, map_one, one_mul] using h
    apply RingHom.ext
    intro q
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (RingHom.congr_fun he a).trans (Ideal.Quotient.lift_mk _ _ _).symm

theorem isPullback : IsPullback (Spec.map (CommRingCat.ofHom (fromSource x g)))
    (Spec.map (CommRingCat.ofHom (scalar x g))) (Spec.map (CommRingCat.ofHom (sourceBase x)))
    (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout x g)

end MonoidPolynomialCoefficientBaseChange
end
end E11Paper1
