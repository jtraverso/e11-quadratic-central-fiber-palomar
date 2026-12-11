module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {R A : Type} [CommRing R] [CommRing A]

def idealQuotientBaseChangeHom (ρ : R →+* A) (J : Ideal R) (I : Ideal A)
    (h : J ≤ Ideal.comap ρ I) : R ⧸ J →+* A ⧸ I :=
  Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp ρ) (by
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hr))

@[simp] theorem idealQuotientBaseChangeHom_mk (ρ : R →+* A) (J : Ideal R) (I : Ideal A)
    (h : J ≤ Ideal.comap ρ I) (r : R) :
    idealQuotientBaseChangeHom ρ J I h (Ideal.Quotient.mk J r) = Ideal.Quotient.mk I (ρ r) :=
  Ideal.Quotient.lift_mk _ _ _

/-- The quotient with the extended ideal satisfies the actual base-change
universal property. The ideal equality is retained explicitly. -/
theorem idealQuotientBaseChange_isPushout (ρ : R →+* A) (J : Ideal R) (I : Ideal A)
    (h : J ≤ Ideal.comap ρ I) (heq : Ideal.map ρ J = I) :
    IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom (Ideal.Quotient.mk J))
      (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (idealQuotientBaseChangeHom ρ J I h)) := by
  have hc : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        CommRingCat.ofHom (idealQuotientBaseChangeHom ρ J I h) := by
    ext r
    exact (idealQuotientBaseChangeHom_mk ρ J I h r).symm
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc) ?_
  refine PushoutCocone.IsColimit.mk hc (fun s => ?_) ?_ ?_ ?_
  · refine CommRingCat.ofHom (Ideal.Quotient.lift I s.inl.hom ?_)
    rw [← heq]
    change Ideal.map ρ J ≤ RingHom.ker s.inl.hom
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    have hh := congrArg (fun f => f.hom r) s.condition
    change s.inl.hom (ρ r) = s.inr.hom (Ideal.Quotient.mk J r) at hh
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero] at hh
    exact hh
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, Ideal.Quotient.lift_mk]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hh := congrArg (fun f => f.hom r) s.condition
    change s.inl.hom (ρ r) = s.inr.hom (Ideal.Quotient.mk J r) at hh
    simpa [CommRingCat.hom_comp] using hh
  · intro s m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hh := congrArg (fun f => f.hom a) hm
    change m.hom (Ideal.Quotient.mk I a) = s.inl.hom a at hh
    simpa using hh

theorem idealQuotientBaseChange_isPullback (ρ : R →+* A) (J : Ideal R) (I : Ideal A)
    (h : J ≤ Ideal.comap ρ I) (heq : Ideal.map ρ J = I) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (idealQuotientBaseChangeHom ρ J I h)))
      (Spec.map (CommRingCat.ofHom ρ)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (idealQuotientBaseChange_isPushout ρ J I h heq)

end
end E11Paper1
