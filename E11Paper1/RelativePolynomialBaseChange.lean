module

public import E11Paper1.AffineIdealBaseChange
public import E11Paper1.OriginalSmoothCoveredFaceNormalization

@[expose] public section

/-! Exact coefficient change for a quotient polynomial chart with a specified
polynomial base map. The quotient below represents the categorical pullback;
it is not assumed to identify an existing source. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
universe u
namespace RelativePolynomialBaseChange
variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
  {ι κ : Type u} (F : MvPolynomial ι K) (x : κ → MvPolynomial ι K)
  (g : MvPolynomial κ K →ₐ[K] R)

abbrev Source := MvPolynomial ι K ⧸ Ideal.span {F}
def sourceBase : MvPolynomial κ K →+* Source F :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.aeval x).toRingHom

def relations : Set (MvPolynomial ι R) :=
  insert (MvPolynomial.map (algebraMap K R) F)
    (Set.range (fun j : κ => MvPolynomial.map (algebraMap K R) (x j) - MvPolynomial.C (g (MvPolynomial.X j))))
def equationIdeal : Ideal (MvPolynomial ι R) := Ideal.span (relations F x g)
abbrev Target := MvPolynomial ι R ⧸ equationIdeal F x g

theorem relation_mem : MvPolynomial.map (algebraMap K R) F ∈ equationIdeal F x g :=
  Ideal.subset_span (Set.mem_insert _ _)
theorem pin_mem (j : κ) : MvPolynomial.map (algebraMap K R) (x j) -
    MvPolynomial.C (g (MvPolynomial.X j)) ∈ equationIdeal F x g :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

def fromSource : Source F →+* Target F x g :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap K R))) (by
    change Ideal.span {F} ≤ RingHom.ker ((Ideal.Quotient.mk (equationIdeal F x g)).comp
      (MvPolynomial.map (algebraMap K R)))
    apply Ideal.span_le.mpr
    intro p hp
    have hpf : p = F := Set.mem_singleton_iff.mp hp
    rw [hpf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (relation_mem F x g))
def scalar : R →+* Target F x g := (Ideal.Quotient.mk _).comp MvPolynomial.C

theorem fromSource_mk (p : MvPolynomial ι K) :
    fromSource F x g (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K R) p) :=
  Ideal.Quotient.lift_mk _ _ _

theorem coefficient_square : (fromSource F x g).comp (sourceBase F x) = (scalar F x g).comp g.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [sourceBase, fromSource_mk, scalar]
  · intro j
    simp only [RingHom.comp_apply, sourceBase, scalar, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    change fromSource F x g (Ideal.Quotient.mk _ (x j)) = Ideal.Quotient.mk _ (MvPolynomial.C (g (MvPolynomial.X j)))
    rw [fromSource_mk]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (pin_mem F x g j)

def rawDesc (s : PushoutCocone (CommRingCat.ofHom (sourceBase F x)) (CommRingCat.ofHom g.toRingHom)) :
    MvPolynomial ι R →+* s.pt :=
  MvPolynomial.eval₂Hom s.inr.hom (fun i => s.inl.hom (Ideal.Quotient.mk (Ideal.span {F}) (MvPolynomial.X i)))

theorem rawDesc_map (s : PushoutCocone (CommRingCat.ofHom (sourceBase F x)) (CommRingCat.ofHom g.toRingHom))
    (p : MvPolynomial ι K) :
    rawDesc F x g s (MvPolynomial.map (algebraMap K R) p) = s.inl.hom (Ideal.Quotient.mk _ p) := by
  have h : (rawDesc F x g s).comp (MvPolynomial.map (algebraMap K R)) =
      s.inl.hom.comp (Ideal.Quotient.mk (Ideal.span {F})) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hh := congrArg (fun t => t.hom (MvPolynomial.C c)) s.condition
      change s.inl.hom (sourceBase F x (MvPolynomial.C c)) = s.inr.hom (g (MvPolynomial.C c)) at hh
      simpa [rawDesc, sourceBase] using hh.symm
    · intro i
      simp [rawDesc]
  exact RingHom.congr_fun h p

def desc (s : PushoutCocone (CommRingCat.ofHom (sourceBase F x)) (CommRingCat.ofHom g.toRingHom)) :
    Target F x g →+* s.pt :=
  Ideal.Quotient.lift _ (rawDesc F x g s) (by
    change equationIdeal F x g ≤ RingHom.ker (rawDesc F x g s)
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · change rawDesc F x g s (MvPolynomial.map (algebraMap K R) F) = 0
      rw [rawDesc_map, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F)), map_zero]
    · obtain ⟨j, rfl⟩ := hp
      change rawDesc F x g s (MvPolynomial.map (algebraMap K R) (x j) -
        MvPolynomial.C (g (MvPolynomial.X j))) = 0
      rw [map_sub, rawDesc_map]
      have hh := congrArg (fun t => t.hom (MvPolynomial.X j)) s.condition
      change s.inl.hom (sourceBase F x (MvPolynomial.X j)) = s.inr.hom (g (MvPolynomial.X j)) at hh
      simpa [rawDesc, sourceBase] using sub_eq_zero.mpr hh)

theorem pushout : IsPushout (CommRingCat.ofHom (sourceBase F x)) (CommRingCat.ofHom g.toRingHom)
    (CommRingCat.ofHom (fromSource F x g)) (CommRingCat.ofHom (scalar F x g)) := by
  have hc : CommRingCat.ofHom (sourceBase F x) ≫ CommRingCat.ofHom (fromSource F x g) =
      CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (scalar F x g) := by
    apply CommRingCat.hom_ext
    exact coefficient_square F x g
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc) ?_
  refine PushoutCocone.IsColimit.mk hc (fun s => CommRingCat.ofHom (desc F x g s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change desc F x g s (fromSource F x g (Ideal.Quotient.mk _ p)) = s.inl.hom (Ideal.Quotient.mk _ p)
    rw [fromSource_mk, desc, Ideal.Quotient.lift_mk]
    exact rawDesc_map F x g s p
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change desc F x g s (Ideal.Quotient.mk _ (MvPolynomial.C r)) = s.inr.hom r
    rw [desc, Ideal.Quotient.lift_mk]
    simp [rawDesc]
  · intro s m hm hn
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change m.hom (Ideal.Quotient.mk _ p) = desc F x g s (Ideal.Quotient.mk _ p)
    rw [desc, Ideal.Quotient.lift_mk]
    have h : m.hom.comp (Ideal.Quotient.mk (equationIdeal F x g)) = rawDesc F x g s := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have hh := congrArg (fun t => t.hom r) hn
        simpa [CommRingCat.hom_comp, scalar, rawDesc] using hh
      · intro i
        have hh := congrArg (fun t => t.hom (Ideal.Quotient.mk (Ideal.span {F}) (MvPolynomial.X i))) hm
        simpa [CommRingCat.hom_comp, fromSource_mk, rawDesc] using hh
    exact RingHom.congr_fun h p

/-- The presentation is identified with the actual affine pullback and both projections. -/
theorem isPullback : IsPullback
    (Spec.map (CommRingCat.ofHom (fromSource F x g))) (Spec.map (CommRingCat.ofHom (scalar F x g)))
    (Spec.map (CommRingCat.ofHom (sourceBase F x))) (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (pushout F x g)

def pullbackIso : Spec (CommRingCat.of (Target F x g)) ≅
    pullback (Spec.map (CommRingCat.ofHom (sourceBase F x))) (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
  (isPullback F x g).isoPullback

@[reassoc]
theorem pullbackIso_fst : (pullbackIso F x g).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (fromSource F x g)) := (isPullback F x g).isoPullback_hom_fst
@[reassoc]
theorem pullbackIso_snd : (pullbackIso F x g).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (scalar F x g)) := (isPullback F x g).isoPullback_hom_snd

end RelativePolynomialBaseChange
end
end E11Paper1
