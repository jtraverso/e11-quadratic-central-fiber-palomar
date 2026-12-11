module

public import E11Paper1.QuadraticInfinitesimalRootCover

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
  [Invertible (2 : K)] (u : Rˣ)

/-- Formal smoothness descends from a unit-root cover. The test cover and
the invariant infinitesimal lift are constructed, not assumed. -/
theorem quadraticUnitCover_formallySmooth_descend
    [Algebra.FormallySmooth K (QuadraticUnitCover u)] : Algebra.FormallySmooth K R := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro Q _ _ I hI f
  have htwoQ : IsUnit (2 : Q) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : K)).map (algebraMap K Q)
  letI := htwoQ.invertible
  obtain ⟨v0, hv0⟩ := Ideal.Quotient.mk_surjective (f (u : R))
  have hv0unit : IsUnit v0 :=
    (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2, hI⟩)).mp
      (hv0.symm ▸ u.isUnit.map f.toRingHom)
  let v : Qˣ := hv0unit.unit
  have hv : Ideal.Quotient.mk I (v : Q) = f (u : R) := by
    rw [show (v : Q) = v0 from hv0unit.unit_spec]
    exact hv0
  let v' : (Q ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom v
  let T := QuadraticUnitCover v
  let T' := QuadraticUnitCover v'
  let F : QuadraticUnitCover u →+* T' :=
    AdjoinRoot.lift ((algebraMap (Q ⧸ I) T').comp f.toRingHom)
      (AdjoinRoot.root (quadraticUnitPolynomial v')) (by
        change (X ^ 2 - C (u : R)).eval₂
          ((algebraMap (Q ⧸ I) T').comp f.toRingHom)
          (AdjoinRoot.root (quadraticUnitPolynomial v')) = 0
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, sub_eq_zero]
        change AdjoinRoot.root (quadraticUnitPolynomial v') ^ 2 =
          algebraMap (Q ⧸ I) T' (f (u : R))
        rw [← hv]
        exact quadraticUnitCover_root_sq v')
  have Fcoeff (a : R) : F (algebraMap R (QuadraticUnitCover u) a) =
      algebraMap (Q ⧸ I) T' (f a) := AdjoinRoot.lift_of _
  let Falg : QuadraticUnitCover u →ₐ[K] T' :=
    { F with
      commutes' a := by
        change F (algebraMap R (QuadraticUnitCover u) (algebraMap K R a)) = _
        rw [Fcoeff, f.commutes]
        rfl }
  let reduction : T →+* T' := quadraticUnitCoverQuotientMap v I
  let reductionalg : T →ₐ[K] T' :=
    { reduction with
      commutes' a := by
        change quadraticUnitCoverQuotientMap v I
          (algebraMap Q T (algebraMap K Q a)) = _
        rw [quadraticUnitCoverQuotientMap_coefficient]
        rfl }
  have hsurj : Function.Surjective reductionalg := quadraticUnitCoverQuotientMap_surjective v I
  have hker : (RingHom.ker reduction) ^ 2 = ⊥ := quadraticUnitCoverQuotientMap_kernel_sq_zero v I hI
  let g : QuadraticUnitCover u →ₐ[K] T :=
    Algebra.FormallySmooth.liftOfSurjective Falg reductionalg hsurj ⟨2, hker⟩
  let g0 : R →ₐ[K] T := g.comp (IsScalarTower.toAlgHom K R (QuadraticUnitCover u))
  have hg0 (a : R) : reduction (g0 a) = algebraMap (Q ⧸ I) T' (f a) := by
    change reductionalg (g (algebraMap R (QuadraticUnitCover u) a)) = _
    exact (Algebra.FormallySmooth.liftOfSurjective_apply Falg reductionalg hsurj ⟨2, hker⟩
      (algebraMap R (QuadraticUnitCover u) a)).trans (Fcoeff a)
  have hf (a : R) : g0 a - quadraticUnitDeckEquiv v (g0 a) ∈ RingHom.ker reduction := by
    change reduction (g0 a - quadraticUnitDeckEquiv v (g0 a)) = 0
    rw [map_sub]
    change reduction (g0 a) - quadraticUnitCoverQuotientMap v I
      (quadraticUnitDeckEquiv v (g0 a)) = 0
    rw [quadraticUnitCoverQuotientMap_deck, hg0, (quadraticUnitDeckEquiv v').commutes, sub_self]
  have htwoT : IsUnit (2 : T) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : Q)).map (algebraMap Q T)
  letI := htwoT.invertible
  let l : R →+* quadraticFixedSubring (quadraticUnitDeckEquiv v).toRingEquiv :=
    squareZeroInvariantLift (RingHom.ker reduction) hker (quadraticUnitDeckEquiv v).toRingEquiv
      (quadraticUnitDeckEquiv_involutive v) g0.toRingHom hf
  let d : R →+* Q := (quadraticUnitCoverFixedCoefficientEquiv v).symm.toRingHom.comp l
  have hd (a : R) : algebraMap Q T (d a) =
      ⅟ (2 : T) * (g0 a + quadraticUnitDeckEquiv v (g0 a)) := by
    have h := (quadraticUnitCoverFixedCoefficientEquiv v).apply_symm_apply (l a)
    exact congrArg Subtype.val h
  have hdground (a : K) : d (algebraMap K R a) = algebraMap K Q a := by
    apply quadraticUnitCover_coefficient_injective v
    rw [hd]
    change ⅟ (2 : T) * (g0 (algebraMap K R a) +
      quadraticUnitDeckEquiv v (g0 (algebraMap K R a))) = algebraMap K T a
    rw [g0.commutes]
    have hfix : quadraticUnitDeckEquiv v (algebraMap K T a) = algebraMap K T a :=
      ((quadraticUnitDeckEquiv v).restrictScalars K).commutes a
    rw [hfix]
    have ht := mul_invOf_self (2 : T)
    linear_combination algebraMap K T a * ht
  refine ⟨{ d with commutes' := hdground }, ?_⟩
  apply AlgHom.ext
  intro a
  have htwoQuot : IsUnit (2 : Q ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : Q)).map (Ideal.Quotient.mk I)
  letI := htwoQuot.invertible
  apply quadraticUnitCover_coefficient_injective v'
  change algebraMap (Q ⧸ I) T' (Ideal.Quotient.mk I (d a)) = algebraMap (Q ⧸ I) T' (f a)
  rw [← quadraticUnitCoverQuotientMap_coefficient v I, hd]
  change reduction (l a : T) = algebraMap (Q ⧸ I) T' (f a)
  have hquot := RingHom.congr_fun (squareZeroInvariantLift_quotient (RingHom.ker reduction) hker
    (quadraticUnitDeckEquiv v).toRingEquiv (quadraticUnitDeckEquiv_involutive v) g0.toRingHom hf) a
  have hl : reduction (l a : T) = reduction (g0 a) := congrArg reduction.kerLift hquot
  rw [hl, hg0]

end
end E11Paper1
