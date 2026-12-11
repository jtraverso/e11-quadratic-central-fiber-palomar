module

public import Mathlib

@[expose] public section

/-!
# Jacobian criterion (sufficiency direction) for localized complete intersections

Let `A = k[x_σ] ⧸ (v_1, …, v_m)` and choose `m` distinct variables `a_1, …, a_m`.  Let
`D = det (∂ v_j / ∂ x_{a_i})`.  Then the localization `A[1/D]` is (standard) smooth over `k`.

The proof builds the naive submersive presentation of
`k[x_σ, y] ⧸ (v_1, …, v_m, y D - 1)` (its Jacobian is `D²`, a unit) and transports it along
the explicit isomorphism with `A[1/D]`.
-/

namespace E11Paper1

noncomputable section

open MvPolynomial

set_option synthInstance.maxHeartbeats 400000

variable {k : Type} [Field k] {σ : Type} {m : ℕ}

/-- The Jacobian minor `det (∂ v_j / ∂ x_{a_i})`. -/
def jacobianMinor (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) : MvPolynomial σ k :=
  (Matrix.of fun i j => pderiv (a i) (v j)).det

/-- Relations of the presentation of the localization. -/
def localizedRelations (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    Fin m ⊕ Unit → MvPolynomial (σ ⊕ Unit) k :=
  Sum.elim (fun j => rename Sum.inl (v j))
    (fun _ => X (Sum.inr ()) * rename Sum.inl (jacobianMinor v a) - 1)

abbrev LocalizedPresentationRing (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :=
  MvPolynomial (σ ⊕ Unit) k ⧸ Ideal.span (Set.range (localizedRelations v a))

abbrev JacobianQuotient (v : Fin m → MvPolynomial σ k) :=
  MvPolynomial σ k ⧸ Ideal.span (Set.range v)

abbrev JacobianLocalization (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a))

theorem pderiv_rename_inl (i : σ) (p : MvPolynomial σ k) :
    pderiv (Sum.inl i : σ ⊕ Unit) (rename Sum.inl p) = rename Sum.inl (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · have h' : (Sum.inl j : σ ⊕ Unit) ≠ Sum.inl i := fun e => h (Sum.inl_injective e)
      simp [h, h']

theorem pderiv_inr_rename_inl (u : Unit) (p : MvPolynomial σ k) :
    pderiv (Sum.inr u : σ ⊕ Unit) (rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [Derivation.leibniz, hp]

theorem localizedRelations_jacobian (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    (Matrix.of fun i j : Fin m ⊕ Unit =>
        pderiv (Sum.map a id i) (localizedRelations v a j)).det =
      rename Sum.inl (jacobianMinor v a) * rename Sum.inl (jacobianMinor v a) := by
  have hblock : (Matrix.of fun i j : Fin m ⊕ Unit =>
        pderiv (Sum.map a id i) (localizedRelations v a j)) =
      Matrix.fromBlocks ((Matrix.of fun i j => pderiv (a i) (v j)).map (rename Sum.inl))
        (Matrix.of fun i (_ : Unit) => X (Sum.inr ()) *
          rename Sum.inl (pderiv (a i) (jacobianMinor v a)))
        0 (Matrix.of fun _ _ => rename Sum.inl (jacobianMinor v a)) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp [localizedRelations, pderiv_rename_inl]
    · simp [localizedRelations, Derivation.leibniz, pderiv_rename_inl]
    · simp [localizedRelations, pderiv_inr_rename_inl]
    · simp [localizedRelations, Derivation.leibniz, pderiv_inr_rename_inl]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁]
  rw [show ((Matrix.of fun i j => pderiv (a i) (v j)).map ⇑(rename (R := k) Sum.inl)).det =
    rename (R := k) (Sum.inl : σ → σ ⊕ Unit) (Matrix.of fun i j => pderiv (a i) (v j)).det from
    (AlgHom.map_det _ _).symm, Matrix.det_unique (n := Unit)]
  simp only [Matrix.of_apply, jacobianMinor]

/-- The evaluation `k[x,y] → A[1/D]`, `x ↦ x`, `y ↦ 1/D`. -/
def localizedPresentationAeval (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    MvPolynomial (σ ⊕ Unit) k →ₐ[k] JacobianLocalization v a :=
  aeval (Sum.elim
      (fun i => algebraMap (JacobianQuotient v) (JacobianLocalization v a)
        (Ideal.Quotient.mk _ (X i)))
      (fun _ => IsLocalization.Away.invSelf
        (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a))))

theorem localizedPresentationAeval_rename (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (p : MvPolynomial σ k) :
    localizedPresentationAeval v a (rename Sum.inl p) =
      algebraMap (JacobianQuotient v) (JacobianLocalization v a) (Ideal.Quotient.mk _ p) := by
  rw [localizedPresentationAeval, aeval_rename]
  change (aeval _ : MvPolynomial σ k →ₐ[k] JacobianLocalization v a) p =
    (IsScalarTower.toAlgHom k (JacobianQuotient v) (JacobianLocalization v a)).comp
      (Ideal.Quotient.mkₐ k (Ideal.span (Set.range v))) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem localizedPresentationAeval_inr (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (u : Unit) :
    localizedPresentationAeval v a (X (Sum.inr u)) = IsLocalization.Away.invSelf
      (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a)) := by
  simp [localizedPresentationAeval]

theorem localizedPresentationAeval_inl (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (i : σ) :
    localizedPresentationAeval v a (X (Sum.inl i)) =
      algebraMap (JacobianQuotient v) (JacobianLocalization v a) (Ideal.Quotient.mk _ (X i)) := by
  simp [localizedPresentationAeval]

/-- Forward map `k[x,y] ⧸ (v, yD-1) → A[1/D]`. -/
def localizedPresentationToLocalization (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    LocalizedPresentationRing v a →ₐ[k] JacobianLocalization v a :=
  Ideal.Quotient.liftₐ _ (localizedPresentationAeval v a) (by
    intro x hx
    have hle : Ideal.span (Set.range (localizedRelations v a)) ≤
        RingHom.ker (localizedPresentationAeval v a).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · change localizedPresentationAeval v a (rename Sum.inl (v j)) = 0
        rw [localizedPresentationAeval_rename,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (s := Set.range v) ⟨j, rfl⟩),
          map_zero]
      · change localizedPresentationAeval v a
          (X (Sum.inr ()) * rename Sum.inl (jacobianMinor v a) - 1) = 0
        rw [map_sub, map_mul, localizedPresentationAeval_rename, localizedPresentationAeval_inr,
          map_one, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
    exact hle hx)

theorem localizedPresentationToLocalization_mk (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (p : MvPolynomial (σ ⊕ Unit) k) :
    localizedPresentationToLocalization v a (Ideal.Quotient.mk _ p) =
      localizedPresentationAeval v a p := rfl

/-- The quotient `A → k[x,y] ⧸ (v, yD-1)`. -/
def jacobianQuotientToPresentation (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    JacobianQuotient v →ₐ[k] LocalizedPresentationRing v a :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range v))
    ((Ideal.Quotient.mkₐ k (Ideal.span (Set.range (localizedRelations v a)))).comp
      (rename (Sum.inl : σ → σ ⊕ Unit))) (by
    intro x hx
    have hle : Ideal.span (Set.range v) ≤
        RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span (Set.range (localizedRelations v a)))).comp
          (rename Sum.inl)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change Ideal.Quotient.mk _ (rename Sum.inl (v j)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl j, rfl⟩)
    exact hle hx)

theorem jacobianQuotientToPresentation_minor_isUnit (v : Fin m → MvPolynomial σ k)
    (a : Fin m → σ) :
    IsUnit (jacobianQuotientToPresentation v a
      (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a))) := by
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X (Sum.inr ()))) ?_
  change Ideal.Quotient.mk _ (rename Sum.inl (jacobianMinor v a)) *
    Ideal.Quotient.mk _ (X (Sum.inr ())) = 1
  rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

/-- Backward map `A[1/D] → k[x,y] ⧸ (v, yD-1)`. -/
def localizationToLocalizedPresentation (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    JacobianLocalization v a →+* LocalizedPresentationRing v a :=
  IsLocalization.Away.lift _ (jacobianQuotientToPresentation_minor_isUnit v a)
    (g := (jacobianQuotientToPresentation v a).toRingHom)

theorem localizationToLocalizedPresentation_mk (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (p : MvPolynomial σ k) :
    localizationToLocalizedPresentation v a
      (algebraMap (JacobianQuotient v) (JacobianLocalization v a) (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (rename Sum.inl p) :=
  IsLocalization.Away.lift_eq _ _ _

theorem localizedPresentation_minor_isUnit (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    Ideal.Quotient.mk (Ideal.span (Set.range (localizedRelations v a)))
      (X (Sum.inr ())) * Ideal.Quotient.mk _ (rename Sum.inl (jacobianMinor v a)) = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

theorem localization_round_trip (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    (localizationToLocalizedPresentation v a).comp
      (localizedPresentationToLocalization v a).toRingHom = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [localizedPresentationToLocalization_mk]
    have : (C c : MvPolynomial (σ ⊕ Unit) k) = rename Sum.inl (C c) := by simp
    rw [this, localizedPresentationAeval_rename, localizationToLocalizedPresentation_mk]
  · rintro (i | u)
    · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [localizedPresentationToLocalization_mk, localizedPresentationAeval_inl,
        localizationToLocalizedPresentation_mk, rename_X]
    · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [localizedPresentationToLocalization_mk, localizedPresentationAeval_inr]
      have key : localizationToLocalizedPresentation v a
          (IsLocalization.Away.invSelf
            (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a))) *
          Ideal.Quotient.mk _ (rename Sum.inl (jacobianMinor v a)) = 1 := by
        rw [← localizationToLocalizedPresentation_mk, ← map_mul, mul_comm,
          IsLocalization.Away.mul_invSelf, map_one]
      have key2 := localizedPresentation_minor_isUnit v a
      have hu2 : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (localizedRelations v a)))
          (rename Sum.inl (jacobianMinor v a))) :=
        IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact key2)
      exact hu2.mul_left_injective (key.trans key2.symm)

theorem localization_round_trip' (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    (localizedPresentationToLocalization v a).toRingHom.comp
      (localizationToLocalizedPresentation v a) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v a)))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [localizationToLocalizedPresentation_mk, localizedPresentationToLocalization_mk,
      localizedPresentationAeval_rename]
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [localizationToLocalizedPresentation_mk, localizedPresentationToLocalization_mk,
      localizedPresentationAeval_rename]

/-- **Explicit isomorphism** `k[x,y] ⧸ (v, yD-1) ≃ A[1/D]`. -/
def localizedPresentationEquiv (v : Fin m → MvPolynomial σ k) (a : Fin m → σ) :
    LocalizedPresentationRing v a ≃ₐ[k] JacobianLocalization v a :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom
    (localizedPresentationToLocalization v a).toRingHom
    (localizationToLocalizedPresentation v a)
    (localization_round_trip' v a) (localization_round_trip v a))
    (fun c => (localizedPresentationToLocalization v a).commutes c)

variable [Fintype σ]

/-- The naive submersive presentation of `k[x, y] ⧸ (v, yD - 1)`. -/
def localizedPresentation (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (ha : Function.Injective a) :
    Algebra.SubmersivePresentation k (LocalizedPresentationRing v a) (σ ⊕ Unit) (Fin m ⊕ Unit) where
  __ := Algebra.PreSubmersivePresentation.naive (Sum.map a id)
    (Sum.map_injective.mpr ⟨ha, Function.injective_id⟩)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hmat : (Algebra.PreSubmersivePresentation.naive (v := localizedRelations v a)
        (Sum.map a id) (Sum.map_injective.mpr ⟨ha, Function.injective_id⟩)).jacobiMatrix =
        Matrix.of fun i j : Fin m ⊕ Unit =>
          pderiv (Sum.map a id i) (localizedRelations v a j) := by
      ext i j
      simp
    rw [hmat, localizedRelations_jacobian]
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range (localizedRelations v a)))
        (rename Sum.inl (jacobianMinor v a))) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X (Sum.inr ()))) ?_
      rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨Sum.inr (), rfl⟩
    have := hunit.mul hunit
    rw [← map_mul] at this
    convert this using 1 <;> rfl

/-- **Jacobian criterion.**  `A[1/D]` is smooth over `k`. -/
theorem jacobianLocalization_smooth (v : Fin m → MvPolynomial σ k) (a : Fin m → σ)
    (ha : Function.Injective a) : Algebra.Smooth k (JacobianLocalization v a) := by
  haveI : Algebra.IsStandardSmooth k (JacobianLocalization v a) :=
    ((localizedPresentation v a ha).ofAlgEquiv (localizedPresentationEquiv v a)).isStandardSmooth
  infer_instance

end

end E11Paper1

namespace E11Paper1

noncomputable section

open MvPolynomial

variable {k : Type} [Field k] {σ : Type} [Fintype σ] {m : ℕ}

omit [Fintype σ] in
theorem aeval_quotient_eq {v : Fin m → MvPolynomial σ k} (M : Ideal (JacobianQuotient v))
    (p : MvPolynomial σ k) :
    aeval (fun i => Ideal.Quotient.mk M (Ideal.Quotient.mk (Ideal.span (Set.range v)) (X i))) p =
      Ideal.Quotient.mk M (Ideal.Quotient.mk (Ideal.span (Set.range v)) p) := by
  have : (aeval (fun i => Ideal.Quotient.mk M
      (Ideal.Quotient.mk (Ideal.span (Set.range v)) (X i))) :
        MvPolynomial σ k →ₐ[k] JacobianQuotient v ⧸ M) =
      (Ideal.Quotient.mkₐ k M).comp (Ideal.Quotient.mkₐ k (Ideal.span (Set.range v))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg (fun F => F p) this

/-- **Jacobian criterion, global form.**  If at every point with values in a domain over `k`
(equivalently: at every prime) of `k[x] ⧸ (v)` one of the chosen Jacobian minors does not
vanish, then `k[x] ⧸ (v)` is smooth over `k`. -/
theorem jacobianQuotient_smooth_of_cover {ι : Type} (v : Fin m → MvPolynomial σ k)
    (as : ι → Fin m → σ) (hinj : ∀ i, Function.Injective (as i))
    (hcover : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra k D] (u : σ → D),
      (∀ j, aeval u (v j) = 0) → ∃ i, aeval u (jacobianMinor v (as i)) ≠ 0) :
    Algebra.Smooth k (JacobianQuotient v) := by
  set s : Set (JacobianQuotient v) := Set.range fun i =>
    Ideal.Quotient.mk (Ideal.span (Set.range v)) (jacobianMinor v (as i))
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal _ hne
    letI := Ideal.Quotient.field M
    obtain ⟨i, hi⟩ := hcover (JacobianQuotient v ⧸ M)
      (fun i => Ideal.Quotient.mk M (Ideal.Quotient.mk (Ideal.span (Set.range v)) (X i))) (by
        intro j
        rw [aeval_quotient_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (s := Set.range v) ⟨j, rfl⟩), map_zero])
    apply hi
    rw [aeval_quotient_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hsM (Ideal.subset_span ⟨i, rfl⟩)
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap k (JacobianQuotient v)) s hs ?_
  rintro ⟨_, i, rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact jacobianLocalization_smooth v (as i) (hinj i)

end

end E11Paper1
