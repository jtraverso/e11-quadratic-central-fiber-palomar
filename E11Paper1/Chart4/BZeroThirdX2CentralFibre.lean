module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1QuadraticGate
public import E11Paper1.Chart4.BZeroThirdSlopeResolutionSNC

@[expose] public section

/-!
# The actual third-x2 quadratic chart: smooth central fibre and intrinsic strict SNC

This is the literal quotient by the adjoined root of the existing chart, not a model
with an assumed coordinate isomorphism. The Jacobian cover works over every domain
over ℂ. Regularity of the parameter is proved by cancellation in the raw polynomial
ring. This bounded chart theorem does not close global T1-F.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open BZeroSaturationTask

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

abbrev BZeroThirdX2QuadRaw := JacobianQuotient bZeroThirdX2QuadRelations
abbrev BZeroThirdX2CentralRing :=
  BZeroChart1QuadChartRing .thirdX2 ⧸
    Ideal.span {(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)}

def bZeroThirdX2CentralRelations : Fin 3 → BZeroIncidenceAmbient :=
  ![bZeroThirdX2QuadRelations 0, X 3, X 4]

theorem bZeroThirdX2Central_minors :
    ∀ k : Fin 6, k ≠ 3 → k ≠ 4 →
      jacobianMinor bZeroThirdX2CentralRelations ![k, 3, 4] =
        pderiv k (bZeroThirdX2QuadRelations 0) := by
  intro k hk3 hk4
  rw [jacobianMinor, Matrix.det_fin_three]
  simp [bZeroThirdX2CentralRelations, pderiv_X, hk3, hk4]

/-- The central-fibre Jacobian minors cover all primes, not only complex points. -/
theorem bZeroThirdX2CentralJacobian_smooth :
    Algebra.Smooth ℂ (JacobianQuotient bZeroThirdX2CentralRelations) := by
  refine jacobianQuotient_smooth_of_cover bZeroThirdX2CentralRelations
    (![![1, 3, 4], ![2, 3, 4], ![5, 3, 4]] : Fin 3 → Fin 3 → Fin 6)
    (by intro i; fin_cases i <;> decide) ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  have m1 := hall 0
  have m2 := hall 1
  have m5 := hall 2
  change aeval u (jacobianMinor bZeroThirdX2CentralRelations ![1, 3, 4]) = 0 at m1
  change aeval u (jacobianMinor bZeroThirdX2CentralRelations ![2, 3, 4]) = 0 at m2
  change aeval u (jacobianMinor bZeroThirdX2CentralRelations ![5, 3, 4]) = 0 at m5
  rw [bZeroThirdX2Central_minors 1 (by decide) (by decide)] at m1
  rw [bZeroThirdX2Central_minors 2 (by decide) (by decide)] at m2
  rw [bZeroThirdX2Central_minors 5 (by decide) (by decide)] at m5
  have r : aeval u (bZeroThirdX2QuadRelations 0) = 0 := hrel 0
  have hx3 : u 3 = 0 := by simpa [bZeroThirdX2CentralRelations] using hrel 1
  rw [bZeroThirdX2QuadRelations_eq.1] at r m1 m2 m5
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hx3] at r m1 m2 m5
  have hP : u 0 * u 1 * u 2 = 0 := by
    rcases m5 with (h | h) | h <;> simp [h]
  have hx2 : u 2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (mul_four_eq_zero (by linear_combination u 2 * m2 + u 5 * hP))
  have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
    mul_four_eq_zero (by linear_combination u 1 * m1 + u 5 * hP)
  rw [hx2] at r
  exact one_ne_zero (by linear_combination r - h1)

theorem bZeroThirdX2QuadIdeal_eq :
    Ideal.span (Set.range bZeroThirdX2QuadRelations) =
      Ideal.span {bZeroThirdX2QuadRelations 0} ⊔
        Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)} := by
  have h : bZeroThirdX2QuadRelations =
      ![bZeroThirdX2QuadRelations 0, X 3 + X 4 ^ 2 * X 5] := by
    funext j; fin_cases j
    · rfl
    · exact bZeroThirdX2QuadRelations_eq.2
  rw [h]
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Ideal.span_union,
    Matrix.cons_val_zero]

theorem bZeroThirdX2CentralIdeal_eq :
    Ideal.span (Set.range bZeroThirdX2QuadRelations) ⊔ Ideal.span {X 4} =
      Ideal.span (Set.range bZeroThirdX2CentralRelations) := by
  rw [bZeroThirdX2QuadIdeal_eq]
  have hG : Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)} ⊔
      Ideal.span {X 4} = Ideal.span {X 3} ⊔ Ideal.span {X 4} := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨X 4 * X 5, by ring⟩))
    · refine sup_le ?_ le_sup_right
      rw [Ideal.span_singleton_le_iff_mem]
      have h1 : X 3 + X 4 ^ 2 * X 5 ∈
          Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)} ⊔ Ideal.span {X 4} :=
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      have h2 : X 4 ^ 2 * X 5 ∈
          Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)} ⊔ Ideal.span {X 4} :=
        Ideal.mem_sup_right
        (Ideal.mem_span_singleton'.mpr ⟨X 4 * X 5, by ring⟩ :
          X 4 ^ 2 * X 5 ∈ Ideal.span {(X 4 : BZeroIncidenceAmbient)})
      simpa using Ideal.sub_mem _ h1 h2
  rw [sup_assoc, hG]
  simp only [bZeroThirdX2CentralRelations, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Ideal.span_union]

/-- Elimination of x3 gives a prime ideal without assuming the chart is a domain. -/
theorem bZeroThirdX2SecondRelation_prime :
    (Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)}).IsPrime := by
  let φ := substVar 3 (-(X 4 ^ 2 * X 5))
  have heq : Ideal.span {(X 3 + X 4 ^ 2 * X 5 : BZeroIncidenceAmbient)} =
      RingHom.ker φ.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [φ, substVar, Function.update]
    · intro p hp
      have h := sub_substVar_mem 3 (-(X 4 ^ 2 * X 5)) p
      have hp' : φ p = 0 := hp
      change p - φ p ∈ Ideal.span {X 3 - -(X 4 ^ 2 * X 5)} at h
      simpa [hp'] using h
  rw [heq]
  exact RingHom.ker_isPrime _

theorem bZeroThirdX2Parameter_nzd (g : BZeroIncidenceAmbient)
    (hg : X 4 * g ∈ Ideal.span (Set.range bZeroThirdX2QuadRelations)) :
    g ∈ Ideal.span (Set.range bZeroThirdX2QuadRelations) := by
  let J : Ideal BZeroIncidenceAmbient := Ideal.span {X 3 + X 4 ^ 2 * X 5}
  haveI : J.IsPrime := bZeroThirdX2SecondRelation_prime
  have hJs : J ⊔ Ideal.span {X 4} =
      Ideal.span (X '' (({3, 4} : Finset (Fin 6)) : Set (Fin 6))) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.add_mem _
          (Ideal.subset_span ⟨3, by simp, rfl⟩)
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨4, by simp, rfl⟩)))
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨4, by simp, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · have h1 : X 3 + X 4 ^ 2 * X 5 ∈ J ⊔ Ideal.span {X 4} :=
          Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
        have h2 : X 4 ^ 2 * X 5 ∈ J ⊔ Ideal.span {X 4} :=
          Ideal.mem_sup_right
          (Ideal.mem_span_singleton'.mpr ⟨X 4 * X 5, by ring⟩ :
            X 4 ^ 2 * X 5 ∈ Ideal.span {(X 4 : BZeroIncidenceAmbient)})
        simpa using Ideal.sub_mem _ h1 h2
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hprime : (J ⊔ Ideal.span {X 4}).IsPrime := by
    rw [hJs]; exact span_X_image_isPrime _
  have hf : bZeroThirdX2QuadRelations 0 ∉ J ⊔ Ideal.span {X 4} := by
    intro h
    have hle : J ⊔ Ideal.span {X 4} ≤
        RingHom.ker (constantCoeff : BZeroIncidenceAmbient →+* ℂ) := by
      rw [hJs, Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      simp
    have h0 := hle h
    rw [RingHom.mem_ker, bZeroThirdX2QuadRelations_eq.1] at h0
    simp at h0
  have hs : (X 4 : BZeroIncidenceAmbient) ∉ J := by
    intro h
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h
    have h0 := congrArg (eval (fun i : Fin 6 => if i = 4 then (1 : ℂ) else 0)) hq
    simp at h0
  rw [bZeroThirdX2QuadIdeal_eq, sup_comm] at hg ⊢
  exact mem_sup_of_mul_mem J _ _ hprime hf hs g hg

theorem bZeroThirdX2RawParameter_regular :
    IsRegular (Ideal.Quotient.mk (⊥ : Ideal BZeroThirdX2QuadRaw)
      (Ideal.Quotient.mk _ (X 4))) := by
  rw [show (⊥ : Ideal BZeroThirdX2QuadRaw) =
    (⊥ : Ideal BZeroIncidenceAmbient).map (Ideal.Quotient.mk _) from (Ideal.map_bot).symm]
  apply isRegular_quotient_map_mk
  intro g hg
  simpa using bZeroThirdX2Parameter_nzd g (by simpa using hg)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient of the actual AdjoinRoot chart transports to the Jacobian quotient. -/
def bZeroThirdX2CentralEquiv :
    BZeroThirdX2CentralRing ≃ₐ[ℂ] JacobianQuotient bZeroThirdX2CentralRelations :=
  (Ideal.quotientEquivAlg _ _ (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2))
    (by
      symm
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {(bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)
        (AdjoinRoot.root _))} = _
      rw [bZeroQuadSubstEquiv_root, Ideal.map_span, Set.image_singleton]
      rfl)).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ ℂ
      (Ideal.span (Set.range bZeroThirdX2QuadRelations)) (Ideal.span {X 4})).trans
        (Ideal.quotientEquivAlgOfEq ℂ bZeroThirdX2CentralIdeal_eq))

theorem bZeroThirdX2Central_smooth : Algebra.Smooth ℂ BZeroThirdX2CentralRing := by
  haveI := bZeroThirdX2CentralJacobian_smooth
  exact Algebra.Smooth.of_equiv bZeroThirdX2CentralEquiv.symm

theorem bZeroThirdX2Central_reduced : IsReduced BZeroThirdX2CentralRing := by
  haveI := bZeroThirdX2Central_smooth
  exact isReduced_of_smooth _

/-- The actual central-fibre chart is an open subspace of the literal s=0 fibre. -/
theorem bZeroThirdX2Central_open :
    IsOpenImmersion (bZeroChart1QuadZeroFiberι .thirdX2) := inferInstance

/-- Regularity of the actual adjoined root, transported through the actual algebra equivalence. -/
theorem bZeroThirdX2QuadRoot_regular_bot :
    IsRegular (Ideal.Quotient.mk (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))
      (AdjoinRoot.root _)) := by
  let e := Ideal.quotientEquivAlg (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))
    (⊥ : Ideal BZeroThirdX2QuadRaw)
    (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)) (by simp)
  refine isRegular_of_injective_ringHom
    (A := BZeroChart1QuadChartRing .thirdX2 ⧸ (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2)))
    (C := BZeroThirdX2QuadRaw ⧸ (⊥ : Ideal BZeroThirdX2QuadRaw))
    e.toRingHom e.injective _ ?_
  change IsRegular (Ideal.Quotient.mk ⊥
    (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2) (AdjoinRoot.root _)))
  rw [bZeroQuadSubstEquiv_root]
  exact bZeroThirdX2RawParameter_regular

theorem bZeroThirdX2QuadRoot_weaklyRegular :
    RingTheory.Sequence.IsWeaklyRegular (BZeroChart1QuadChartRing .thirdX2)
      [(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)] := by
  apply isWeaklyRegular_of_regular_quotient_prefixes
  intro n hn
  obtain rfl : n = 0 := by simpa using hn
  have h := bZeroThirdX2QuadRoot_regular_bot
  rw [← @Ideal.ofList_nil (BZeroChart1QuadChartRing .thirdX2)] at h
  exact h

/-- Exact local codimension one of the literal parameter divisor. -/
theorem bZeroThirdX2Central_dimension_drop
    (p : Ideal (BZeroChart1QuadChartRing .thirdX2)) [p.IsPrime]
    (hp : (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2) ∈ p) :
    ringKrullDim (Localization.AtPrime p ⧸
      (Ideal.span {(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)}).map
        (algebraMap _ (Localization.AtPrime p))) + 1 =
      ringKrullDim (Localization.AtPrime p) := by
  haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
  haveI : IsNoetherianRing (BZeroChart1QuadChartRing .thirdX2) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  have h := dimDrop_of_weaklyRegular
    [(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)]
    bZeroThirdX2QuadRoot_weaklyRegular p (by
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact hp)
  rw [Ideal.ofList_singleton, List.length_singleton, Nat.cast_one] at h
  exact h

/-- The actual literal central divisor has intrinsic strict SNC at every prime. -/
theorem bZeroThirdX2Central_isStrictNormalCrossingsAt
    (p : Ideal (BZeroChart1QuadChartRing .thirdX2)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (Finset.univ : Finset (Fin 1))
      (fun _ => (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)) p := by
  classical
  haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
  haveI : IsNoetherianRing (BZeroChart1QuadChartRing .thirdX2) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  have hcases (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
    have h := Finset.mem_powerset.mpr (Finset.subset_univ S)
    rw [show (Finset.univ : Finset (Fin 1)).powerset =
      {∅, Finset.univ} from by decide] at h
    simpa using h
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap ℂ _)
    (RingHom.smooth_algebraMap.mpr inferInstance) _ _ ?_ ?_ p
  · intro S _ q _ _
    rcases hcases S with rfl | rfl
    · change ((Ideal.Quotient.mk (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))).comp
        (algebraMap ℂ (BZeroChart1QuadChartRing .thirdX2))).Smooth
      haveI : Algebra.Smooth ℂ (BZeroChart1QuadChartRing .thirdX2 ⧸
          (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))) :=
        Algebra.Smooth.of_equiv (AlgEquiv.quotientBot ℂ _).symm
      exact RingHom.smooth_algebraMap.mpr inferInstance
    · rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide,
        Finset.sup_singleton]
      haveI := bZeroThirdX2Central_smooth
      exact RingHom.smooth_algebraMap.mpr inferInstance
  · intro S _ q _ hq
    rcases hcases S with rfl | rfl
    · have h := dimDrop_of_weaklyRegular
        ([] : List (BZeroChart1QuadChartRing .thirdX2))
        (RingTheory.Sequence.IsWeaklyRegular.nil _ _) q (by simp)
      rw [Ideal.ofList_nil, List.length_nil, Nat.cast_zero, add_zero] at h
      change ringKrullDim (Localization.AtPrime q ⧸
        (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2)).map
          (algebraMap _ (Localization.AtPrime q))) + 0 = _
      simpa only [add_zero] using h
    · rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide,
        Finset.sup_singleton] at hq ⊢
      rw [Finset.card_singleton, Nat.cast_one]
      exact bZeroThirdX2Central_dimension_drop q (hq (Ideal.mem_span_singleton_self _))

theorem bZeroThirdX2Central_literalPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)}))))
      (Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := ℂ)
        (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2))))
      (bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadParameter)
      (polynomialZeroLocusι ℂ) := by
  rw [bZeroChart1QuadChartι_parameter]
  exact principalZeroFiber_isPullback _

theorem bZeroThirdX2Central_schemeSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ BZeroThirdX2CentralRing))) := by
  haveI := bZeroThirdX2Central_smooth
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

/-- An explicit complex point proves the actual central fibre is not empty. -/
theorem bZeroThirdX2Central_nontrivial : Nontrivial BZeroThirdX2CentralRing := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
  let u : Fin 6 → ℂ := ![0, ζ, 0, 0, 0, 0]
  have hle : Ideal.span (Set.range bZeroThirdX2CentralRelations) ≤
      RingHom.ker (aeval u).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change aeval u (bZeroThirdX2CentralRelations j) = 0
    fin_cases j
    · change aeval u (bZeroThirdX2QuadRelations 0) = 0
      rw [bZeroThirdX2QuadRelations_eq.1]
      simp [u]
      linear_combination hζ
    · simp [bZeroThirdX2CentralRelations, u]
    · simp [bZeroThirdX2CentralRelations, u]
  let φ : JacobianQuotient bZeroThirdX2CentralRelations →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ _ (aeval u) (fun _ hp => hle hp)
  exact (φ.comp bZeroThirdX2CentralEquiv.toAlgHom).toRingHom.domain_nontrivial

theorem bZeroThirdX2Central_completeGate :
    Algebra.Smooth ℂ BZeroThirdX2CentralRing ∧
    IsReduced BZeroThirdX2CentralRing ∧
    IsOpenImmersion (bZeroChart1QuadZeroFiberι .thirdX2) ∧
    (∀ (p : Ideal (BZeroChart1QuadChartRing .thirdX2)) (_ : p.IsPrime),
      IsStrictNormalCrossingsAt (Finset.univ : Finset (Fin 1))
        (fun _ => (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)) p) :=
  ⟨bZeroThirdX2Central_smooth, bZeroThirdX2Central_reduced, bZeroThirdX2Central_open,
    fun _ _ => bZeroThirdX2Central_isStrictNormalCrossingsAt _⟩

end
end E11Paper1.Chart4
