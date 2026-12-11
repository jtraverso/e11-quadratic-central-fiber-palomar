module

public import E11Paper1.OriginalPencilGlobalSourceConsumer

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! Scheme-theoretic dense-torus comparison for B1-I.
The canonical equation is literally 1 + t * F, with F the certified six-term
Laurent section. Every original cone chart restricts to this SAME quotient,
over the full complex parameter. This does not identify the MPCP compactification
or assert Batyrev's geometric Hodge formulas. -/

def originalPencilEmptyFaceLatticeEquiv :
    originalPencilRayDualMonoid ∅ ≃+ GlobalLatticePoint where
  toFun := Subtype.val
  invFun m := ⟨m, by simp [originalPencilRayDualMonoid]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def originalPencilEmptyFaceLaurentEquiv :
    AddMonoidAlgebra ℂ (originalPencilRayDualMonoid ∅) ≃ₐ[ℂ]
      E11AnticanonicalLaurentPolynomial :=
  AddMonoidAlgebra.domCongr ℂ ℂ originalPencilEmptyFaceLatticeEquiv

theorem originalPencilEmptyFaceLaurentEquiv_single
    (m : originalPencilRayDualMonoid ∅) (c : ℂ) :
    originalPencilEmptyFaceLaurentEquiv (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m.val c := by
  exact AddMonoidAlgebra.domCongr_single _ _ _

theorem originalPencilEmptyFaceLaurentEquiv_restriction (i : Fin 11) :
    originalPencilEmptyFaceLaurentEquiv.toRingHom.comp
      (originalPencilRayFaceRestriction i ∅ (Finset.empty_subset _)) =
        (originalPencilToTorus i).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    change originalPencilEmptyFaceLaurentEquiv
      (originalPencilRayFaceRestriction i ∅ _ (AddMonoidAlgebra.single 0 c)) =
        originalPencilToTorus i (AddMonoidAlgebra.single 0 c)
    rw [originalPencilRayFaceRestriction_single,
      originalPencilEmptyFaceLaurentEquiv_single, originalPencilToTorus_single]
    rfl
  · intro m
    change originalPencilEmptyFaceLaurentEquiv
      (originalPencilRayFaceRestriction i ∅ _ (AddMonoidAlgebra.single m 1)) =
        originalPencilToTorus i (AddMonoidAlgebra.single m 1)
    rw [originalPencilRayFaceRestriction_single,
      originalPencilEmptyFaceLaurentEquiv_single, originalPencilToTorus_single]
    rfl

def originalPencilTorusCoefficientEquiv (i : Fin 11) :
    Localization.Away
      (originalPencilRayFaceCoefficientDenominator i ∅ (Finset.empty_subset _)) ≃+*
        E11AnticanonicalLaurentPolynomial :=
  (originalPencilRayFaceCoefficientEquiv i ∅ (Finset.empty_subset _)).trans
    originalPencilEmptyFaceLaurentEquiv.toRingEquiv

theorem originalPencilTorusCoefficientEquiv_comp (i : Fin 11) :
    (originalPencilTorusCoefficientEquiv i).toRingHom.comp
      (algebraMap (OriginalPencilConeAlgebra i)
        (Localization.Away
          (originalPencilRayFaceCoefficientDenominator i ∅ (Finset.empty_subset _)))) =
      (originalPencilToTorus i).toRingHom := by
  change originalPencilEmptyFaceLaurentEquiv.toRingHom.comp
    ((originalPencilRayFaceCoefficientEquiv i ∅ (Finset.empty_subset _)).toRingHom.comp
      (algebraMap _ _)) = _
  rw [originalPencilRayFaceCoefficientEquiv_comp,
    originalPencilEmptyFaceLaurentEquiv_restriction]

def e11LaurentPencilPolynomial : Polynomial E11AnticanonicalLaurentPolynomial :=
  rawAffinePencilPolynomial 1 e11SparseAnticanonicalSection

abbrev E11LaurentPencilAlgebra :=
  Polynomial E11AnticanonicalLaurentPolynomial ⧸ Ideal.span {e11LaurentPencilPolynomial}

def originalPencilTorusCartierUnit (i : Fin 11) : E11AnticanonicalLaurentPolynomialˣ where
  val := AddMonoidAlgebra.single (originalPencilCartierShift i) 1
  inv := AddMonoidAlgebra.single (-originalPencilCartierShift i) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

theorem originalPencilTorusPolynomial_eq_canonical (i : Fin 11) :
    originalPencilTorusPolynomial i =
      C (originalPencilTorusCartierUnit i : E11AnticanonicalLaurentPolynomial) *
        e11LaurentPencilPolynomial := by
  unfold originalPencilTorusPolynomial e11LaurentPencilPolynomial rawAffinePencilPolynomial
  rw [originalPencilToTorus_central, originalPencilToTorus_sparse]
  change C (AddMonoidAlgebra.single (originalPencilCartierShift i) 1) +
    X * C (AddMonoidAlgebra.single (originalPencilCartierShift i) 1 *
      e11SparseAnticanonicalSection) =
    C (AddMonoidAlgebra.single (originalPencilCartierShift i) 1) *
      (C 1 + X * C e11SparseAnticanonicalSection)
  rw [map_mul, map_one]
  ring

theorem originalPencilTorusIdeal_eq_canonical (i : Fin 11) :
    Ideal.span {originalPencilTorusPolynomial i} = Ideal.span {e11LaurentPencilPolynomial} := by
  rw [originalPencilTorusPolynomial_eq_canonical]
  exact Ideal.span_singleton_mul_left_unit ((originalPencilTorusCartierUnit i).isUnit.map C) _

theorem originalPencilPolynomial_map_torus (i : Fin 11) :
    (rawAffinePencilPolynomial (originalPencilCentralSection i)
      (originalPencilSparseSection i)).map (originalPencilToTorus i).toRingHom =
        originalPencilTorusPolynomial i := by
  simp [rawAffinePencilPolynomial, originalPencilTorusPolynomial]

def originalPencilLaurentQuotientEquiv (i : Fin 11) :
    PolynomialFaceQuotient (originalPencilToTorus i).toRingHom
      (rawAffinePencilPolynomial (originalPencilCentralSection i)
        (originalPencilSparseSection i)) ≃ₐ[E11AnticanonicalLaurentPolynomial]
      E11LaurentPencilAlgebra :=
  Ideal.quotientEquivAlgOfEq _ (by
    rw [originalPencilPolynomial_map_torus, originalPencilTorusIdeal_eq_canonical])

theorem originalPencilLaurentQuotientEquiv_mk (i : Fin 11)
    (f : Polynomial E11AnticanonicalLaurentPolynomial) :
    originalPencilLaurentQuotientEquiv i (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ f :=
  Ideal.quotientEquivAlgOfEq_mk _ _ f

/-- Actual principal localization of each ORIGINAL quotient, not an assumed
comparison or a quotient of a substitute coefficient algebra. -/
def originalPencilTorusPencilEquiv (i : Fin 11) :
    OriginalPencilRayFacePencilOpenAlgebra i ∅ (Finset.empty_subset _) ≃+*
      E11LaurentPencilAlgebra :=
  (polynomialQuotientFaceEquiv (originalPencilToTorus i).toRingHom
    (originalPencilRayFaceCoefficientDenominator i ∅ (Finset.empty_subset _))
    (originalPencilTorusCoefficientEquiv i)
    (originalPencilTorusCoefficientEquiv_comp i) _).trans
      (originalPencilLaurentQuotientEquiv i).toRingEquiv

theorem originalPencilTorusPencilEquiv_mk (i : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilTorusPencilEquiv i
      (algebraMap (OriginalPencilChartAlgebra i)
        (OriginalPencilRayFacePencilOpenAlgebra i ∅ (Finset.empty_subset _))
        (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk _ (f.map (originalPencilToTorus i).toRingHom) := by
  refine (congrArg (originalPencilLaurentQuotientEquiv i)
    (polynomialQuotientFaceEquiv_mk (originalPencilToTorus i).toRingHom
      (originalPencilRayFaceCoefficientDenominator i ∅ (Finset.empty_subset _))
      (originalPencilTorusCoefficientEquiv i) (originalPencilTorusCoefficientEquiv_comp i)
      (rawAffinePencilPolynomial (originalPencilCentralSection i) (originalPencilSparseSection i))
      f)).trans ?_
  exact originalPencilLaurentQuotientEquiv_mk i _

def originalPencilChartToLaurentHom (i : Fin 11) :
    OriginalPencilChartAlgebra i →+* E11LaurentPencilAlgebra :=
  (originalPencilTorusPencilEquiv i).toRingHom.comp (algebraMap _ _)

theorem originalPencilChartToLaurentHom_mk (i : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilChartToLaurentHom i (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilToTorus i).toRingHom) :=
  originalPencilTorusPencilEquiv_mk i f

/-- Transport a principal-open inclusion through an actual ring equivalence.
Keeping this step abstract avoids unfolding the dependent cone chart rings. -/
theorem originalPencilLaurentLocalization_isOpenImmersion
    {R A : Type} [CommRing R] [CommRing A]
    (x : R) (e : Localization.Away x ≃+* A) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp (algebraMap R (Localization.Away x))))) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  infer_instance

theorem originalPencilChartToLaurentHom_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i)
      (S := E11LaurentPencilAlgebra) (originalPencilChartToLaurentHom i))) := by
  let L := OriginalPencilRayFacePencilOpenAlgebra i ∅ (Finset.empty_subset _)
  let e := RingEquiv.toCommRingCatIso (R := L) (S := E11LaurentPencilAlgebra)
    (originalPencilTorusPencilEquiv i)
  let a := CommRingCat.ofHom (algebraMap (OriginalPencilChartAlgebra i) L)
  change IsOpenImmersion (Spec.map (a ≫ e.hom))
  rw [Spec.map_comp a e.hom]
  letI : IsIso e.hom := e.isIso_hom
  have h₁ : IsOpenImmersion (Spec.map e.hom) := inferInstance
  have h₂ : IsOpenImmersion (Spec.map a) := by
    dsimp only [a, L, OriginalPencilRayFacePencilOpenAlgebra]
    infer_instance
  exact @IsOpenImmersion.comp _ _ _ (Spec.map e.hom) (Spec.map a) h₁ h₂

def e11LaurentPencilToParameterHom : Polynomial ℂ →+* E11LaurentPencilAlgebra :=
  (Ideal.Quotient.mk _).comp
    (Polynomial.mapRingHom (algebraMap ℂ E11AnticanonicalLaurentPolynomial))

theorem originalPencilChartToLaurentHom_over_parameter (i : Fin 11) :
    (originalPencilChartToLaurentHom i).comp (originalPencilChartToParameterHom i) =
      e11LaurentPencilToParameterHom := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      e11LaurentPencilToParameterHom, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [originalPencilChartToLaurentHom_mk, Polynomial.map_C]
    change Ideal.Quotient.mk _ (C (originalPencilToTorus i
      (algebraMap ℂ (OriginalPencilConeAlgebra i) c))) = _
    rw [(originalPencilToTorus i).commutes]
  · simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      e11LaurentPencilToParameterHom, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [originalPencilChartToLaurentHom_mk, Polynomial.map_X]

abbrev E11LaurentPencilFamily := Spec (CommRingCat.of E11LaurentPencilAlgebra)

def e11LaurentPencilParameter :
    E11LaurentPencilFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom e11LaurentPencilToParameterHom)

def originalPencilLaurentGlobalOpen (i : Fin 11) :
    E11LaurentPencilFamily ⟶ OriginalPencilGlobalFamily :=
  Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i)
      (S := E11LaurentPencilAlgebra) (originalPencilChartToLaurentHom i)) ≫
    originalPencilGlobalFamilyChart i

instance originalPencilLaurentGlobalOpen_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (originalPencilLaurentGlobalOpen i) := by
  haveI := originalPencilChartToLaurentHom_isOpenImmersion i
  unfold originalPencilLaurentGlobalOpen
  infer_instance

theorem originalPencilLaurentGlobalOpen_over_parameter (i : Fin 11) :
    originalPencilLaurentGlobalOpen i ≫ originalPencilGlobalFamilyParameter =
      e11LaurentPencilParameter := by
  unfold originalPencilLaurentGlobalOpen
  rw [Category.assoc, originalPencilGlobalFamilyChart_over_complex_parameter]
  unfold originalPencilChartToParameterSpec e11LaurentPencilParameter
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalPencilChartToLaurentHom_over_parameter i

def originalPencilFaceToLaurentCoefficientHom (S : Finset GlobalVertex) :
    AddMonoidAlgebra ℂ (originalPencilRayDualMonoid S) →+*
      E11AnticanonicalLaurentPolynomial :=
  originalPencilEmptyFaceLaurentEquiv.toRingHom.comp
    (originalPencilFaceCoeffRestrict (Finset.empty_subset S))

theorem originalPencilFaceToLaurentCoefficientHom_comp (i : Fin 11)
    (S : Finset GlobalVertex) (hS : S ⊆ originalPencilRays i) :
    (originalPencilFaceToLaurentCoefficientHom S).comp
      (originalPencilRayFaceRestriction i S hS) =
        (originalPencilToTorus i).toRingHom := by
  change originalPencilEmptyFaceLaurentEquiv.toRingHom.comp
    ((originalPencilFaceCoeffRestrict (Finset.empty_subset S)).comp
      (originalPencilRayFaceRestriction i S hS)) = _
  rw [originalPencilFaceCoeffRestrict_comp_ray i (Finset.empty_subset S) hS
      (Finset.empty_subset _),
    originalPencilEmptyFaceLaurentEquiv_restriction]

def originalPencilFaceToLaurentHom (i : Fin 11)
    (S : Finset GlobalVertex) (hS : S ⊆ originalPencilRays i) :
    OriginalPencilFaceRing i S hS →+* E11LaurentPencilAlgebra :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp
      (Polynomial.mapRingHom (originalPencilFaceToLaurentCoefficientHom S)))
    (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      apply Ideal.mul_mem_left
      change (originalPencilFacePolynomial i S hS).map
        (originalPencilFaceToLaurentCoefficientHom S) ∈ _
      rw [Polynomial.map_map, originalPencilFaceToLaurentCoefficientHom_comp,
        originalPencilPolynomial_map_torus]
      rw [← originalPencilTorusIdeal_eq_canonical i]
      exact Ideal.subset_span (Set.mem_singleton _))

theorem originalPencilFaceToLaurentHom_mk (i : Fin 11)
    (S : Finset GlobalVertex) (hS : S ⊆ originalPencilRays i)
    (f : Polynomial (AddMonoidAlgebra ℂ (originalPencilRayDualMonoid S))) :
    originalPencilFaceToLaurentHom i S hS (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilFaceToLaurentCoefficientHom S)) :=
  Ideal.Quotient.lift_mk _ _ _

def originalPencilOverlapToLaurentHom (i j : Fin 11) :
    OriginalPencilOverlapAlgebra i j →+* E11LaurentPencilAlgebra :=
  originalPencilFaceToLaurentHom i (originalPencilCommonRays i j) Finset.inter_subset_left

theorem originalPencilOverlapToLaurentHom_left (i j : Fin 11) :
    (originalPencilOverlapToLaurentHom i j).comp (originalPencilOverlapLeftHom i j) =
      originalPencilChartToLaurentHom i := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply]
  rw [originalPencilOverlapLeftHom_mk, originalPencilChartToLaurentHom_mk]
  change originalPencilFaceToLaurentHom _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [originalPencilFaceToLaurentHom_mk i (originalPencilCommonRays i j)
    Finset.inter_subset_left, Polynomial.map_map, originalPencilCommonFaceLeft]
  exact congrArg (fun g => Ideal.Quotient.mk (Ideal.span {e11LaurentPencilPolynomial}) (f.map g))
    (originalPencilFaceToLaurentCoefficientHom_comp i (originalPencilCommonRays i j)
      Finset.inter_subset_left)

theorem originalPencilOverlapToLaurentHom_right (i j : Fin 11) :
    (originalPencilOverlapToLaurentHom i j).comp (originalPencilOverlapRightHom i j) =
      originalPencilChartToLaurentHom j := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply]
  rw [originalPencilOverlapRightHom_mk, originalPencilChartToLaurentHom_mk]
  change originalPencilFaceToLaurentHom _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [originalPencilFaceToLaurentHom_mk i (originalPencilCommonRays i j)
    Finset.inter_subset_left, Polynomial.map_map, originalPencilCommonFaceRight]
  exact congrArg (fun g => Ideal.Quotient.mk (Ideal.span {e11LaurentPencilPolynomial}) (f.map g))
    (originalPencilFaceToLaurentCoefficientHom_comp j (originalPencilCommonRays i j)
      Finset.inter_subset_right)

theorem originalPencilLaurentGlobalOpen_eq (i j : Fin 11) :
    originalPencilLaurentGlobalOpen i = originalPencilLaurentGlobalOpen j := by
  have hg :
      originalPencilSchemeLeft i j ≫ originalPencilGlobalFamilyChart i =
        originalPencilSchemeRight i j ≫ originalPencilGlobalFamilyChart j := by
    change originalPencilSchemeLeft i j ≫
      originalPencilGlobalCompleteGate.gluing.glueData.ι i = _
    rw [← originalPencilGlobalCompleteGate.gluing.right_triangle, Category.assoc]
    exact (originalPencilGlobalCompleteGate.gluing.glueData.glue_condition i j).symm
  have hl :
      Spec.map (CommRingCat.ofHom (originalPencilOverlapToLaurentHom i j)) ≫
        originalPencilSchemeLeft i j =
      Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i)
      (S := E11LaurentPencilAlgebra) (originalPencilChartToLaurentHom i)) := by
    rw [originalPencil_spec_map_comp, originalPencilOverlapToLaurentHom_left]
  have hr :
      Spec.map (CommRingCat.ofHom (originalPencilOverlapToLaurentHom i j)) ≫
        originalPencilSchemeRight i j =
      Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra j)
      (S := E11LaurentPencilAlgebra) (originalPencilChartToLaurentHom j)) := by
    rw [originalPencil_spec_map_comp, originalPencilOverlapToLaurentHom_right]
  unfold originalPencilLaurentGlobalOpen
  rw [← hl, ← hr, Category.assoc, Category.assoc, hg]

/-- Bounded B1-I consumer: all eleven original torus opens have the exact
canonical Laurent equation and full original parameter, on the actual family. -/
theorem originalPencilLaurent_consumer (i : Fin 11) :
    IsOpenImmersion (originalPencilLaurentGlobalOpen i) ∧
      originalPencilLaurentGlobalOpen i ≫ originalPencilGlobalFamilyParameter =
        e11LaurentPencilParameter ∧
      (originalPencilChartToLaurentHom i).comp (originalPencilChartToParameterHom i) =
        e11LaurentPencilToParameterHom :=
  ⟨inferInstance, originalPencilLaurentGlobalOpen_over_parameter i,
    originalPencilChartToLaurentHom_over_parameter i⟩

end
end E11Paper1
