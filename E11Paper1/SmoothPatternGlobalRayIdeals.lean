module

public import E11Paper1.SmoothPatternRayGeneratorTransition
public import E11Paper1.AffineIdealSheafBaseChange
public import E11Paper1.IdealSheafFiniteDescent
public import E11Paper1.E11ToricLocalFamily
public import E11Paper1.E11GlobalRayStratumSmoothness

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/-!
# Global ray ideals and the literal zero fibre on the smooth pattern scheme

General ideal-sheaf algebra (affine ideal sheaves as a semiring/lattice
homomorphism, open restriction of products and finite suprema, and
extensionality over the charts of a glue datum), followed by the effective
descent of the actual ray ideals along the fixed eight-chart glue data and
the chart restriction of the kernel of the literal zero-fibre immersion.
-/

/-! ## Affine ideal sheaves -/

theorem specIdealSheafOfIdeal_eq_equiv_symm {A : Type} [CommRing A] (I : Ideal A) :
    specIdealSheafOfIdeal I =
      Scheme.IdealSheafData.equivOfIsAffine.symm
        (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := rfl

theorem smoothPattern_specIdealSheafOfIdeal_mul {A : Type} [CommRing A] (I J : Ideal A) :
    specIdealSheafOfIdeal (I * J) = specIdealSheafOfIdeal I * specIdealSheafOfIdeal J := by
  simp only [specIdealSheafOfIdeal_eq_equiv_symm, Ideal.map_mul]
  exact map_mul _ _ _

theorem specIdealSheafOfIdeal_prod {A : Type} [CommRing A] {ι : Type*}
    (S : Finset ι) (I : ι → Ideal A) :
    specIdealSheafOfIdeal (∏ i ∈ S, I i) = ∏ i ∈ S, specIdealSheafOfIdeal (I i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, specIdealSheafOfIdeal_top A]
    rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, smoothPattern_specIdealSheafOfIdeal_mul, ih]

/-! ## Open restriction -/

theorem smoothPattern_idealSheaf_comap_mul_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_mul,
    Pi.mul_apply, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let e := (f.appIso U).commRingCatIsoToRingEquiv
  have h : ∀ K : Ideal Γ(Y, f ''ᵁ U), Ideal.comap (f.appIso U).inv.hom K =
      Ideal.map e.toRingHom K := fun K => Ideal.comap_symm e
  rw [h, h, h, Ideal.map_mul]

theorem idealSheaf_comap_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (⊤ : Y.IdealSheafData).comap f = ⊤ :=
  Scheme.IdealSheafData.comap_top f

theorem idealSheaf_comap_prod_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {ι : Type*} (S : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ S, I i).comap f = ∏ i ∈ S, (I i).comap f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact idealSheaf_comap_top f
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      smoothPattern_idealSheaf_comap_mul_of_isOpenImmersion, ih]

/-! ## Extensionality over the charts of a glue datum -/

theorem idealSheaf_ext_of_glueData (D : Scheme.GlueData.{u}) (hU : ∀ i, IsAffine (D.U i))
    {I J : D.glued.IdealSheafData} (h : ∀ i, I.comap (D.ι i) = J.comap (D.ι i)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun i => ⟨D.ι i ''ᵁ ⊤, (@isAffineOpen_top _ (hU i)).image_of_isOpenImmersion _⟩) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨y, trivial, rfl⟩⟩
  · intro i
    have hi := congrArg (fun K => K.ideal ⟨⊤, @isAffineOpen_top _ (hU i)⟩) (h i)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hi
    let e := ((D.ι i).appIso (⊤ : (D.U i).Opens)).commRingCatIsoToRingEquiv
    exact Ideal.comap_injective_of_surjective e.symm.toRingHom e.symm.surjective hi

/-! ## Effective descent of the actual ray ideals -/

section Pattern

variable (R : Type) [CommRing R] (P : List SmoothCell)
  (hP : P ∈ smoothDistinctPatternCellLists)

theorem smoothPatternGlueData_ι_quasiCompact (i : Fin P.length) :
    QuasiCompact ((smoothPatternGlueData R P hP).ι i) :=
  schemeGlueData_ι_quasiCompact_of_affine_overlaps (smoothPatternGlueData R P hP)
    (fun _ => inferInstanceAs (IsAffine (Spec _)))
    (fun _ _ => inferInstanceAs (IsAffine (Spec _))) i

/-- The chart ray ideals agree on every actual overlap of the fixed glue data. -/
theorem smoothPatternRayIdeal_overlapCompatible (r : SmoothRay) (i j : Fin P.length) :
    (specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get i) r})).comap
        ((smoothPatternGlueData R P hP).f i j) =
      (specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get j) r})).comap
        ((smoothPatternGlueData R P hP).t i j ≫ (smoothPatternGlueData R P hP).f j i) := by
  refine Eq.trans ?_ (Scheme.IdealSheafData.comap_comp
    (specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get j) r}))
    ((smoothPatternGlueData R P hP).t i j) ((smoothPatternGlueData R P hP).f j i)).symm
  change (specIdealSheafOfIdeal _).comap
      (Spec.map (CommRingCat.ofHom (algebraMap _ _))) =
    ((specIdealSheafOfIdeal _).comap (Spec.map (CommRingCat.ofHom (algebraMap _ _)))).comap
      (specIsoOfRingEquiv (smoothCellCommonFaceTransition R (P.get i)
        (smoothPatternGet_isUnit P hP i) (P.get j) (smoothPatternGet_isUnit P hP j))).hom
  rw [specIdealSheafOfIdeal_comap_specMap_any, specIdealSheafOfIdeal_comap_specMap_any,
    specIdealSheafOfIdeal_comap_specIso]
  congr 1
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    ← smoothCellCommonFaceTransition_rayIdeal R (P.get i) (smoothPatternGet_isUnit P hP i)
      (P.get j) (smoothPatternGet_isUnit P hP j) (smoothDistinctPattern_cell_injective hP i)
      (smoothDistinctPattern_cell_injective hP j) r]
  exact (Ideal.map_of_equiv _).symm

/-- Effective descent: the fixed global ray ideal restricts on every chart to
the principal ideal of the intrinsic ray generator. -/
theorem smoothPatternGlobalRayIdeal_chart (r : SmoothRay) (i : Fin P.length) :
    (⨅ j : Fin P.length,
        (specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get j) r})).map
          ((smoothPatternGlueData R P hP).ι j)).comap ((smoothPatternGlueData R P hP).ι i) =
      specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get i) r}) :=
  haveI : Finite (smoothPatternGlueData R P hP).J := inferInstanceAs (Finite (Fin P.length))
  (idealSheaf_finiteDescent_chart_eq (smoothPatternGlueData R P hP)
    (fun j => specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator R (P.get j) r}))
    (smoothPatternRayIdeal_overlapCompatible R P hP r)
    (smoothPatternGlueData_ι_quasiCompact R P hP) i).symm

end Pattern

/-! ## The literal zero fibre -/

instance polynomialZeroLocusι_isClosedImmersion (R : Type u) [CommRing R] :
    IsClosedImmersion (polynomialZeroLocusι R) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem polynomialZeroLocusι_ker (R : Type u) [CommRing R] :
    (polynomialZeroLocusι R).ker =
      specIdealSheafOfIdeal (Ideal.span {(Polynomial.X : Polynomial R)}) :=
  specQuotientKer_eq_specIdealSheafOfIdeal _

/-- On any open piece mapping to the chart parameter `t ↦ X₀X₁X₂X₃`, the kernel of
the literal zero-fibre immersion is the full squarefree coordinate-product ideal. -/
theorem zeroFiberKer_comap_of_chartParameter (R : Type) [CommRing R] {X : Scheme}
    (g : X ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ X)
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    (pullback.fst g (polynomialZeroLocusι R)).ker.comap u =
      specIdealSheafOfIdeal (Ideal.span {∏ k : Fin 4,
        (MvPolynomial.X k : MvPolynomial (Fin 4) R)}) := by
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_comp,
    hu, polynomialZeroLocusι_ker, smoothChartToParameterSpec,
    specIdealSheafOfIdeal_comap_specMap_any, Ideal.map_span, Set.image_singleton]
  congr 2
  simp [smoothParameterToChart]

end

end E11Paper1
