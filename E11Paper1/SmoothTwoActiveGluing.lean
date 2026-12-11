module

public import E11Paper1.SmoothTwoActiveOverlap
public import E11Paper1.SmoothTwoActiveChartSNC
public import E11Paper1.ToricSchemeGluing
public import E11Paper1.E11ToricLocalFamily

@[expose] public section

/-!
# Effective gluing of the two explicit `r = 2` charts

The two explicit two-active charts `Spec B[a,b]` of `SmoothTwoActiveCharts`
(original `s = ab`, `xᵢ = a`, `x_other = u⁻¹ab²`) are glued along the actual
principal-open overlap `D(b)` of `SmoothTwoActiveOverlap`, using the constructed
involutive transition.  For two charts the triple-overlap cocycle is vacuous
(there are no three pairwise distinct indices in `Fin 2`), so Mathlib's
`GlueData'` produces genuine scheme glue data.

On the glued scheme we construct, from the chart refinement maps:

* the global refinement morphism to the literal quotient
  `Spec B[s,x₀,x₁]/(s² - u x₀x₁)`;
* the global structure morphism to `Spec B`, which is smooth;
* the global ORIGINAL parameter `t ↦ s`, obtained by composing the refinement
  with the literal parameter map, restricting to `t ↦ ab` on both charts;
* the literal zero fibre of that parameter, with its chart restrictions
  canonically `Spec B[a,b]/(ab)`, reduced when `B` is a domain.

For the original spectator coefficients the refinement is further composed with
the identification of the literal spectator localization of the ORIGINAL
quotient `R[s,x₀,…,x₃]/(s² - x₀x₁x₂x₃)`, and strict normal crossings are
transported to every point of the glued scheme.
-/

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-! ## Generic facts -/

theorem fin_two_no_three_distinct (i j k : Fin 2) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : False := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Compatibility of chart morphisms off the diagonal implies compatibility for the
glue data obtained from `GlueData'`. -/
theorem glueData'_ofGlueData'_compatible (D : CategoryTheory.GlueData' Scheme.{0})
    {S : Scheme.{0}} (g : ∀ i, D.U i ⟶ S)
    (h : ∀ i j (hij : i ≠ j), D.f i j hij ≫ g i = D.t i j hij ≫ D.f j i hij.symm ≫ g j)
    (i j : D.J) :
    (CategoryTheory.GlueData.ofGlueData' D).f i j ≫ g i =
      ((CategoryTheory.GlueData.ofGlueData' D).t i j ≫
        (CategoryTheory.GlueData.ofGlueData' D).f j i) ≫ g j := by
  classical
  by_cases hij : i = j
  · subst hij
    simp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f']
  · simp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', hij,
      Ne.symm hij, h i j hij]

/-- The chart restriction of the literal zero fibre of a parameter that restricts to a
principal parameter `t ↦ b` on an affine chart. -/
def principalChartZeroFiberIso {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b))) :
    pullback v (pullback.fst g (polynomialZeroLocusι R)) ≅
      Spec (CommRingCat.of (A ⧸ Ideal.span {b})) :=
  pullbackRightPullbackFstIso g (polynomialZeroLocusι R) v ≪≫
    pullback.congrHom hv rfl ≪≫ (principalZeroFiber_isPullback (R := R) b).isoPullback.symm

theorem principalChartZeroFiberIso_inv_fst {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b))) :
    (principalChartZeroFiberIso b g v hv).inv ≫ pullback.fst v _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) := by
  unfold principalChartZeroFiberIso
  erw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc, Category.assoc,
    pullbackRightPullbackFstIso_inv_fst, pullback.congrHom_inv, pullback.map,
    pullback.lift_fst, Category.comp_id]
  exact IsPullback.isoPullback_hom_fst _

/-- The open immersion of the chart quotient spectrum into the literal fibre. -/
def principalChartZeroFiberι {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b))) :
    Spec (CommRingCat.of (A ⧸ Ideal.span {b})) ⟶ pullback g (polynomialZeroLocusι R) :=
  (principalChartZeroFiberIso b g v hv).inv ≫ pullback.snd v _

instance principalChartZeroFiberι_isOpenImmersion {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b))) :
    IsOpenImmersion (principalChartZeroFiberι b g v hv) := by
  unfold principalChartZeroFiberι
  infer_instance

theorem principalChartZeroFiberι_comp {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b))) :
    principalChartZeroFiberι b g v hv ≫ pullback.fst g (polynomialZeroLocusι R) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) ≫ v := by
  rw [principalChartZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    principalChartZeroFiberIso_inv_fst]

/-! ## The glue data -/

variable (B : Type) [CommRing B] (u : Bˣ)

instance smoothTwoOverlapOpen_isOpenImmersion_inst :
    IsOpenImmersion (smoothTwoOverlapOpen B) :=
  smoothTwoOverlapOpen_isOpenImmersion B

theorem smoothTwoOverlapSpecIso_hom_hom :
    (smoothTwoOverlapSpecIso B u).hom ≫ (smoothTwoOverlapSpecIso B u).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (smoothTwoOverlapTransitionHom B u)) ≫
    Spec.map (CommRingCat.ofHom (smoothTwoOverlapTransitionHom B u)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext1
  exact smoothTwoOverlapTransitionHom_involutive B u

/-- Off-diagonal glue data of the two explicit `r = 2` charts. -/
def smoothTwoCategoryGlueData' : CategoryTheory.GlueData' Scheme.{0} where
  J := Fin 2
  U _ := Spec (CommRingCat.of (MvPolynomial (Fin 2) B))
  V _ _ _ := Spec (CommRingCat.of (SmoothTwoOverlapRing B))
  f _ _ _ := smoothTwoOverlapOpen B
  f_mono _ _ _ := inferInstance
  f_hasPullback _ _ _ _ _ := inferInstance
  t _ _ _ := (smoothTwoOverlapSpecIso B u).hom
  t' i j k hij hik hjk := (fin_two_no_three_distinct i j k hij hik hjk).elim
  t_fac i j k hij hik hjk := (fin_two_no_three_distinct i j k hij hik hjk).elim
  t_inv _ _ _ := smoothTwoOverlapSpecIso_hom_hom B u
  cocycle i j k hij hik hjk := (fin_two_no_three_distinct i j k hij hik hjk).elim

/-- Genuine scheme glue data of the `r = 2` sector. -/
def smoothTwoGlueData : Scheme.GlueData where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (smoothTwoCategoryGlueData' B u)
  f_open i j := by
    classical
    change IsOpenImmersion ((smoothTwoCategoryGlueData' B u).f' i j)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs with h
    · subst j
      infer_instance
    · haveI : IsOpenImmersion ((smoothTwoCategoryGlueData' B u).f i j h) :=
        smoothTwoOverlapOpen_isOpenImmersion B
      exact IsOpenImmersion.comp _ _

/-- The glued `r = 2` sector. -/
abbrev SmoothTwoGlued : Scheme := (smoothTwoGlueData B u).glued

/-! ## Global morphisms -/

theorem smoothTwoGlue_compatible {S : Scheme.{0}}
    (g : ∀ _ : Fin 2, Spec (CommRingCat.of (MvPolynomial (Fin 2) B)) ⟶ S)
    (h : (smoothTwoOverlapSpecIso B u).hom ≫ smoothTwoOverlapOpen B ≫ g 0 =
      smoothTwoOverlapOpen B ≫ g 1) (i j : Fin 2) :
    (smoothTwoGlueData B u).f i j ≫ g i =
      ((smoothTwoGlueData B u).t i j ≫ (smoothTwoGlueData B u).f j i) ≫ g j := by
  apply glueData'_ofGlueData'_compatible (smoothTwoCategoryGlueData' B u) g
  have key : ∀ i j : Fin 2, i ≠ j → smoothTwoOverlapOpen B ≫ g i =
      (smoothTwoOverlapSpecIso B u).hom ≫ smoothTwoOverlapOpen B ≫ g j := by
    have h01 : smoothTwoOverlapOpen B ≫ g 0 =
        (smoothTwoOverlapSpecIso B u).hom ≫ smoothTwoOverlapOpen B ≫ g 1 := by
      rw [← h, ← Category.assoc, smoothTwoOverlapSpecIso_hom_hom, Category.id_comp]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h.symm
    · exact absurd rfl hij
  intro i j hij
  exact key i j hij

/-- The global refinement morphism from the glued sector to the literal quotient. -/
def smoothTwoGluedRefinement :
    SmoothTwoGlued B u ⟶ Spec (CommRingCat.of (SmoothUnitEquationRing B 2 u)) :=
  glueCompatibleMorphisms (smoothTwoGlueData B u) (fun i => smoothTwoUnitRefinementSpecMap B u i)
    (smoothTwoGlue_compatible B u _ (smoothTwoOverlapSpecIso_over_literal B u))

@[reassoc]
theorem ι_smoothTwoGluedRefinement (i : Fin 2) :
    (smoothTwoGlueData B u).ι i ≫ smoothTwoGluedRefinement B u =
      smoothTwoUnitRefinementSpecMap B u i :=
  ι_glueCompatibleMorphisms (smoothTwoGlueData B u) _ _ i

/-- The global ORIGINAL parameter `t ↦ s` of the glued sector. -/
def smoothTwoGluedParameter :
    SmoothTwoGlued B u ⟶ Spec (CommRingCat.of (Polynomial B)) :=
  smoothTwoGluedRefinement B u ≫ smoothTwoUnitParameterSpecMap B u

theorem smoothTwoUnitChartParameterSpecMap_eq_principal :
    smoothTwoUnitChartParameterSpecMap B =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := B)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B))) := by
  unfold smoothTwoUnitChartParameterSpecMap
  congr 2

theorem ι_smoothTwoGluedParameter (i : Fin 2) :
    (smoothTwoGlueData B u).ι i ≫ smoothTwoGluedParameter B u =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := B)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B))) := by
  erw [smoothTwoGluedParameter, ι_smoothTwoGluedRefinement_assoc]
  exact (smoothTwoUnitRefinementSpecMap_over_parameter B u i).trans
    (smoothTwoUnitChartParameterSpecMap_eq_principal B)

/-- The global structure morphism to the coefficient scheme. -/
def smoothTwoGluedStructure : SmoothTwoGlued B u ⟶ Spec (CommRingCat.of B) :=
  smoothTwoGluedRefinement B u ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (SmoothUnitEquationRing B 2 u)))

theorem ι_smoothTwoGluedStructure (i : Fin 2) :
    (smoothTwoGlueData B u).ι i ≫ smoothTwoGluedStructure B u =
      Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin 2) B))) := by
  rw [smoothTwoGluedStructure, ι_smoothTwoGluedRefinement_assoc,
    smoothTwoUnitRefinementSpecMap]
  erw [← Spec.map_comp]
  congr 1
  ext1
  exact (smoothTwoUnitChartHom B u i).comp_algebraMap

/-- The glued `r = 2` total space is smooth over the coefficient scheme. -/
theorem smoothTwoGluedStructure_smooth : Smooth (smoothTwoGluedStructure B u) := by
  apply smooth_of_smooth_chart_restrictions (smoothTwoGlueData B u)
  intro i
  change Fin 2 at i
  erw [ι_smoothTwoGluedStructure B u i]
  exact smoothTwoUnitChart_structure_smooth B

/-! ## The literal zero fibre of the original parameter -/

/-- The literal fibre of the glued original parameter over `t = 0`. -/
abbrev SmoothTwoGluedZeroFiber : Scheme :=
  pullback (smoothTwoGluedParameter B u) (polynomialZeroLocusι B)

/-- Chart restriction of the literal zero fibre. -/
def smoothTwoGluedZeroFiberChartIso (i : Fin 2) :
    pullback ((smoothTwoGlueData B u).ι i)
        (pullback.fst (smoothTwoGluedParameter B u) (polynomialZeroLocusι B)) ≅
      Spec (CommRingCat.of (SmoothTwoUnitChartCentralFiberRing B)) :=
  principalChartZeroFiberIso _ _ _ (ι_smoothTwoGluedParameter B u i)

/-- The chart quotient spectra as opens of the literal zero fibre. -/
def smoothTwoGluedZeroFiberChartι (i : Fin 2) :
    Spec (CommRingCat.of (SmoothTwoUnitChartCentralFiberRing B)) ⟶
      SmoothTwoGluedZeroFiber B u :=
  principalChartZeroFiberι _ _ _ (ι_smoothTwoGluedParameter B u i)

instance smoothTwoGluedZeroFiberChartι_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (smoothTwoGluedZeroFiberChartι B u i) := by
  exact @principalChartZeroFiberι_isOpenImmersion B (MvPolynomial (Fin 2) B)
    _ _ _ (MvPolynomial.X 0 * MvPolynomial.X 1) _ (smoothTwoGluedParameter B u)
    ((smoothTwoGlueData B u).ι i) ((smoothTwoGlueData B u).ι_isOpenImmersion i)
    (ι_smoothTwoGluedParameter B u i)

theorem smoothTwoGluedZeroFiberChartι_comp (i : Fin 2) :
    smoothTwoGluedZeroFiberChartι B u i ≫
        pullback.fst (smoothTwoGluedParameter B u) (polynomialZeroLocusι B) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)}))) ≫
        (smoothTwoGlueData B u).ι i :=
  principalChartZeroFiberι_comp _ _ _ _

/-- The two chart quotient spectra cover the literal zero fibre. -/
theorem smoothTwoGluedZeroFiber_chart_cover (z : ↥(SmoothTwoGluedZeroFiber B u)) :
    ∃ i y, smoothTwoGluedZeroFiberChartι B u i y = z := by
  obtain ⟨i, x, hx⟩ := (smoothTwoGlueData B u).ι_jointly_surjective
    (pullback.fst (smoothTwoGluedParameter B u) (polynomialZeroLocusι B) z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨i, (smoothTwoGluedZeroFiberChartIso B u i).hom w, ?_⟩
  change Fin 2 at i
  let e := smoothTwoGluedZeroFiberChartIso B u i
  let p := pullback.snd ((smoothTwoGlueData B u).ι i)
    (pullback.fst (smoothTwoGluedParameter B u) (polynomialZeroLocusι B))
  change (e.hom ≫ e.inv ≫ p) w = z
  exact (congrArg (fun f => f w) (Iso.hom_inv_id_assoc e p)).trans hw

/-- The literal zero fibre of the glued sector is reduced over a domain. -/
theorem smoothTwoGluedZeroFiber_isReduced [IsDomain B] :
    AlgebraicGeometry.IsReduced (SmoothTwoGluedZeroFiber B u) := by
  let 𝒰 := (smoothTwoGlueData B u).openCover.pullback₂
    (pullback.fst (smoothTwoGluedParameter B u) (polynomialZeroLocusι B))
  haveI : _root_.IsReduced (SmoothTwoUnitChartCentralFiberRing B) :=
    smoothTwoUnitChartCentralFiber_reduced B
  haveI : ∀ i, AlgebraicGeometry.IsReduced (𝒰.X i) := fun i => by
    let e := smoothTwoGluedZeroFiberChartIso B u i
    letI : IsIso e.hom := e.isIso_hom
    letI hopen : IsOpenImmersion e.hom := inferInstance
    exact @isReduced_of_isOpenImmersion _ _ e.hom hopen inferInstance
  exact AlgebraicGeometry.IsReduced.of_openCover _ 𝒰

end

end E11Paper1
