module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Gate
public import E11Paper1.Chart4.OriginalPencilBZeroQuadraticGluing
public import E11Paper1.Chart4.OriginalPencilBZeroModificationCover
public import E11Paper1.Chart4.BZeroQuadraticSubstitution

@[expose] public section

/-!
# The bounded gate BZERO-CHART1-LITERAL-QUADRATIC

The literal pullback of the glued local modified family `BZeroChart1OrderedModifiedFamily`
along `Spec.map (squareParameterRingHom ℂ)` (`t = s²`), with:

* Q1: its new parameter `s`, its maps to the modified family, the R54 patch and the fixed
  `OriginalPencilGlobalFamily`, and the literal identity `t = s²`;
* Q2: four affine chart pullback isomorphisms with the actual `AdjoinRoot` algebras
  `A_c[s]/(s² - t)`, open embeddings, an all-point cover, and the explicit identification of each
  chart algebra with the raw quotient after coordinate 4 is replaced by `s²`;
* Q3: the base change of the six existing pair-intersection pullback squares;
* Q4: the literal `s = 0` fibre, its four quotient charts, open embeddings, all-point cover, and a
  scheme isomorphism with the old literal `t = 0` fibre of the modified family commuting with the
  maps;
* Q5: the consumer `bZeroChart1LiteralQuadratic_completeGate`, including smoothness of the
  third x2 quadratic chart transported from `bZeroThirdX2QuadChart_smooth`.

Scope: this is NOT a claim that the whole quadratic family is smooth or that its `s = 0` fibre is
strict SNC; only the third x2 quadratic chart is proved smooth.  No normalization, refinement or
global T1-F statement.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Generic categorical helpers -/

/-- Base change of a pullback square `P = X ×_Z Y` along `p : Z' ⟶ Z`. -/
theorem isPullback_baseChange {C : Type*} [Category C] [HasPullbacks C] {P X Y Z Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    (p : Z' ⟶ Z) :
    IsPullback (pullback.map (fst ≫ f) p f p fst (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.map (fst ≫ f) p g p snd (𝟙 _) (𝟙 _) (by simp [h.w]) (by simp))
      (pullback.snd f p) (pullback.snd g p) := by
  have S1 : IsPullback (pullback.map (fst ≫ f) p f p fst (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (fst ≫ f) p) (pullback.fst f p) fst := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f p) (h₂₂ := f) (v₁₃ := p) ?_ (by simp)
      (IsPullback.of_hasPullback f p).flip
    simpa using (IsPullback.of_hasPullback (fst ≫ f) p).flip
  have outer := S1.paste_vert h
  refine IsPullback.of_bot (v₂₁ := pullback.fst g p) (v₂₂ := p) (h₃₁ := g) ?_ (by simp)
    (IsPullback.of_hasPullback g p).flip
  convert outer using 1
  · simp
  · simp [pullback.condition]

/-- Transport a pullback square along isomorphisms of its two legs. -/
theorem isPullback_iso_legs {C : Type*} [Category C] {P X Y Z X' Y' : C}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g)
    (e : X ≅ X') (e' : Y ≅ Y') :
    IsPullback (a ≫ e.hom) (b ≫ e'.hom) (e.inv ≫ f) (e'.inv ≫ g) :=
  IsPullback.of_iso h (Iso.refl _) e e' (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-! ## Q1: the literal pullback along `t = s²` -/

/-- **The literal quadratic pullback** of the glued local modified family along
`Spec.map (squareParameterRingHom ℂ)`. -/
abbrev BZeroChart1QuadraticFamily : Scheme :=
  pullback bZeroChart1Parameter bZeroIncidenceSquareParameter

/-- The projection to the (pre-quadratic) modified family. -/
def bZeroChart1QuadToModified : BZeroChart1QuadraticFamily ⟶ BZeroChart1OrderedModifiedFamily :=
  pullback.fst _ _

/-- The new parameter `s`. -/
def bZeroChart1QuadParameter :
    BZeroChart1QuadraticFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pullback.snd _ _

/-- The full ORIGINAL parameter `t` on the quadratic family. -/
def bZeroChart1QuadOriginalParameter :
    BZeroChart1QuadraticFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroChart1QuadToModified ≫ bZeroChart1Parameter

/-- The morphism to the R54 patch. -/
def bZeroChart1QuadToIncidence : BZeroChart1QuadraticFamily ⟶ BZeroIncidenceGluedFamily :=
  bZeroChart1QuadToModified ≫ bZeroChart1ToIncidence

/-- The morphism to the fixed ORIGINAL global family. -/
def bZeroChart1QuadToGlobal : BZeroChart1QuadraticFamily ⟶ OriginalPencilGlobalFamily :=
  bZeroChart1QuadToModified ≫ bZeroChart1ToGlobal

theorem bZeroChart1Quad_isPullback :
    IsPullback bZeroChart1QuadToModified bZeroChart1QuadParameter bZeroChart1Parameter
      bZeroIncidenceSquareParameter :=
  IsPullback.of_hasPullback _ _

/-- **`t = s²`** for the full original parameter on the quadratic family. -/
theorem bZeroChart1Quad_t_eq_s_sq :
    bZeroChart1QuadOriginalParameter = bZeroChart1QuadParameter ≫ bZeroIncidenceSquareParameter :=
  pullback.condition

/-- **`t = s²`** through the original global family. -/
theorem bZeroChart1Quad_literal_square :
    bZeroChart1QuadToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroChart1QuadParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroChart1QuadToGlobal, Category.assoc, ← bZeroChart1Parameter_eq_global]
  exact pullback.condition

theorem bZeroChart1QuadToGlobal_eq :
    bZeroChart1QuadToGlobal = bZeroChart1QuadToIncidence ≫ bZeroIncidenceGluedToGlobal := by
  rw [bZeroChart1QuadToGlobal, bZeroChart1QuadToIncidence, bZeroChart1ToGlobal, Category.assoc]

/-! ## Generic quadratic chart of a principal-parameter affine chart -/

section generic
variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The actual pullback of an affine chart with principal parameter `t ↦ b` along `t = s²`
is `Spec (A[s]/(s² - b))`. -/
def quadChartPullbackIso (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    pullback v (pullback.fst g bZeroIncidenceSquareParameter) ≅
      Spec (CommRingCat.of (QuadraticEquationAlgebra b)) :=
  pullbackRightPullbackFstIso g bZeroIncidenceSquareParameter v ≪≫
    pullback.congrHom hv rfl ≪≫
      (quadraticParameterBaseChange_isPullback (algebraMap ℂ A) b).isoPullback.symm

/-- The chart embedding `Spec (A[s]/(s² - b)) ⟶ Y ×_{t} A¹_s`. -/
def quadChartι (b : A) {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    Spec (CommRingCat.of (QuadraticEquationAlgebra b)) ⟶
      pullback g bZeroIncidenceSquareParameter :=
  (quadChartPullbackIso b g v hv).inv ≫ pullback.snd v _

instance quadChartι_isOpenImmersion (b : A) {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ))) (v : Spec (CommRingCat.of A) ⟶ Y)
    [IsOpenImmersion v]
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    IsOpenImmersion (quadChartι b g v hv) := by
  unfold quadChartι; infer_instance

theorem quadChartPullbackIso_inv_fst (b : A) {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ))) (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    (quadChartPullbackIso b g v hv).inv ≫ pullback.fst v _ =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C b))) := by
  simp only [quadChartPullbackIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackRightPullbackFstIso_inv_fst, pullback.congrHom_inv]
  erw [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_fst, Category.comp_id]
  exact IsPullback.isoPullback_hom_fst _

/-- On the chart, the projection to `Y` is `Spec (A → A[s]/(s² - b))` followed by `v`. -/
theorem quadChartι_fst (b : A) {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ))) (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    quadChartι b g v hv ≫ pullback.fst g _ =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C b))) ≫ v := by
  rw [quadChartι, Category.assoc, ← pullback.condition, ← Category.assoc,
    quadChartPullbackIso_inv_fst]

/-- On the chart, the new parameter `s` is the adjoined root. -/
theorem quadChartι_snd (b : A) {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ))) (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b))) :
    quadChartι b g v hv ≫ pullback.snd g _ =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C b)))) := by
  have e : quadraticRootParameterHom (algebraMap ℂ A) b =
      principalParameterHom (R := ℂ) (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C b)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [quadraticRootParameterHom, principalParameterHom, AdjoinRoot.algebraMap_eq']
    · simp [quadraticRootParameterHom, principalParameterHom]
  rw [← e]
  simp only [quadChartι, quadChartPullbackIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_inv]
  erw [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_snd, Category.comp_id]
  exact IsPullback.isoPullback_hom_snd _

theorem quadChartι_cover (b : A) {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ))) (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b)))
    (z : ↥(pullback g bZeroIncidenceSquareParameter)) (x : Spec (CommRingCat.of A))
    (hx : v x = pullback.fst g bZeroIncidenceSquareParameter z) :
    ∃ w, quadChartι b g v hv w = z := by
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨(quadChartPullbackIso b g v hv).hom w, ?_⟩
  rw [← hw, quadChartι, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]

end generic

/-! ## Q2: the four actual quadratic charts -/

/-- The raw relations of the four whole charts `S, P, Q, R`. -/
def bZeroChart1ChartRels : BZeroChart1Chart → Fin 2 → BZeroIncidenceAmbient
  | .sparse => bZeroIncidenceRelations .sparse
  | .secondSlope => bZeroSecondRelations .slope
  | .thirdX2 => bZeroThirdRelations .x2
  | .thirdSlope => bZeroThirdRelations .slope

/-- The four whole charts as `Spec` of raw quotients `ℂ[x0,…,x5] ⧸ (rels)`. -/
def bZeroChart1RawChartι : (c : BZeroChart1Chart) →
    (Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c))) ⟶
      BZeroChart1OrderedModifiedFamily)
  | .sparse => bZeroChart1ι .sparse
  | .secondSlope => bZeroChart1ι .secondSlope
  | .thirdX2 => bZeroChart1ι .thirdX2
  | .thirdSlope => bZeroChart1ι .thirdSlope

instance bZeroChart1RawChartι_isOpenImmersion (c : BZeroChart1Chart) :
    IsOpenImmersion (bZeroChart1RawChartι c) := by
  cases c
  · exact bZeroChart1ι_isOpenImmersion .sparse
  · exact bZeroChart1ι_isOpenImmersion .secondSlope
  · exact bZeroChart1ι_isOpenImmersion .thirdX2
  · exact bZeroChart1ι_isOpenImmersion .thirdSlope

theorem bZeroChart1RawChartι_cover (x : BZeroChart1OrderedModifiedFamily) :
    ∃ c y, bZeroChart1RawChartι c y = x := by
  obtain ⟨c, y, hy⟩ := bZeroChart1_chart_cover x
  cases c
  · exact ⟨.sparse, y, hy⟩
  · exact ⟨.secondSlope, y, hy⟩
  · exact ⟨.thirdX2, y, hy⟩
  · exact ⟨.thirdSlope, y, hy⟩

/-- The full ORIGINAL parameter `t` is coordinate 4 on every chart. -/
theorem bZeroChart1RawChartι_parameter (c : BZeroChart1Chart) :
    bZeroChart1RawChartι c ≫ bZeroChart1Parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels c)))) := by
  cases c
  · exact bZeroChart1ι_parameter_sparse
  · exact bZeroChart1ι_parameter_secondSlope
  · exact bZeroChart1ι_parameter_thirdX2
  · exact bZeroChart1ι_parameter_thirdSlope

/-- The actual quadratic chart algebra `A_c[s]/(s² - t)` (`AdjoinRoot`). -/
abbrev BZeroChart1QuadChartRing (c : BZeroChart1Chart) :=
  BZeroRawQuadRing (bZeroChart1ChartRels c)

abbrev BZeroChart1QuadChart (c : BZeroChart1Chart) : Scheme :=
  Spec (CommRingCat.of (BZeroChart1QuadChartRing c))

/-- **Q2: the actual chart pullback isomorphisms** `U_c ×_{Mod} Quad ≅ Spec (A_c[s]/(s² - t))`. -/
def bZeroChart1QuadChartIso (c : BZeroChart1Chart) :
    pullback (bZeroChart1RawChartι c) bZeroChart1QuadToModified ≅ BZeroChart1QuadChart c :=
  quadChartPullbackIso _ bZeroChart1Parameter (bZeroChart1RawChartι c)
    (bZeroChart1RawChartι_parameter c)

/-- The quadratic chart open embeddings. -/
def bZeroChart1QuadChartι (c : BZeroChart1Chart) :
    BZeroChart1QuadChart c ⟶ BZeroChart1QuadraticFamily :=
  quadChartι _ bZeroChart1Parameter (bZeroChart1RawChartι c) (bZeroChart1RawChartι_parameter c)

theorem bZeroChart1QuadChartι_eq (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c =
      (bZeroChart1QuadChartIso c).inv ≫ pullback.snd (bZeroChart1RawChartι c) _ := rfl

instance bZeroChart1QuadChartι_isOpenImmersion (c : BZeroChart1Chart) :
    IsOpenImmersion (bZeroChart1QuadChartι c) := by
  unfold bZeroChart1QuadChartι; infer_instance

/-- **All-point cover** of the quadratic family by the four quadratic charts. -/
theorem bZeroChart1QuadChart_cover (z : BZeroChart1QuadraticFamily) :
    ∃ c w, bZeroChart1QuadChartι c w = z := by
  obtain ⟨c, x, hx⟩ := bZeroChart1RawChartι_cover (bZeroChart1QuadToModified z)
  exact ⟨c, quadChartι_cover _ _ _ _ z x hx⟩

/-- On each quadratic chart the projection to the modified family is `A_c → A_c[s]/(s² - t)`
followed by the old chart embedding. -/
theorem bZeroChart1QuadChartι_toModified (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ bZeroChart1QuadToModified =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1RawChartι c :=
  quadChartι_fst _ _ _ _

/-- On each quadratic chart the new parameter `s` is the adjoined root. -/
theorem bZeroChart1QuadChartι_parameter (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ bZeroChart1QuadParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.root _ : BZeroChart1QuadChartRing c))) :=
  quadChartι_snd _ _ _ _

/-- On each quadratic chart the original parameter `t` is (the image of) coordinate 4. -/
theorem bZeroChart1QuadChartι_originalParameter (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ bZeroChart1QuadOriginalParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.of _ (chartX 4) : BZeroChart1QuadChartRing c))) := by
  rw [bZeroChart1QuadOriginalParameter, ← Category.assoc, bZeroChart1QuadChartι_toModified,
    Category.assoc, bZeroChart1RawChartι_parameter, spec_map_comp_ofHom]
  congr 2
  apply Polynomial.ringHom_ext
  · intro r
    simp [principalParameterHom, AdjoinRoot.algebraMap_eq']
  · simp [principalParameterHom]

/-- On each quadratic chart the map to the original global family is the old chart map. -/
theorem bZeroChart1QuadChartι_toGlobal (c : BZeroChart1Chart) :
    bZeroChart1QuadChartι c ≫ bZeroChart1QuadToGlobal =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1RawChartι c ≫
        bZeroChart1ToGlobal := by
  rw [bZeroChart1QuadToGlobal, ← Category.assoc, bZeroChart1QuadChartι_toModified,
    Category.assoc]

/-- The old chart maps to the original global family (unchanged R54 / second / third chart maps). -/
theorem bZeroChart1RawChartι_toGlobal :
    bZeroChart1RawChartι .sparse ≫ bZeroChart1ToGlobal = bZeroIncidenceChartToGlobal .sparse ∧
    bZeroChart1RawChartι .secondSlope ≫ bZeroChart1ToGlobal = bZeroSecondChartToGlobal .slope ∧
    bZeroChart1RawChartι .thirdX2 ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .x2 ∧
    bZeroChart1RawChartι .thirdSlope ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .slope :=
  bZeroChart1ι_toGlobal

/-! ### Explicit quotient-algebra identification after `x4 ↦ s²` -/

/-- **Q2: each actual quadratic chart is `Spec` of the raw quotient with coordinate 4 replaced by
`s²`** (`s` becomes coordinate 4). -/
def bZeroChart1QuadChartSubstIso (c : BZeroChart1Chart) :
    pullback (bZeroChart1RawChartι c) bZeroChart1QuadToModified ≅
      Spec (CommRingCat.of (BZeroQuadSubstRing (bZeroChart1ChartRels c))) :=
  haveI := isIso_spec_ringEquiv (bZeroQuadSubstEquiv (bZeroChart1ChartRels c)).toRingEquiv
  bZeroChart1QuadChartIso c ≪≫
    (asIso (Spec.map (CommRingCat.ofHom
      (bZeroQuadSubstEquiv (bZeroChart1ChartRels c)).toRingEquiv.toRingHom))).symm

/-- The substituted relations of the four charts, explicitly. -/
theorem bZeroChart1ChartRels_subst :
    bZeroQuadSubstRelations (bZeroChart1ChartRels .thirdX2) = bZeroThirdX2QuadRelations ∧
    (∀ c j, bZeroQuadSubstRelations (bZeroChart1ChartRels c) j =
      BZeroSaturationTask.substVar 4 (MvPolynomial.X 4 ^ 2) (bZeroChart1ChartRels c j)) :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ### Smoothness of the third x2 quadratic chart -/

/-- **The actual third x2 quadratic chart algebra is smooth over `ℂ`**, transported from the
substituted-quotient smoothness `bZeroThirdX2QuadChart_smooth` through the Q2 identification. -/
theorem bZeroChart1QuadChart_thirdX2_algebraSmooth :
    Algebra.Smooth ℂ (BZeroChart1QuadChartRing .thirdX2) := by
  haveI : Algebra.Smooth ℂ (BZeroQuadSubstRing (bZeroChart1ChartRels .thirdX2)) :=
    bZeroThirdX2QuadChart_smooth
  exact Algebra.Smooth.of_equiv (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).symm

/-- The structure morphism of the quadratic family to `Spec ℂ` (through `s`). -/
def bZeroChart1QuadStructureMap : BZeroChart1QuadraticFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroChart1QuadParameter ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

/-- **The open third x2 quadratic chart of the quadratic family is smooth over `Spec ℂ`.** -/
theorem bZeroChart1QuadChart_thirdX2_smooth :
    Smooth (bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadStructureMap) := by
  rw [bZeroChart1QuadStructureMap, ← Category.assoc, bZeroChart1QuadChartι_parameter]
  haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
  exact smooth_of_principalParameter _

/-! ## Q3: base change of the six pair intersections -/

/-- The base-changed overlap `V ×_{Mod} Quad` mapped to the first quadratic chart. -/
def bZeroChart1QuadOverlapFst {V : Scheme} {c : BZeroChart1Chart}
    (fst : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c)))) :
    pullback (fst ≫ bZeroChart1RawChartι c) bZeroChart1QuadToModified ⟶ BZeroChart1QuadChart c :=
  pullback.map (fst ≫ bZeroChart1RawChartι c) bZeroChart1QuadToModified
    (bZeroChart1RawChartι c) bZeroChart1QuadToModified fst (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
    (bZeroChart1QuadChartIso c).hom

/-- The base-changed overlap mapped to the second quadratic chart. -/
def bZeroChart1QuadOverlapSnd {V : Scheme} {c c' : BZeroChart1Chart}
    (fst : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c))))
    (snd : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c'))))
    (w : fst ≫ bZeroChart1RawChartι c = snd ≫ bZeroChart1RawChartι c') :
    pullback (fst ≫ bZeroChart1RawChartι c) bZeroChart1QuadToModified ⟶ BZeroChart1QuadChart c' :=
  pullback.map (fst ≫ bZeroChart1RawChartι c) bZeroChart1QuadToModified
    (bZeroChart1RawChartι c') bZeroChart1QuadToModified snd (𝟙 _) (𝟙 _) (by simp [w])
    (by simp) ≫ (bZeroChart1QuadChartIso c').hom

/-- **Base change of an existing pair-intersection pullback square** to the quadratic charts. -/
theorem bZeroChart1Quad_baseChange_square {V : Scheme} {c c' : BZeroChart1Chart}
    {fst : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c)))}
    {snd : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c')))}
    (h : IsPullback fst snd (bZeroChart1RawChartι c) (bZeroChart1RawChartι c')) :
    IsPullback (bZeroChart1QuadOverlapFst fst) (bZeroChart1QuadOverlapSnd fst snd h.w)
      (bZeroChart1QuadChartι c) (bZeroChart1QuadChartι c') :=
  isPullback_iso_legs (isPullback_baseChange h bZeroChart1QuadToModified)
    (bZeroChart1QuadChartIso c) (bZeroChart1QuadChartIso c')

/-- **Effective overlap coherence**: on a base-changed overlap the two chart routes agree in the
quadratic family, hence on the maps to the original global family, `t` and `s`. -/
theorem bZeroChart1Quad_overlap_coherence {V : Scheme} {c c' : BZeroChart1Chart}
    {fst : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c)))}
    {snd : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c')))}
    (h : IsPullback fst snd (bZeroChart1RawChartι c) (bZeroChart1RawChartι c')) :
    bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c =
        bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ∧
    bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫ bZeroChart1QuadToGlobal =
        bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
          bZeroChart1QuadToGlobal ∧
    bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫
        bZeroChart1QuadOriginalParameter =
      bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
        bZeroChart1QuadOriginalParameter ∧
    bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫ bZeroChart1QuadParameter =
      bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
        bZeroChart1QuadParameter := by
  have w := (bZeroChart1Quad_baseChange_square h).w
  refine ⟨w, ?_, ?_, ?_⟩ <;> rw [reassoc_of% w]

/-- The existing pair-intersection square `QR` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_QR :
    IsPullback bZeroQRInclQ
      bZeroQRInclR
      (bZeroChart1RawChartι .thirdX2) (bZeroChart1RawChartι .thirdSlope) :=
  bZeroChart1_pullback_QR

/-- **Q3: the base change of the existing pair-intersection square `QR`.** -/
theorem bZeroChart1Quad_pullback_QR :
    IsPullback (bZeroChart1QuadOverlapFst (c := .thirdX2) bZeroQRInclQ)
      (bZeroChart1QuadOverlapSnd (c := .thirdX2) (c' := .thirdSlope) bZeroQRInclQ
        bZeroQRInclR bZeroChart1Raw_pullback_QR.w)
      (bZeroChart1QuadChartι .thirdX2) (bZeroChart1QuadChartι .thirdSlope) :=
  bZeroChart1Quad_baseChange_square (c := .thirdX2) (c' := .thirdSlope) (fst := bZeroQRInclQ)
    (snd := bZeroQRInclR) bZeroChart1Raw_pullback_QR

/-- The existing pair-intersection square `PR` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_PR :
    IsPullback bZeroPRInclP
      bZeroPRInclR
      (bZeroChart1RawChartι .secondSlope) (bZeroChart1RawChartι .thirdSlope) :=
  bZeroChart1_pullback_PR

/-- **Q3: the base change of the existing pair-intersection square `PR`.** -/
theorem bZeroChart1Quad_pullback_PR :
    IsPullback (bZeroChart1QuadOverlapFst (c := .secondSlope) bZeroPRInclP)
      (bZeroChart1QuadOverlapSnd (c := .secondSlope) (c' := .thirdSlope) bZeroPRInclP
        bZeroPRInclR bZeroChart1Raw_pullback_PR.w)
      (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope) :=
  bZeroChart1Quad_baseChange_square (c := .secondSlope) (c' := .thirdSlope) (fst := bZeroPRInclP)
    (snd := bZeroPRInclR) bZeroChart1Raw_pullback_PR

/-- The existing pair-intersection square `SP` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_SP :
    IsPullback (bZeroIncidenceOverlapInclusion .sparse)
      bZeroSPInclP
      (bZeroChart1RawChartι .sparse) (bZeroChart1RawChartι .secondSlope) :=
  bZeroChart1_pullback_SP

/-- **Q3: the base change of the existing pair-intersection square `SP`.** -/
theorem bZeroChart1Quad_pullback_SP :
    IsPullback (bZeroChart1QuadOverlapFst (c := .sparse) (bZeroIncidenceOverlapInclusion .sparse))
      (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .secondSlope) (bZeroIncidenceOverlapInclusion .sparse)
        bZeroSPInclP bZeroChart1Raw_pullback_SP.w)
      (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope) :=
  bZeroChart1Quad_baseChange_square (c := .sparse) (c' := .secondSlope) (fst := (bZeroIncidenceOverlapInclusion .sparse))
    (snd := bZeroSPInclP) bZeroChart1Raw_pullback_SP

/-- The existing pair-intersection square `PQ` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_PQ :
    IsPullback (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP)
      (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ)
      (bZeroChart1RawChartι .secondSlope) (bZeroChart1RawChartι .thirdX2) :=
  bZeroChart1_pullback_PQ

/-- **Q3: the base change of the existing pair-intersection square `PQ`.** -/
theorem bZeroChart1Quad_pullback_PQ :
    IsPullback (bZeroChart1QuadOverlapFst (c := .secondSlope) (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP))
      (bZeroChart1QuadOverlapSnd (c := .secondSlope) (c' := .thirdX2) (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP)
        (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ) bZeroChart1Raw_pullback_PQ.w)
      (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdX2) :=
  bZeroChart1Quad_baseChange_square (c := .secondSlope) (c' := .thirdX2) (fst := (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP))
    (snd := (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ)) bZeroChart1Raw_pullback_PQ

/-- The existing pair-intersection square `SR` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_SR :
    IsPullback (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
      (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR)
      (bZeroChart1RawChartι .sparse) (bZeroChart1RawChartι .thirdSlope) :=
  bZeroChart1_pullback_SR

/-- **Q3: the base change of the existing pair-intersection square `SR`.** -/
theorem bZeroChart1Quad_pullback_SR :
    IsPullback (bZeroChart1QuadOverlapFst (c := .sparse) (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
      (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .thirdSlope) (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
        (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroChart1Raw_pullback_SR.w)
      (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .thirdSlope) :=
  bZeroChart1Quad_baseChange_square (c := .sparse) (c' := .thirdSlope) (fst := (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
    (snd := (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR)) bZeroChart1Raw_pullback_SR

/-- The existing pair-intersection square `SQ` with the raw chart embeddings. -/
theorem bZeroChart1Raw_pullback_SQ :
    IsPullback (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
      (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      bZeroQRInclQ)
      (bZeroChart1RawChartι .sparse) (bZeroChart1RawChartι .thirdX2) :=
  bZeroChart1_pullback_SQ

/-- **Q3: the base change of the existing pair-intersection square `SQ`.** -/
theorem bZeroChart1Quad_pullback_SQ :
    IsPullback (bZeroChart1QuadOverlapFst (c := .sparse) (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
      (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .thirdX2) (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
        (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      bZeroQRInclQ) bZeroChart1Raw_pullback_SQ.w)
      (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .thirdX2) :=
  bZeroChart1Quad_baseChange_square (c := .sparse) (c' := .thirdX2) (fst := (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
    (snd := (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
      bZeroQRInclQ)) bZeroChart1Raw_pullback_SQ

/-! ## Q4: the literal `s = 0` fibre -/

/-- **The literal fibre of the new parameter `s` over `s = 0`.** -/
abbrev BZeroChart1QuadZeroFiber : Scheme :=
  pullback bZeroChart1QuadParameter (polynomialZeroLocusι ℂ)

/-- The quotient charts `Spec (A_c[s]/(s² - t) ⧸ (s))` of the literal `s = 0` fibre. -/
def bZeroChart1QuadZeroFiberι (c : BZeroChart1Chart) :
    Spec (CommRingCat.of (BZeroChart1QuadChartRing c ⧸
      Ideal.span {(AdjoinRoot.root _ : BZeroChart1QuadChartRing c)})) ⟶
      BZeroChart1QuadZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroChart1QuadChartι c) (bZeroChart1QuadChartι_parameter c)

instance bZeroChart1QuadZeroFiberι_isOpenImmersion (c : BZeroChart1Chart) :
    IsOpenImmersion (bZeroChart1QuadZeroFiberι c) := by
  unfold bZeroChart1QuadZeroFiberι; infer_instance

/-- **Every point of the literal `s = 0` fibre** lies in one of the four quotient charts. -/
theorem bZeroChart1QuadZeroFiber_cover (z : BZeroChart1QuadZeroFiber) :
    ∃ c w, bZeroChart1QuadZeroFiberι c w = z := by
  obtain ⟨c, x, hx⟩ := bZeroChart1QuadChart_cover
    (pullback.fst bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

/-- `s ↦ s²` restricts to the identity on the closed point `s = 0`. -/
theorem polynomialZeroLocusι_squareParameter :
    polynomialZeroLocusι ℂ ≫ bZeroIncidenceSquareParameter = polynomialZeroLocusι ℂ := by
  rw [polynomialZeroLocusι, bZeroIncidenceSquareParameter, spec_map_comp_ofHom]
  congr 2
  apply Polynomial.ringHom_ext
  · intro r
    simp [squareParameterRingHom]
  · simp only [squareParameterRingHom, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ)}) Polynomial.X = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [h0, zero_pow two_ne_zero]

/-- **Q4 comparison: the literal `s = 0` fibre of the quadratic family is isomorphic, as a
scheme, to the old literal `t = 0` fibre of the modified family.** -/
def bZeroChart1QuadZeroFiberComparison : BZeroChart1QuadZeroFiber ≅ BZeroChart1ZeroFiber :=
  pullbackLeftPullbackSndIso bZeroChart1Parameter bZeroIncidenceSquareParameter
      (polynomialZeroLocusι ℂ) ≪≫
    pullback.congrHom rfl polynomialZeroLocusι_squareParameter

/-- The comparison commutes with the maps to the modified family. -/
theorem bZeroChart1QuadZeroFiberComparison_fst :
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ) =
      pullback.fst bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) ≫
        bZeroChart1QuadToModified := by
  let e := pullbackLeftPullbackSndIso bZeroChart1Parameter bZeroIncidenceSquareParameter
    (polynomialZeroLocusι ℂ)
  let c := pullback.congrHom (show bZeroChart1Parameter = bZeroChart1Parameter from rfl)
    polynomialZeroLocusι_squareParameter
  let q := pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ)
  have hc : c.hom ≫ q =
      pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ ≫ bZeroIncidenceSquareParameter) := by
    dsimp only [c, q]
    erw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  exact (Category.assoc e.hom c.hom q).trans <|
    (congrArg (e.hom ≫ ·) hc).trans <|
    pullbackLeftPullbackSndIso_hom_fst bZeroChart1Parameter
      bZeroIncidenceSquareParameter (polynomialZeroLocusι ℂ)

/-- The comparison commutes with the maps to the base point. -/
theorem bZeroChart1QuadZeroFiberComparison_snd :
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.snd bZeroChart1Parameter (polynomialZeroLocusι ℂ) =
      pullback.snd bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) := by
  let e := pullbackLeftPullbackSndIso bZeroChart1Parameter bZeroIncidenceSquareParameter
    (polynomialZeroLocusι ℂ)
  let c := pullback.congrHom (show bZeroChart1Parameter = bZeroChart1Parameter from rfl)
    polynomialZeroLocusι_squareParameter
  let q := pullback.snd bZeroChart1Parameter (polynomialZeroLocusι ℂ)
  have hc : c.hom ≫ q =
      pullback.snd bZeroChart1Parameter (polynomialZeroLocusι ℂ ≫ bZeroIncidenceSquareParameter) := by
    dsimp only [c, q]
    erw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
  exact (Category.assoc e.hom c.hom q).trans <|
    (congrArg (e.hom ≫ ·) hc).trans <|
    pullbackLeftPullbackSndIso_hom_snd bZeroChart1Parameter
      bZeroIncidenceSquareParameter (polynomialZeroLocusι ℂ)

/-- The comparison commutes with the maps to the original global family. -/
theorem bZeroChart1QuadZeroFiberComparison_toGlobal :
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ) ≫ bZeroChart1ToGlobal =
      pullback.fst bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) ≫
        bZeroChart1QuadToGlobal := by
  rw [reassoc_of% bZeroChart1QuadZeroFiberComparison_fst, bZeroChart1QuadToGlobal]

end
end E11Paper1.Chart4
