module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionCharts

@[expose] public section

/-!
# BZERO-THIRDSLOPE-QUADRATIC-RESOLUTION, part 2: reciprocal overlap, gluing, all-point surjectivity

* the actual reciprocal-slope overlap `R_w[1/r] ≃ R_s[1/v]` (`r v = 1`), compatible with the
  chart maps from `S` (hence from the actual third-slope quadratic chart `T`);
* ONE glued resolved scheme `BZeroThirdSlopeResolved` (genuine `Scheme.GlueData`) with its two
  open embeddings, all-point cover, and a morphism to the SAME actual chart
  `BZeroChart1QuadChart .thirdSlope`, hence to `BZeroChart1QuadraticFamily` and to the fixed
  `OriginalPencilGlobalFamily`;
* the new parameter `s` (`= w r`, resp. `-v x3`), the full original `t = s²`, and the original
  coordinates on both charts;
* surjectivity of the resolved map onto the third-slope chart on ALL scheme points (including
  the primes containing `w`, `s` and `x3`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic tools for the resolution chart quotients -/

/-- Lift of an explicit substitution to a resolution chart. -/
def resLift (side : BZeroResSide) {T' : Type} [CommRing T'] [Algebra ℂ T'] (vals : Fin 5 → T')
    (h : aeval vals (bZeroResRelation side) = 0) : BZeroResChartRing side →ₐ[ℂ] T' :=
  Ideal.Quotient.liftₐ _ (aeval vals) (by
    intro a ha
    have hle : bZeroResIdeal side ≤ RingHom.ker (aeval vals).toRingHom := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j; exact h
    exact hle ha)

theorem resLift_mk (side : BZeroResSide) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') (h : aeval vals (bZeroResRelation side) = 0) (p : BZeroResAmbient) :
    resLift side vals h (Ideal.Quotient.mk _ p) = aeval vals p := rfl

theorem resLift_X (side : BZeroResSide) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') (h : aeval vals (bZeroResRelation side) = 0) (k : Fin 5) :
    resLift side vals h (resX k) = vals k := by
  rw [resLift_mk, aeval_X]

/-- Ring homs out of a resolution chart agree once they agree on constants and coordinates. -/
theorem resQuot_ringHom_ext {side : BZeroResSide} {T' : Type} [CommRing T']
    {φ ψ : BZeroResChartRing side →+* T'}
    (hC : ∀ r : ℂ, φ (algebraMap ℂ _ r) = ψ (algebraMap ℂ _ r))
    (hX : ∀ k, φ (resX k) = ψ (resX k)) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro k; exact hX k

theorem resQuot_algHom_ext {side : BZeroResSide} {T' : Type} [CommRing T'] [Algebra ℂ T']
    {φ ψ : BZeroResChartRing side →ₐ[ℂ] T'} (hX : ∀ k, φ (resX k) = ψ (resX k)) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k; exact hX k

theorem bZeroResRelation_aeval (side : BZeroResSide) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') :
    aeval vals (bZeroResRelation side) =
      aeval (fun k => aeval vals (bZeroResSubst side k))
        (bZeroQuadSubstRelations (bZeroThirdRelations .slope) 0) := by
  rw [bZeroResRelation]
  have : (aeval vals).comp (aeval (bZeroResSubst side)) =
      aeval (fun k => aeval vals (bZeroResSubst side k)) := by
    apply MvPolynomial.algHom_ext; intro k; simp
  rw [← AlgHom.comp_apply, this]

/-- If the chart substitution evaluated at `vals` reproduces the coordinates of an algebra map
out of `S`, the chart relation vanishes at `vals`. -/
theorem resRelation_vanish_of_coords (side : BZeroResSide) {T' : Type} [CommRing T']
    [Algebra ℂ T'] (ρ : BZeroThirdSlopeSubstRing →ₐ[ℂ] T') (vals : Fin 5 → T')
    (hv : ∀ k, aeval vals (bZeroResSubst side k) = ρ (chartX k)) :
    aeval vals (bZeroResRelation side) = 0 := by
  rw [bZeroResRelation_aeval, show (fun k => aeval vals (bZeroResSubst side k)) =
    fun k => ρ (chartX k) from funext hv]
  exact chart_relation_apply ρ 0

/-- The images of the coordinates of `S` under an algebra map. -/
theorem resFromSubst_comp_X (side : BZeroResSide) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (ρ : BZeroResChartRing side →ₐ[ℂ] T') (k : Fin 6) :
    ρ (bZeroResFromSubst side (chartX k)) = aeval (fun j => ρ (resX j)) (bZeroResSubst side k) := by
  rw [bZeroResFromSubst_X]
  have : ρ.comp (Ideal.Quotient.mkₐ ℂ (bZeroResIdeal side)) = aeval (fun j => ρ (resX j)) := by
    apply MvPolynomial.algHom_ext; intro j; simp
  exact congrArg (fun f => f (bZeroResSubst side k)) this

/-- Ring isomorphism of two localizations from mutually inverse lifts. -/
def awayRingEquivOfLifts {A B : Type} [CommRing A] [CommRing B] (a : A) (b : B)
    (F : A →+* Localization.Away b) (G : B →+* Localization.Away a)
    (hF : IsUnit (F a)) (hG : IsUnit (G b))
    (h1 : (IsLocalization.Away.lift b hG).comp F = algebraMap A (Localization.Away a))
    (h2 : (IsLocalization.Away.lift a hF).comp G = algebraMap B (Localization.Away b)) :
    Localization.Away a ≃+* Localization.Away b :=
  RingEquiv.ofRingHom (IsLocalization.Away.lift a hF) (IsLocalization.Away.lift b hG)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers b)
      rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, h2, RingHom.id_comp])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, h1, RingHom.id_comp])

theorem awayRingEquivOfLifts_algebraMap {A B : Type} [CommRing A] [CommRing B] (a : A) (b : B)
    (F : A →+* Localization.Away b) (G : B →+* Localization.Away a)
    (hF : IsUnit (F a)) (hG : IsUnit (G b)) (h1 h2) (x : A) :
    awayRingEquivOfLifts a b F G hF hG h1 h2 (algebraMap _ _ x) = F x :=
  IsLocalization.Away.lift_eq _ hF x

theorem awayRingEquivOfLifts_symm_algebraMap {A B : Type} [CommRing A] [CommRing B] (a : A)
    (b : B) (F : A →+* Localization.Away b) (G : B →+* Localization.Away a)
    (hF : IsUnit (F a)) (hG : IsUnit (G b)) (h1 h2) (x : B) :
    (awayRingEquivOfLifts a b F G hF hG h1 h2).symm (algebraMap _ _ x) = G x :=
  IsLocalization.Away.lift_eq _ hG x

/-! ## The reciprocal-slope overlap `R_w[1/r] ≃ R_s[1/v]` -/

/-- The reciprocal slope: `r` on the `w` chart, `v` on the `s` chart (coordinate 3). -/
abbrev bZeroResSlope (side : BZeroResSide) : BZeroResChartRing side := resX 3

/-- The actual open `R_w ∩ R_s ⊆ R_side`: the reciprocal slope inverted. -/
abbrev BZeroResOverlap (side : BZeroResSide) := Localization.Away (bZeroResSlope side)

abbrev resLocX (side : BZeroResSide) (k : Fin 5) : BZeroResOverlap side :=
  algebraMap _ _ (resX (side := side) k)

abbrev resLocInv (side : BZeroResSide) : BZeroResOverlap side :=
  IsLocalization.Away.invSelf (bZeroResSlope side)

theorem resLoc_mul_inv (side : BZeroResSide) : resLocX side 3 * resLocInv side = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- `R_w → R_s[1/v]`: `w ↦ -v² x3`, `r ↦ 1/v`. -/
def bZeroResWtoSVals : Fin 5 → BZeroResOverlap .s :=
  ![resLocX .s 0, resLocX .s 1, -(resLocX .s 3 ^ 2 * resLocX .s 2), resLocInv .s, resLocX .s 4]

/-- `R_s → R_w[1/r]`: `x3 ↦ -w r²`, `v ↦ 1/r`. -/
def bZeroResStoWVals : Fin 5 → BZeroResOverlap .w :=
  ![resLocX .w 0, resLocX .w 1, -(resLocX .w 2 * resLocX .w 3 ^ 2), resLocInv .w, resLocX .w 4]

/-- On the overlap, the `S`-coordinates computed through the `w` chart are those of the `s`
chart. -/
theorem bZeroResWtoS_coords (k : Fin 6) :
    aeval bZeroResWtoSVals (bZeroResSubst .w k) =
      algebraMap _ (BZeroResOverlap .s) (bZeroResFromSubst .s (chartX k)) := by
  have hi := resLoc_mul_inv .s
  rw [bZeroResFromSubst_X]
  fin_cases k <;> simp [bZeroResSubst, bZeroResWtoSVals]
  · linear_combination (resLocX .s 2 * (resLocX .s 3 * resLocInv .s + 1)) * hi
  · linear_combination (resLocX .s 3 * resLocX .s 2) * hi

/-- On the overlap, the `S`-coordinates computed through the `s` chart are those of the `w`
chart. -/
theorem bZeroResStoW_coords (k : Fin 6) :
    aeval bZeroResStoWVals (bZeroResSubst .s k) =
      algebraMap _ (BZeroResOverlap .w) (bZeroResFromSubst .w (chartX k)) := by
  have hi := resLoc_mul_inv .w
  rw [bZeroResFromSubst_X]
  fin_cases k <;> simp [bZeroResSubst, bZeroResStoWVals]
  · linear_combination (resLocX .w 2 * (resLocX .w 3 * resLocInv .w + 1)) * hi
  · linear_combination (resLocX .w 2 * resLocX .w 3) * hi

def bZeroResWtoS : BZeroResChartRing .w →ₐ[ℂ] BZeroResOverlap .s :=
  resLift .w bZeroResWtoSVals (resRelation_vanish_of_coords .w
    ((IsScalarTower.toAlgHom ℂ _ _).comp (bZeroResFromSubst .s)) _ bZeroResWtoS_coords)

def bZeroResStoW : BZeroResChartRing .s →ₐ[ℂ] BZeroResOverlap .w :=
  resLift .s bZeroResStoWVals (resRelation_vanish_of_coords .s
    ((IsScalarTower.toAlgHom ℂ _ _).comp (bZeroResFromSubst .w)) _ bZeroResStoW_coords)

theorem bZeroResWtoS_X (k : Fin 5) : bZeroResWtoS (resX k) = bZeroResWtoSVals k :=
  resLift_X _ _ _ k

theorem bZeroResStoW_X (k : Fin 5) : bZeroResStoW (resX k) = bZeroResStoWVals k :=
  resLift_X _ _ _ k

theorem bZeroResWtoS_unit : IsUnit (bZeroResWtoS (bZeroResSlope .w)) := by
  rw [bZeroResWtoS_X]; exact isUnit_invSelf _

theorem bZeroResStoW_unit : IsUnit (bZeroResStoW (bZeroResSlope .s)) := by
  rw [bZeroResStoW_X]; exact isUnit_invSelf _

theorem resAway_lift_algebraMap {side side' : BZeroResSide}
    (G : BZeroResChartRing side →ₐ[ℂ] BZeroResOverlap side') (hG : IsUnit (G (bZeroResSlope side)))
    (r : ℂ) :
    IsLocalization.Away.lift (bZeroResSlope side) (g := G.toRingHom) hG
      (algebraMap ℂ (BZeroResOverlap side) r) = algebraMap ℂ (BZeroResOverlap side') r := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing side) (BZeroResOverlap side) r,
    IsLocalization.Away.lift_eq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem bZeroResOverlap_h1 :
    (IsLocalization.Away.lift (bZeroResSlope .s) (g := bZeroResStoW.toRingHom) bZeroResStoW_unit).comp
      bZeroResWtoS.toRingHom = algebraMap _ (BZeroResOverlap .w) := by
  have hi := resLoc_mul_inv .w
  apply resQuot_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact (resAway_lift_algebraMap bZeroResStoW bZeroResStoW_unit r).trans
      (IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .w) (BZeroResOverlap .w) r).symm
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [bZeroResWtoS_X]
    fin_cases k <;> simp [bZeroResWtoSVals, IsLocalization.Away.lift_eq, bZeroResStoW_X,
      bZeroResStoWVals]
    · linear_combination (resLocX .w 2 * (resLocX .w 3 * resLocInv .w + 1)) * hi
    · apply lift_invSelf_eq
      erw [bZeroResStoW_X]
      simpa [bZeroResStoWVals, mul_comm] using hi

theorem bZeroResOverlap_h2 :
    (IsLocalization.Away.lift (bZeroResSlope .w) (g := bZeroResWtoS.toRingHom) bZeroResWtoS_unit).comp
      bZeroResStoW.toRingHom = algebraMap _ (BZeroResOverlap .s) := by
  have hi := resLoc_mul_inv .s
  apply resQuot_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact (resAway_lift_algebraMap bZeroResWtoS bZeroResWtoS_unit r).trans
      (IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .s) (BZeroResOverlap .s) r).symm
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [bZeroResStoW_X]
    fin_cases k <;> simp [bZeroResStoWVals, IsLocalization.Away.lift_eq, bZeroResWtoS_X,
      bZeroResWtoSVals]
    · linear_combination (resLocX .s 2 * (resLocX .s 3 * resLocInv .s + 1)) * hi
    · apply lift_invSelf_eq
      erw [bZeroResWtoS_X]
      simpa [bZeroResWtoSVals, mul_comm] using hi

/-- **The reciprocal-slope overlap isomorphism** `R_w[1/r] ≃ R_s[1/v]` (`v = 1/r`). -/
def bZeroResOverlapEquiv : BZeroResOverlap .w ≃+* BZeroResOverlap .s :=
  awayRingEquivOfLifts _ _ bZeroResWtoS.toRingHom bZeroResStoW.toRingHom bZeroResWtoS_unit
    bZeroResStoW_unit bZeroResOverlap_h1 bZeroResOverlap_h2

theorem bZeroResOverlapEquiv_algebraMap (x : BZeroResChartRing .w) :
    bZeroResOverlapEquiv (algebraMap _ _ x) = bZeroResWtoS x :=
  awayRingEquivOfLifts_algebraMap _ _ _ _ _ _ _ _ x

theorem bZeroResOverlapEquiv_symm_algebraMap (x : BZeroResChartRing .s) :
    bZeroResOverlapEquiv.symm (algebraMap _ _ x) = bZeroResStoW x :=
  awayRingEquivOfLifts_symm_algebraMap _ _ _ _ _ _ _ _ x

/-- **Compatibility with the chart maps from `S`**: on the overlap the two charts induce the same
map from the actual third-slope chart. -/
theorem bZeroResOverlap_compat :
    (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)).comp (bZeroResFromSubst .w).toRingHom =
      bZeroResStoW.toRingHom.comp (bZeroResFromSubst .s).toRingHom := by
  apply chartQuot_ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .w) (BZeroResOverlap .w) r).symm
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [resFromSubst_comp_X, show (fun j => bZeroResStoW (resX j)) = bZeroResStoWVals from
      funext bZeroResStoW_X, bZeroResStoW_coords]

/-- The reciprocal relation `r v = 1` on the overlap, and the parameter `s` agrees. -/
theorem bZeroResOverlap_reciprocal :
    bZeroResOverlapEquiv (resLocX .w 3) * resLocX .s 3 = 1 ∧
    bZeroResOverlapEquiv (algebraMap _ _ (bZeroResFromQuad .w (AdjoinRoot.root _))) =
      algebraMap _ _ (bZeroResFromQuad .s (AdjoinRoot.root _)) := by
  obtain ⟨hw, hs⟩ := bZeroResFromQuad_root
  constructor
  · rw [bZeroResOverlapEquiv_algebraMap, bZeroResWtoS_X]
    simpa [bZeroResWtoSVals, mul_comm] using resLoc_mul_inv .s
  · rw [hw, hs, bZeroResOverlapEquiv_algebraMap, map_mul, bZeroResWtoS_X, bZeroResWtoS_X]
    have hi := resLoc_mul_inv .s
    simp [bZeroResWtoSVals]
    linear_combination (resLocX .s 3 * resLocX .s 2) * hi

/-! ## The glued resolved scheme -/

abbrev BZeroResChartScheme (side : BZeroResSide) : Scheme :=
  Spec (CommRingCat.of (BZeroResChartRing side))

abbrev BZeroResOverlapScheme : Scheme := Spec (CommRingCat.of (BZeroResOverlap .w))

def bZeroResInclW : BZeroResOverlapScheme ⟶ BZeroResChartScheme .w :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance : IsOpenImmersion bZeroResInclW := by unfold bZeroResInclW; infer_instance

def bZeroResInclS : BZeroResOverlapScheme ⟶ BZeroResChartScheme .s :=
  Spec.map (CommRingCat.ofHom bZeroResOverlapEquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ (BZeroResOverlap .s)))

instance : IsOpenImmersion bZeroResInclS := by
  unfold bZeroResInclS
  haveI := isIso_spec_ringEquiv bZeroResOverlapEquiv.symm
  infer_instance

theorem bZeroResInclS_eq : bZeroResInclS = Spec.map (CommRingCat.ofHom bZeroResStoW.toRingHom) := by
  rw [bZeroResInclS, spec_map_comp_ofHom]
  congr 2
  refine RingHom.ext fun x => ?_
  exact bZeroResOverlapEquiv_symm_algebraMap x

/-- **The resolved third-slope chart**: ONE scheme glued from the two strict-transform charts
along the actual reciprocal-slope overlap. -/
abbrev BZeroThirdSlopeResolved : Scheme := spanGlued bZeroResInclW bZeroResInclS

/-- The two open embeddings. -/
def bZeroResι : (side : BZeroResSide) → (BZeroResChartScheme side ⟶ BZeroThirdSlopeResolved)
  | .w => spanι₁ _ _
  | .s => spanι₂ _ _

instance bZeroResι_isOpenImmersion (side : BZeroResSide) : IsOpenImmersion (bZeroResι side) := by
  cases side <;> (unfold bZeroResι; infer_instance)

/-- **All-point cover** of the resolved scheme by its two charts. -/
theorem bZeroRes_chart_cover (x : BZeroThirdSlopeResolved) : ∃ side y, bZeroResι side y = x := by
  rcases span_jointly_surjective _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨.w, y, hy⟩
  · exact ⟨.s, y, hy⟩

/-- The glue condition and the overlap as the actual intersection (pullback square). -/
theorem bZeroRes_overlap_isPullback :
    IsPullback bZeroResInclW bZeroResInclS (bZeroResι .w) (bZeroResι .s) :=
  span_isPullback _ _

/-- The morphism to `Spec S`. -/
def bZeroResToSubst : BZeroThirdSlopeResolved ⟶ Spec (CommRingCat.of BZeroThirdSlopeSubstRing) :=
  spanDesc _ _ (Spec.map (CommRingCat.ofHom (bZeroResFromSubst .w).toRingHom))
    (Spec.map (CommRingCat.ofHom (bZeroResFromSubst .s).toRingHom)) (by
      rw [bZeroResInclS_eq, bZeroResInclW, spec_map_comp_ofHom, spec_map_comp_ofHom,
        bZeroResOverlap_compat])

/-- **The resolution morphism to the SAME actual third-slope quadratic chart**
`BZeroChart1QuadChart .thirdSlope = Spec (A_R[s]/(s² - t))`. -/
def bZeroResToQuadChart : BZeroThirdSlopeResolved ⟶ BZeroChart1QuadChart .thirdSlope :=
  bZeroResToSubst ≫ Spec.map (CommRingCat.ofHom bZeroThirdSlopeSubstEquiv.toRingEquiv.toRingHom)

theorem bZeroResι_toQuadChart (side : BZeroResSide) :
    bZeroResι side ≫ bZeroResToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroResFromQuad side).toRingHom) := by
  cases side <;>
  · simp only [bZeroResι, bZeroResToQuadChart, bZeroResToSubst, spanι₁_desc_assoc,
      spanι₂_desc_assoc, spec_map_comp_ofHom]
    rfl

/-- The morphism to the actual quadratic family `BZeroChart1QuadraticFamily`. -/
def bZeroResToQuadFamily : BZeroThirdSlopeResolved ⟶ BZeroChart1QuadraticFamily :=
  bZeroResToQuadChart ≫ bZeroChart1QuadChartι .thirdSlope

/-- The morphism to the fixed ORIGINAL global family. -/
def bZeroResToGlobal : BZeroThirdSlopeResolved ⟶ OriginalPencilGlobalFamily :=
  bZeroResToQuadFamily ≫ bZeroChart1QuadToGlobal

/-- The morphism to the R54 patch. -/
def bZeroResToIncidence : BZeroThirdSlopeResolved ⟶ BZeroIncidenceGluedFamily :=
  bZeroResToQuadFamily ≫ bZeroChart1QuadToIncidence

/-- The new parameter `s`. -/
def bZeroResParameter : BZeroThirdSlopeResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroResToQuadFamily ≫ bZeroChart1QuadParameter

/-- The full ORIGINAL parameter `t`. -/
def bZeroResOriginalParameter : BZeroThirdSlopeResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroResToQuadFamily ≫ bZeroChart1QuadOriginalParameter

/-- **`t = s²`** on the resolved scheme. -/
theorem bZeroRes_t_eq_s_sq :
    bZeroResOriginalParameter = bZeroResParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroResOriginalParameter, bZeroResParameter, bZeroChart1Quad_t_eq_s_sq, Category.assoc]

/-- **`t = s²`** through the fixed ORIGINAL global family. -/
theorem bZeroRes_literal_square :
    bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroResToGlobal, Category.assoc, bZeroChart1Quad_literal_square, bZeroResParameter,
    Category.assoc]

theorem bZeroResOriginalParameter_eq_global :
    bZeroResOriginalParameter = bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter := by
  rw [bZeroRes_t_eq_s_sq, bZeroRes_literal_square]

theorem principalParameterHom_comp_algHom {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (f : A →ₐ[ℂ] B) (b : A) :
    f.toRingHom.comp (principalParameterHom (R := ℂ) b) = principalParameterHom (R := ℂ) (f b) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [principalParameterHom]
  · simp [principalParameterHom]

/-- On each chart the new parameter is `s = w r`, resp. `s = -v x3`. -/
theorem bZeroResι_parameter :
    bZeroResι .w ≫ bZeroResParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (resX 2 * resX 3 : BZeroResChartRing .w))) ∧
    bZeroResι .s ≫ bZeroResParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (-(resX 3 * resX 2) : BZeroResChartRing .s))) := by
  obtain ⟨hw, hs⟩ := bZeroResFromQuad_root
  constructor
  · rw [bZeroResParameter, bZeroResToQuadFamily, ← Category.assoc, ← Category.assoc,
      bZeroResι_toQuadChart, Category.assoc, bZeroChart1QuadChartι_parameter, spec_map_comp_ofHom,
      principalParameterHom_comp_algHom, hw]
  · rw [bZeroResParameter, bZeroResToQuadFamily, ← Category.assoc, ← Category.assoc,
      bZeroResι_toQuadChart, Category.assoc, bZeroChart1QuadChartι_parameter, spec_map_comp_ofHom,
      principalParameterHom_comp_algHom, hs]

/-- The composite actual ring map from the R54 x0-chart to each resolution chart. -/
def bZeroResOriginalHom (side : BZeroResSide) :
    BZeroIncidenceChartRing .x0 →+* BZeroResChartRing side :=
  ((bZeroResFromQuad side).toRingHom.comp (AdjoinRoot.of _)).comp bZeroHomR.toRingHom

theorem bZeroResFromSubst_mk (side : BZeroResSide) (q : BZeroIncidenceAmbient) :
    bZeroResFromSubst side (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (aeval (bZeroResSubst side) q) := by
  have : (bZeroResFromSubst side).comp (Ideal.Quotient.mkₐ ℂ _) =
      (Ideal.Quotient.mkₐ ℂ (bZeroResIdeal side)).comp (aeval (bZeroResSubst side)) := by
    apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
      aeval_X]
    exact bZeroResFromSubst_X side k
  exact congrArg (fun f => f q) this

theorem bZeroResOriginalHom_mk (side : BZeroResSide) (p : BZeroIncidenceAmbient) :
    bZeroResOriginalHom side (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (aeval (bZeroResSubst side) (BZeroSaturationTask.substVar 4 (X 4 ^ 2)
        (bZeroThirdSubst .slope (bZeroSecondSubst .x1 p)))) := by
  change bZeroResFromQuad side (AdjoinRoot.of _ (bZeroHomR (Ideal.Quotient.mk _ p))) = _
  rw [bZeroHomR_mk]
  change bZeroResFromSubst side (bZeroQuadSubstEquiv (bZeroThirdRelations .slope)
    (AdjoinRoot.of _ (Ideal.Quotient.mk _ _))) = _
  rw [bZeroQuadSubstEquiv_of, bZeroResFromSubst_mk]

/-- **Original coordinates** `(x0,x1,x2,x3,t,h)` of the R54 x0-chart on both charts:
`w` chart `(x0,x1,h₂w,-wr²,(wr)²,x1h₂)`, `s` chart `(x0,x1,-h₂v²x3,x3,(-vx3)²,x1h₂)`. -/
theorem bZeroResOriginalHom_coords :
    (fun k => bZeroResOriginalHom .w (chartX k)) =
      ![resX 0, resX 1, resX 4 * resX 2, -(resX 2 * resX 3 ^ 2), (resX 2 * resX 3) ^ 2,
        resX 1 * resX 4] ∧
    (fun k => bZeroResOriginalHom .s (chartX k)) =
      ![resX 0, resX 1, resX 4 * -(resX 3 ^ 2 * resX 2), resX 2, (-(resX 3 * resX 2)) ^ 2,
        resX 1 * resX 4] := by
  constructor <;>
  · funext k
    rw [show (chartX k : BZeroIncidenceChartRing .x0) = Ideal.Quotient.mk _ (X k) from rfl,
      bZeroResOriginalHom_mk, congrFun bZeroSubstR_X k]
    fin_cases k <;> simp [BZeroSaturationTask.substVar, Function.update, bZeroResSubst] <;> ring

/-- On each chart, the morphism to the R54 patch is `Spec` of the composite original ring map. -/
theorem bZeroResι_toIncidence (side : BZeroResSide) :
    bZeroResι side ≫ bZeroResToIncidence =
      Spec.map (CommRingCat.ofHom (bZeroResOriginalHom side)) ≫ bZeroIncidenceGlueData.ι .x0 := by
  calc bZeroResι side ≫ bZeroResToIncidence
      = (bZeroResι side ≫ bZeroResToQuadChart) ≫
          (bZeroChart1QuadChartι .thirdSlope ≫ bZeroChart1QuadToModified) ≫
            bZeroChart1ToIncidence := by
        simp only [bZeroResToIncidence, bZeroResToQuadFamily, bZeroChart1QuadToIncidence,
          Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (bZeroResFromQuad side).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫
            (bZeroChart1ι .thirdSlope ≫ bZeroChart1ToIncidence) := by
        rw [bZeroResι_toQuadChart, bZeroChart1QuadChartι_toModified, Category.assoc,
          show bZeroChart1RawChartι .thirdSlope = bZeroChart1ι .thirdSlope from rfl]
    _ = _ := by
        erw [bZeroChart1ι_thirdSlope_toIncidence, ← Category.assoc, ← Category.assoc,
          spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroResOriginalHom]

/-- On each chart, the morphism to the original global family. -/
theorem bZeroResι_toGlobal (side : BZeroResSide) :
    bZeroResι side ≫ bZeroResToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroResOriginalHom side)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal := by
  calc bZeroResι side ≫ bZeroResToGlobal
      = (bZeroResι side ≫ bZeroResToIncidence) ≫ bZeroIncidenceGluedToGlobal := by
        simp only [bZeroResToGlobal, bZeroResToIncidence, bZeroChart1QuadToGlobal_eq,
          Category.assoc]
    _ = _ :=
      (congrArg (· ≫ bZeroIncidenceGluedToGlobal) (bZeroResι_toIncidence side)).trans
        (Category.assoc _ _ _)

/-! ## Surjectivity on ALL scheme points -/

/-- Field-valued point lift: every `K`-point of `S` (any field `K` over `ℂ`) is the image of a
`K`-point of the `w` chart (if `w ≠ 0`) or of the `s` chart (if `w = 0`, hence `s = 0`, with
`v = 0`). -/
theorem bZeroRes_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (a : Fin 6 → K)
    (h1 : aeval a (bZeroQuadSubstRelations (bZeroThirdRelations .slope) 1) = 0) :
    ∃ side d, ∀ k, aeval d (bZeroResSubst side k) = a k := by
  rw [bZeroThirdSlopeSubst_relations.2] at h1
  simp only [map_add, map_mul, map_pow, aeval_X] at h1
  by_cases hw : a 2 = 0
  · have hs : a 4 = 0 := by
      rw [hw] at h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h1)
    refine ⟨.s, ![a 0, a 1, a 3, 0, a 5], ?_⟩
    intro k; fin_cases k <;> simp [bZeroResSubst, hw, hs]
  · refine ⟨.w, ![a 0, a 1, a 2, a 4 / a 2, a 5], ?_⟩
    intro k; fin_cases k <;> simp [bZeroResSubst]
    · field_simp; linear_combination -h1
    · field_simp

/-- **Prime lift**: every prime of the actual third-slope quadratic chart `T` is the contraction of
a prime of one of the two resolution charts. -/
theorem bZeroRes_prime_lift (p : PrimeSpectrum BZeroThirdSlopeQuadRing) :
    ∃ side, ∃ q : PrimeSpectrum (BZeroResChartRing side),
      PrimeSpectrum.comap (bZeroResFromQuad side).toRingHom q = p := by
  let K := FractionRing (BZeroThirdSlopeQuadRing ⧸ p.asIdeal)
  let π : BZeroThirdSlopeQuadRing →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (BZeroThirdSlopeQuadRing ⧸ p.asIdeal) K).comp
      (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  have hker : RingHom.ker π.toRingHom = p.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    change algebraMap (BZeroThirdSlopeQuadRing ⧸ p.asIdeal) K (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let ρS : BZeroThirdSlopeSubstRing →ₐ[ℂ] K := π.comp bZeroThirdSlopeSubstEquiv.symm.toAlgHom
  obtain ⟨side, d, hd⟩ := bZeroRes_point_lift_field (fun k => ρS (chartX k))
    (chart_relation_apply ρS 1)
  have hrel := resRelation_vanish_of_coords side ρS d hd
  let ρ := resLift side d hrel
  have hρ : ρ.comp (bZeroResFromSubst side) = ρS := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      show Ideal.Quotient.mk _ (X k) = (chartX k : BZeroThirdSlopeSubstRing) from rfl,
      bZeroResFromSubst_X, resLift_mk, hd k]
    exact (AlgHom.comp_apply ρS (Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range
      (bZeroQuadSubstRelations (bZeroThirdRelations .slope))))) (X k)).symm
  have hρ' : ρ.comp (bZeroResFromQuad side) = π := by
    rw [bZeroResFromQuad, ← AlgHom.comp_assoc, hρ]
    apply AlgHom.ext; intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change π (bZeroThirdSlopeSubstEquiv.symm (bZeroThirdSlopeSubstEquiv x)) = π x
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨side, ⟨RingHom.ker ρ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  change Ideal.comap (bZeroResFromQuad side).toRingHom (RingHom.ker ρ.toRingHom) = _
  rw [RingHom.comap_ker]
  rw [show ρ.toRingHom.comp (bZeroResFromQuad side).toRingHom = π.toRingHom from
    congrArg AlgHom.toRingHom hρ']
  exact hker

/-- **R2: the resolution morphism is surjective on ALL scheme points** of the actual
third-slope quadratic chart (in particular over the whole singular locus `w = s = x3 = 0`). -/
theorem bZeroResToQuadChart_surjective_points (y : BZeroChart1QuadChart .thirdSlope) :
    ∃ x : BZeroThirdSlopeResolved, bZeroResToQuadChart x = y := by
  obtain ⟨side, q, hq⟩ := bZeroRes_prime_lift y
  refine ⟨bZeroResι side q, ?_⟩
  exact (Scheme.Hom.comp_apply (bZeroResι side) bZeroResToQuadChart q).symm.trans <|
    (congrArg (fun m => m q) (bZeroResι_toQuadChart side)).trans hq

theorem bZeroResToQuadChart_surjective : Surjective bZeroResToQuadChart :=
  ⟨fun y => bZeroResToQuadChart_surjective_points y⟩

/-- Surjectivity onto the open third-slope chart inside the quadratic family. -/
theorem bZeroResToQuadFamily_onto_chart (z : BZeroChart1QuadraticFamily)
    (hz : z ∈ Set.range (bZeroChart1QuadChartι .thirdSlope)) :
    ∃ x : BZeroThirdSlopeResolved, bZeroResToQuadFamily x = z := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨x, hx⟩ := bZeroResToQuadChart_surjective_points y
  exact ⟨x, by rw [bZeroResToQuadFamily, Scheme.Hom.comp_apply, hx]⟩

end
end E11Paper1.Chart4
