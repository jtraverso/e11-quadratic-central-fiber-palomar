module

public import E11Paper1.OriginalPencilBZeroModificationCover

@[expose] public section

/-!
# Reciprocal-slope overlaps of the ordered B-zero modification over original chart 1

Fixed LOCAL route over original chart 1 (`Fin 11` index 1): the R54 `(x0, B)` incidence patch,
then the centre `(x1, h)` over its x0-chart, then `(x2, h₂)` over the second x1-chart.
The four whole unlocalized charts of the resulting local scheme are

* `S` = the unchanged R54 sparse chart `C[x0,x1,x2,x3,t,k] ⧸ (x0 - B k, k x1 x2 x3 + t)`;
* `P` = second slope chart, coordinates `(x0, v, x2, x3, t, h)`, `x1 = h v`;
* `Q` = third x2-chart, coordinates `(x0, x1, x2, x3, t, h₃)`, `h = x1 x2 h₃`;
* `R` = third slope chart, coordinates `(x0, x1, w, x3, t, h₂)`, `x2 = h₂ w`, `h = x1 h₂`.

We construct the actual open intersections dictated by the incidence substitutions, as
localizations of the unlocalized chart rings at the reciprocal slopes, and explicit ring
isomorphisms between them:

* `Q[1/h₃] ≃ R[1/w]`     (`w = 1/h₃`, `h₂ = x2 h₃`),
* `P[1/v] ≃ R[1/h₂]`     (`v = 1/h₂`, `x2 = h₂ w`, `h = x1 h₂`),
* `S[1/k] ≃ P[1/h]`      (`k = 1/h`, `x1 = h v`),

together with their compatibility with the actual chart maps from the R54 x0-chart (hence with
the ORIGINAL coordinates and the full ORIGINAL parameter `t`, coordinate 4), and, for the last
one, with the unchanged R54 incidence overlap transition.  No Rees-algebra / blow-up universal
property is claimed: these are the raw quotient charts of the fixed ordered route.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic tools for quotients of `C[x0,x1,x2,x3,t,h]` -/

section generic

/-- Lift of an explicit substitution to a chart quotient. -/
def chartQuotLift (rels : Fin 2 → BZeroIncidenceAmbient) {T : Type} [CommRing T] [Algebra ℂ T]
    (v : Fin 6 → T) (h : ∀ j, aeval v (rels j) = 0) :
    (BZeroIncidenceAmbient ⧸ Ideal.span (Set.range rels)) →ₐ[ℂ] T :=
  Ideal.Quotient.liftₐ _ (aeval v) (by
    intro a ha
    have hle : Ideal.span (Set.range rels) ≤ RingHom.ker (aeval v).toRingHom := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact h j
    exact hle ha)

theorem chartQuotLift_mk (rels : Fin 2 → BZeroIncidenceAmbient) {T : Type} [CommRing T]
    [Algebra ℂ T] (v : Fin 6 → T) (h : ∀ j, aeval v (rels j) = 0) (p : BZeroIncidenceAmbient) :
    chartQuotLift rels v h (Ideal.Quotient.mk _ p) = aeval v p := rfl

theorem algHom_quot_mk_eq_aeval {J : Ideal BZeroIncidenceAmbient} {T : Type} [CommRing T]
    [Algebra ℂ T] (ρ : (BZeroIncidenceAmbient ⧸ J) →ₐ[ℂ] T) (p : BZeroIncidenceAmbient) :
    ρ (Ideal.Quotient.mk J p) = aeval (fun k => ρ (Ideal.Quotient.mk J (X k))) p := by
  have : ρ.comp (Ideal.Quotient.mkₐ ℂ J) = aeval (fun k => ρ (Ideal.Quotient.mk J (X k))) := by
    apply MvPolynomial.algHom_ext; intro k; simp
  exact congrArg (fun f => f p) this

/-- Ring homs out of a chart quotient agree once they agree on constants and coordinates. -/
theorem chartQuot_ringHom_ext {J : Ideal BZeroIncidenceAmbient} {T : Type} [CommRing T]
    {φ ψ : (BZeroIncidenceAmbient ⧸ J) →+* T}
    (hC : ∀ r : ℂ, φ (algebraMap ℂ _ r) = ψ (algebraMap ℂ _ r))
    (hX : ∀ k, φ (Ideal.Quotient.mk J (X k)) = ψ (Ideal.Quotient.mk J (X k))) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro k; exact hX k

theorem lift_invSelf_eq {A T : Type} [CommRing A] [CommRing T] (a : A) (g : A →+* T)
    (hg : IsUnit (g a)) (u : T) (hu : g a * u = 1) :
    IsLocalization.Away.lift a hg (IsLocalization.Away.invSelf a : Localization.Away a) = u := by
  have h1 : g a * IsLocalization.Away.lift a hg
      (IsLocalization.Away.invSelf a : Localization.Away a) = 1 := by
    rw [← IsLocalization.Away.lift_eq (S := Localization.Away a) a hg a, ← map_mul, IsLocalization.Away.mul_invSelf,
      map_one]
  calc _ = (u * g a) * IsLocalization.Away.lift a hg
        (IsLocalization.Away.invSelf a : Localization.Away a) := by
          rw [mul_comm u, hu, one_mul]
    _ = u := by rw [mul_assoc, h1, mul_one]

theorem isUnit_invSelf {A : Type} [CommRing A] (a : A) :
    IsUnit (IsLocalization.Away.invSelf a : Localization.Away a) :=
  isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ a, by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf a⟩

/-- Ring isomorphism between two chart localizations from mutually inverse substitutions
checked on coordinates. -/
def awayChartEquiv {J K : Ideal BZeroIncidenceAmbient} (a : BZeroIncidenceAmbient ⧸ J)
    (b : BZeroIncidenceAmbient ⧸ K)
    (F : (BZeroIncidenceAmbient ⧸ J) →ₐ[ℂ] Localization.Away b)
    (G : (BZeroIncidenceAmbient ⧸ K) →ₐ[ℂ] Localization.Away a)
    (hF : IsUnit (F a)) (hG : IsUnit (G b))
    (h1 : ∀ k, IsLocalization.Away.lift b (g := G.toRingHom) hG (F (Ideal.Quotient.mk J (X k))) =
      algebraMap _ (Localization.Away a) (Ideal.Quotient.mk J (X k)))
    (h2 : ∀ k, IsLocalization.Away.lift a (g := F.toRingHom) hF (G (Ideal.Quotient.mk K (X k))) =
      algebraMap _ (Localization.Away b) (Ideal.Quotient.mk K (X k))) :
    Localization.Away a ≃+* Localization.Away b :=
  RingEquiv.ofRingHom (IsLocalization.Away.lift a (g := F.toRingHom) hF)
    (IsLocalization.Away.lift b (g := G.toRingHom) hG)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers b)
      apply chartQuot_ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceAmbient ⧸ J) (Localization.Away a) r,
          IsLocalization.Away.lift_eq]
        simp only [RingHom.coe_coe, AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceAmbient ⧸ K) (Localization.Away b) r
      · intro k
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.id_apply]
        exact h2 k)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      apply chartQuot_ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceAmbient ⧸ K) (Localization.Away b) r,
          IsLocalization.Away.lift_eq]
        simp only [RingHom.coe_coe, AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceAmbient ⧸ J) (Localization.Away a) r
      · intro k
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.id_apply]
        exact h1 k)

end generic

/-! ## Explicit relations of the four charts in any algebra -/

/-- Coordinate `k` of a chart quotient. -/
abbrev chartX {J : Ideal BZeroIncidenceAmbient} (k : Fin 6) : BZeroIncidenceAmbient ⧸ J :=
  Ideal.Quotient.mk J (X k)

/-- Coordinate `k` of a chart quotient, in a localization. -/
abbrev locX {J : Ideal BZeroIncidenceAmbient} (a : BZeroIncidenceAmbient ⧸ J) (k : Fin 6) :
    Localization.Away a :=
  algebraMap _ _ (chartX (J := J) k)

/-- The reciprocal of the inverted slope. -/
abbrev locInv {J : Ideal BZeroIncidenceAmbient} (a : BZeroIncidenceAmbient ⧸ J) :
    Localization.Away a :=
  IsLocalization.Away.invSelf a

theorem chart_relation_apply {rels : Fin 2 → BZeroIncidenceAmbient} {T : Type} [CommRing T]
    [Algebra ℂ T] (ρ : (BZeroIncidenceAmbient ⧸ Ideal.span (Set.range rels)) →ₐ[ℂ] T) (j : Fin 2) :
    aeval (fun k => ρ (chartX k)) (rels j) = 0 := by
  rw [← algHom_quot_mk_eq_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)),
    map_zero]

theorem sparseChart_eqs {T : Type} [CommRing T] [Algebra ℂ T]
    (ρ : BZeroIncidenceChartRing .sparse →ₐ[ℂ] T) (u : Fin 6 → T)
    (hu : ∀ k, ρ (chartX k) = u k) :
    u 0 - (u 3 ^ 2 + u 0 ^ 4 * u 1 ^ 4 * u 2 ^ 4 + u 1 ^ 4 + 1 + u 2 ^ 4 + u 0 ^ 4 * u 3 ^ 4) *
        u 5 = 0 ∧
      u 5 * u 1 * u 2 * u 3 + u 4 = 0 := by
  obtain rfl : u = fun k => ρ (chartX k) := funext fun k => (hu k).symm
  have h0 := chart_relation_apply (rels := bZeroIncidenceRelations .sparse) ρ 0
  have h1 := chart_relation_apply (rels := bZeroIncidenceRelations .sparse) ρ 1
  simp [bZeroIncidenceRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  exact ⟨h0, h1⟩

theorem secondSlopeChart_eqs {T : Type} [CommRing T] [Algebra ℂ T]
    (ρ : BZeroSecondChartRing .slope →ₐ[ℂ] T) (u : Fin 6 → T)
    (hu : ∀ k, ρ (chartX k) = u k) :
    u 3 ^ 2 + u 0 ^ 4 * (u 5 * u 1) ^ 4 * u 2 ^ 4 + (u 5 * u 1) ^ 4 + 1 + u 2 ^ 4 +
        u 0 ^ 4 * u 3 ^ 4 - u 0 * u 5 = 0 ∧
      u 1 * u 2 * u 3 + u 4 = 0 := by
  obtain rfl : u = fun k => ρ (chartX k) := funext fun k => (hu k).symm
  have h0 := chart_relation_apply (rels := bZeroSecondRelations .slope) ρ 0
  have h1 := chart_relation_apply (rels := bZeroSecondRelations .slope) ρ 1
  simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update] at h0 h1
  exact ⟨h0, h1⟩

theorem thirdX2Chart_eqs {T : Type} [CommRing T] [Algebra ℂ T]
    (ρ : BZeroThirdChartRing .x2 →ₐ[ℂ] T) (u : Fin 6 → T)
    (hu : ∀ k, ρ (chartX k) = u k) :
    u 3 ^ 2 + u 0 ^ 4 * u 1 ^ 4 * u 2 ^ 4 + u 1 ^ 4 + 1 + u 2 ^ 4 + u 0 ^ 4 * u 3 ^ 4 -
        u 0 * u 1 * u 2 * u 5 = 0 ∧
      u 3 + u 4 * u 5 = 0 := by
  obtain rfl : u = fun k => ρ (chartX k) := funext fun k => (hu k).symm
  have h0 := chart_relation_apply (rels := bZeroThirdRelations .x2) ρ 0
  have h1 := chart_relation_apply (rels := bZeroThirdRelations .x2) ρ 1
  simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  exact ⟨h0, h1⟩

theorem thirdSlopeChart_eqs {T : Type} [CommRing T] [Algebra ℂ T]
    (ρ : BZeroThirdChartRing .slope →ₐ[ℂ] T) (u : Fin 6 → T)
    (hu : ∀ k, ρ (chartX k) = u k) :
    u 3 ^ 2 + u 0 ^ 4 * u 1 ^ 4 * (u 5 * u 2) ^ 4 + u 1 ^ 4 + 1 + (u 5 * u 2) ^ 4 +
        u 0 ^ 4 * u 3 ^ 4 - u 0 * u 1 * u 5 = 0 ∧
      u 2 * u 3 + u 4 = 0 := by
  obtain rfl : u = fun k => ρ (chartX k) := funext fun k => (hu k).symm
  have h0 := chart_relation_apply (rels := bZeroThirdRelations .slope) ρ 0
  have h1 := chart_relation_apply (rels := bZeroThirdRelations .slope) ρ 1
  simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update] at h0 h1
  exact ⟨h0, h1⟩

/-- Explicit relations in the localization of a chart. -/
theorem loc_eqs_hu {J : Ideal BZeroIncidenceAmbient} (a : BZeroIncidenceAmbient ⧸ J) (k : Fin 6) :
    IsScalarTower.toAlgHom ℂ (BZeroIncidenceAmbient ⧸ J) (Localization.Away a) (chartX k) =
      locX a k := rfl

theorem locX_mul_locInv {J : Ideal BZeroIncidenceAmbient} (k : Fin 6) :
    locX (chartX (J := J) k) k * locInv (chartX (J := J) k) = 1 :=
  IsLocalization.Away.mul_invSelf _

/-! ## Step 1: the third-centre reciprocal-slope overlap `Q[1/h₃] ≃ R[1/w]` -/

/-- `h₃`, the slope coordinate of the third x2-chart `Q`. -/
abbrev bZeroQh3 : BZeroThirdChartRing .x2 := chartX 5
/-- `w`, the slope coordinate of the third slope chart `R`. -/
abbrev bZeroRw : BZeroThirdChartRing .slope := chartX 2

/-- The actual open `Q ∩ R ⊆ Q`: `h₃` inverted. -/
abbrev BZeroQOverlapR := Localization.Away bZeroQh3
/-- The actual open `R ∩ Q ⊆ R`: `w` inverted. -/
abbrev BZeroROverlapQ := Localization.Away bZeroRw

/-- `Q → R[1/w]`: `x2 ↦ h₂ w`, `h₃ ↦ 1/w`. -/
def bZeroQtoRwVals : Fin 6 → BZeroROverlapQ :=
  ![locX bZeroRw 0, locX bZeroRw 1, locX bZeroRw 5 * locX bZeroRw 2, locX bZeroRw 3,
    locX bZeroRw 4, locInv bZeroRw]

theorem bZeroQtoRw_rel (j : Fin 2) : aeval bZeroQtoRwVals (bZeroThirdRelations .x2 j) = 0 := by
  obtain ⟨e0, e1⟩ := thirdSlopeChart_eqs (IsScalarTower.toAlgHom ℂ _ BZeroROverlapQ)
    (fun k => locX bZeroRw k) (fun k => rfl)
  have hi : locX bZeroRw 2 * locInv bZeroRw = 1 := IsLocalization.Away.mul_invSelf _
  fin_cases j <;> simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    bZeroQtoRwVals]
  · linear_combination e0 - locX bZeroRw 0 * locX bZeroRw 1 * locX bZeroRw 5 * hi
  · linear_combination locInv bZeroRw * e1 - locX bZeroRw 3 * hi

/-- `R → Q[1/h₃]`: `w ↦ 1/h₃`, `h₂ ↦ x2 h₃`. -/
def bZeroRtoQhVals : Fin 6 → BZeroQOverlapR :=
  ![locX bZeroQh3 0, locX bZeroQh3 1, locInv bZeroQh3, locX bZeroQh3 3,
    locX bZeroQh3 4, locX bZeroQh3 2 * locX bZeroQh3 5]

theorem bZeroRtoQh_rel (j : Fin 2) : aeval bZeroRtoQhVals (bZeroThirdRelations .slope j) = 0 := by
  obtain ⟨e0, e1⟩ := thirdX2Chart_eqs (IsScalarTower.toAlgHom ℂ _ BZeroQOverlapR)
    (fun k => locX bZeroQh3 k) (fun k => rfl)
  have hi : locX bZeroQh3 5 * locInv bZeroQh3 = 1 := IsLocalization.Away.mul_invSelf _
  fin_cases j <;> simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update, bZeroRtoQhVals]
  · set u := locX bZeroQh3 5 * locInv bZeroQh3
    linear_combination e0 + (locX bZeroQh3 0 ^ 4 * locX bZeroQh3 1 ^ 4 + 1) *
      locX bZeroQh3 2 ^ 4 * (u ^ 3 + u ^ 2 + u + 1) * hi
  · linear_combination locInv bZeroQh3 * e1 - locX bZeroQh3 4 * hi

def bZeroQtoRw : BZeroThirdChartRing .x2 →ₐ[ℂ] BZeroROverlapQ :=
  chartQuotLift (bZeroThirdRelations .x2) bZeroQtoRwVals bZeroQtoRw_rel

def bZeroRtoQh : BZeroThirdChartRing .slope →ₐ[ℂ] BZeroQOverlapR :=
  chartQuotLift (bZeroThirdRelations .slope) bZeroRtoQhVals bZeroRtoQh_rel

theorem bZeroQtoRw_X (k : Fin 6) : bZeroQtoRw (chartX k) = bZeroQtoRwVals k := by
  rw [show bZeroQtoRw (chartX k) = aeval bZeroQtoRwVals (X k) from rfl, aeval_X]

theorem bZeroRtoQh_X (k : Fin 6) : bZeroRtoQh (chartX k) = bZeroRtoQhVals k := by
  rw [show bZeroRtoQh (chartX k) = aeval bZeroRtoQhVals (X k) from rfl, aeval_X]

theorem bZeroQtoRw_unit : IsUnit (bZeroQtoRw bZeroQh3) := by
  rw [bZeroQtoRw_X]; exact isUnit_invSelf _

theorem bZeroRtoQh_unit : IsUnit (bZeroRtoQh bZeroRw) := by
  rw [bZeroRtoQh_X]; exact isUnit_invSelf _

/-- **The ring isomorphism of the third-centre overlap** `Q[1/h₃] ≃ R[1/w]`. -/
def bZeroQREquiv : BZeroQOverlapR ≃+* BZeroROverlapQ :=
  awayChartEquiv bZeroQh3 bZeroRw bZeroQtoRw bZeroRtoQh bZeroQtoRw_unit bZeroRtoQh_unit
    (by
      have hi : locX bZeroQh3 5 * locInv bZeroQh3 = 1 := IsLocalization.Away.mul_invSelf _
      intro k
      rw [bZeroQtoRw_X]
      fin_cases k <;> simp [bZeroQtoRwVals, IsLocalization.Away.lift_eq, bZeroRtoQh_X,
        bZeroRtoQhVals]
      · linear_combination locX bZeroQh3 2 * hi
      · apply lift_invSelf_eq
        erw [bZeroRtoQh_X]
        simpa [bZeroRtoQhVals, mul_comm] using hi)
    (by
      have hi : locX bZeroRw 2 * locInv bZeroRw = 1 := IsLocalization.Away.mul_invSelf _
      intro k
      rw [bZeroRtoQh_X]
      fin_cases k <;> simp [bZeroRtoQhVals, IsLocalization.Away.lift_eq, bZeroQtoRw_X,
        bZeroQtoRwVals]
      · apply lift_invSelf_eq
        erw [bZeroQtoRw_X]
        simpa [bZeroQtoRwVals, mul_comm] using hi
      · linear_combination locX bZeroRw 5 * hi)

theorem bZeroQREquiv_algebraMap (x : BZeroThirdChartRing .x2) :
    bZeroQREquiv (algebraMap _ _ x) = bZeroQtoRw x :=
  IsLocalization.Away.lift_eq _ bZeroQtoRw_unit x

theorem bZeroQREquiv_symm_algebraMap (x : BZeroThirdChartRing .slope) :
    bZeroQREquiv.symm (algebraMap _ _ x) = bZeroRtoQh x :=
  IsLocalization.Away.lift_eq _ bZeroRtoQh_unit x

/-! ## Step 2: the overlap of the second slope chart with the x1-side, `P[1/v] ≃ R[1/h₂]` -/

/-- `v = x1/h`, the slope coordinate of the second slope chart `P`. -/
abbrev bZeroPv : BZeroSecondChartRing .slope := chartX 1
/-- `h`, coordinate 5 of the second slope chart `P`. -/
abbrev bZeroPh : BZeroSecondChartRing .slope := chartX 5
/-- `h₂`, coordinate 5 of the third slope chart `R`. -/
abbrev bZeroRh2 : BZeroThirdChartRing .slope := chartX 5

/-- The actual open `P ∩ R ⊆ P`: `v` inverted. -/
abbrev BZeroPOverlapR := Localization.Away bZeroPv
/-- The actual open `R ∩ P ⊆ R`: `h₂` inverted. -/
abbrev BZeroROverlapP := Localization.Away bZeroRh2

/-- `P → R[1/h₂]`: `v ↦ 1/h₂`, `x2 ↦ h₂ w`, `h ↦ x1 h₂`. -/
def bZeroPtoRhVals : Fin 6 → BZeroROverlapP :=
  ![locX bZeroRh2 0, locInv bZeroRh2, locX bZeroRh2 5 * locX bZeroRh2 2, locX bZeroRh2 3,
    locX bZeroRh2 4, locX bZeroRh2 1 * locX bZeroRh2 5]

theorem bZeroPtoRh_rel (j : Fin 2) :
    aeval bZeroPtoRhVals (bZeroSecondRelations .slope j) = 0 := by
  obtain ⟨e0, e1⟩ := thirdSlopeChart_eqs (IsScalarTower.toAlgHom ℂ _ BZeroROverlapP)
    (fun k => locX bZeroRh2 k) (fun k => rfl)
  have hi : locX bZeroRh2 5 * locInv bZeroRh2 = 1 := IsLocalization.Away.mul_invSelf _
  fin_cases j <;> simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update, bZeroPtoRhVals]
  · set u := locX bZeroRh2 5 * locInv bZeroRh2
    linear_combination e0 + (locX bZeroRh2 0 ^ 4 * (locX bZeroRh2 5 * locX bZeroRh2 2) ^ 4 + 1) *
      locX bZeroRh2 1 ^ 4 * (u ^ 3 + u ^ 2 + u + 1) * hi
  · linear_combination e1 + locX bZeroRh2 2 * locX bZeroRh2 3 * hi

/-- `R → P[1/v]`: `x1 ↦ h v`, `w ↦ x2 v`, `h₂ ↦ 1/v`. -/
def bZeroRtoPvVals : Fin 6 → BZeroPOverlapR :=
  ![locX bZeroPv 0, locX bZeroPv 5 * locX bZeroPv 1, locX bZeroPv 2 * locX bZeroPv 1,
    locX bZeroPv 3, locX bZeroPv 4, locInv bZeroPv]

theorem bZeroRtoPv_rel (j : Fin 2) :
    aeval bZeroRtoPvVals (bZeroThirdRelations .slope j) = 0 := by
  obtain ⟨e0, e1⟩ := secondSlopeChart_eqs (IsScalarTower.toAlgHom ℂ _ BZeroPOverlapR)
    (fun k => locX bZeroPv k) (fun k => rfl)
  have hi : locX bZeroPv 1 * locInv bZeroPv = 1 := IsLocalization.Away.mul_invSelf _
  fin_cases j <;> simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update, bZeroRtoPvVals]
  · set u := locX bZeroPv 1 * locInv bZeroPv
    linear_combination e0 + ((locX bZeroPv 0 ^ 4 * (locX bZeroPv 5 * locX bZeroPv 1) ^ 4 + 1) *
      locX bZeroPv 2 ^ 4 * (u ^ 3 + u ^ 2 + u + 1) - locX bZeroPv 0 * locX bZeroPv 5) * hi
  · linear_combination e1

def bZeroPtoRh : BZeroSecondChartRing .slope →ₐ[ℂ] BZeroROverlapP :=
  chartQuotLift (bZeroSecondRelations .slope) bZeroPtoRhVals bZeroPtoRh_rel

def bZeroRtoPv : BZeroThirdChartRing .slope →ₐ[ℂ] BZeroPOverlapR :=
  chartQuotLift (bZeroThirdRelations .slope) bZeroRtoPvVals bZeroRtoPv_rel

theorem bZeroPtoRh_X (k : Fin 6) : bZeroPtoRh (chartX k) = bZeroPtoRhVals k := by
  rw [show bZeroPtoRh (chartX k) = aeval bZeroPtoRhVals (X k) from rfl, aeval_X]

theorem bZeroRtoPv_X (k : Fin 6) : bZeroRtoPv (chartX k) = bZeroRtoPvVals k := by
  rw [show bZeroRtoPv (chartX k) = aeval bZeroRtoPvVals (X k) from rfl, aeval_X]

theorem bZeroPtoRh_unit : IsUnit (bZeroPtoRh bZeroPv) := by
  rw [bZeroPtoRh_X]; exact isUnit_invSelf _

theorem bZeroRtoPv_unit : IsUnit (bZeroRtoPv bZeroRh2) := by
  rw [bZeroRtoPv_X]; exact isUnit_invSelf _

/-- **The ring isomorphism of the second/third overlap** `P[1/v] ≃ R[1/h₂]`. -/
def bZeroPREquiv : BZeroPOverlapR ≃+* BZeroROverlapP :=
  awayChartEquiv bZeroPv bZeroRh2 bZeroPtoRh bZeroRtoPv bZeroPtoRh_unit bZeroRtoPv_unit
    (by
      have hi : locX bZeroPv 1 * locInv bZeroPv = 1 := IsLocalization.Away.mul_invSelf _
      intro k
      rw [bZeroPtoRh_X]
      fin_cases k <;> simp [bZeroPtoRhVals, IsLocalization.Away.lift_eq, bZeroRtoPv_X,
        bZeroRtoPvVals]
      · apply lift_invSelf_eq
        erw [bZeroRtoPv_X]
        simpa [bZeroRtoPvVals, mul_comm] using hi
      · linear_combination locX bZeroPv 2 * hi
      · linear_combination locX bZeroPv 5 * hi)
    (by
      have hi : locX bZeroRh2 5 * locInv bZeroRh2 = 1 := IsLocalization.Away.mul_invSelf _
      intro k
      rw [bZeroRtoPv_X]
      fin_cases k <;> simp [bZeroRtoPvVals, IsLocalization.Away.lift_eq, bZeroPtoRh_X,
        bZeroPtoRhVals]
      · linear_combination locX bZeroRh2 1 * hi
      · linear_combination locX bZeroRh2 2 * hi
      · apply lift_invSelf_eq
        erw [bZeroPtoRh_X]
        simpa [bZeroPtoRhVals, mul_comm] using hi)

theorem bZeroPREquiv_algebraMap (x : BZeroSecondChartRing .slope) :
    bZeroPREquiv (algebraMap _ _ x) = bZeroPtoRh x :=
  IsLocalization.Away.lift_eq _ bZeroPtoRh_unit x

theorem bZeroPREquiv_symm_algebraMap (x : BZeroThirdChartRing .slope) :
    bZeroPREquiv.symm (algebraMap _ _ x) = bZeroRtoPv x :=
  IsLocalization.Away.lift_eq _ bZeroRtoPv_unit x

/-! ## Step 3: the overlap of the unchanged sparse chart with `P`, `S[1/k] ≃ P[1/h]` -/

/-- The actual open `P ∩ S ⊆ P`: `h` inverted. -/
abbrev BZeroPOverlapS := Localization.Away bZeroPh

/-- `k`, the slope coordinate of the unchanged R54 sparse chart. -/
abbrev bZeroSk : BZeroIncidenceChartRing .sparse := bZeroIncidenceChartSlope .sparse

/-- `S → P[1/h]`: `x1 ↦ h v`, `k ↦ 1/h`. -/
def bZeroStoPhVals : Fin 6 → BZeroPOverlapS :=
  ![locX bZeroPh 0, locX bZeroPh 5 * locX bZeroPh 1, locX bZeroPh 2, locX bZeroPh 3,
    locX bZeroPh 4, locInv bZeroPh]

theorem bZeroStoPh_rel (j : Fin 2) :
    aeval bZeroStoPhVals (bZeroIncidenceRelations .sparse j) = 0 := by
  obtain ⟨e0, e1⟩ := secondSlopeChart_eqs (IsScalarTower.toAlgHom ℂ _ BZeroPOverlapS)
    (fun k => locX bZeroPh k) (fun k => rfl)
  have hi : locX bZeroPh 5 * locInv bZeroPh = 1 := IsLocalization.Away.mul_invSelf _
  fin_cases j <;> simp [bZeroIncidenceRelations, BZeroSaturationTask.ambientSparse_explicit, bZeroStoPhVals]
  · linear_combination -locInv bZeroPh * e0 - locX bZeroPh 0 * hi
  · linear_combination e1 + locX bZeroPh 1 * locX bZeroPh 2 * locX bZeroPh 3 * hi

/-- `P → S[1/k]`: `v ↦ x1 k`, `h ↦ 1/k`. -/
def bZeroPtoSkVals : Fin 6 → BZeroIncidenceOverlapRing .sparse :=
  ![locX bZeroSk 0, locX bZeroSk 1 * locX bZeroSk 5, locX bZeroSk 2, locX bZeroSk 3,
    locX bZeroSk 4, locInv bZeroSk]

theorem bZeroPtoSk_rel (j : Fin 2) :
    aeval bZeroPtoSkVals (bZeroSecondRelations .slope j) = 0 := by
  obtain ⟨e0, e1⟩ := sparseChart_eqs
    (IsScalarTower.toAlgHom ℂ _ (BZeroIncidenceOverlapRing .sparse))
    (fun k => locX bZeroSk k) (fun k => rfl)
  have hi : locX bZeroSk 5 * locInv bZeroSk = 1 :=
        IsLocalization.Away.mul_invSelf (S := BZeroIncidenceOverlapRing .sparse) bZeroSk
  fin_cases j <;> simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update, bZeroPtoSkVals]
  · set u := locX bZeroSk 5 * locInv bZeroSk
    linear_combination -locInv bZeroSk * e0 + ((locX bZeroSk 0 ^ 4 * locX bZeroSk 2 ^ 4 + 1) *
      locX bZeroSk 1 ^ 4 * (u ^ 3 + u ^ 2 + u + 1) -
      (locX bZeroSk 3 ^ 2 + locX bZeroSk 0 ^ 4 * locX bZeroSk 1 ^ 4 * locX bZeroSk 2 ^ 4 +
        locX bZeroSk 1 ^ 4 + 1 + locX bZeroSk 2 ^ 4 + locX bZeroSk 0 ^ 4 * locX bZeroSk 3 ^ 4)) * hi
  · linear_combination e1

def bZeroStoPh : BZeroIncidenceChartRing .sparse →ₐ[ℂ] BZeroPOverlapS :=
  chartQuotLift (bZeroIncidenceRelations .sparse) bZeroStoPhVals bZeroStoPh_rel

def bZeroPtoSk : BZeroSecondChartRing .slope →ₐ[ℂ] BZeroIncidenceOverlapRing .sparse :=
  chartQuotLift (bZeroSecondRelations .slope) bZeroPtoSkVals bZeroPtoSk_rel

theorem bZeroStoPh_X (k : Fin 6) : bZeroStoPh (chartX k) = bZeroStoPhVals k := by
  rw [show bZeroStoPh (chartX k) = aeval bZeroStoPhVals (X k) from rfl, aeval_X]

theorem bZeroPtoSk_X (k : Fin 6) : bZeroPtoSk (chartX k) = bZeroPtoSkVals k := by
  rw [show bZeroPtoSk (chartX k) = aeval bZeroPtoSkVals (X k) from rfl, aeval_X]

theorem bZeroStoPh_unit : IsUnit (bZeroStoPh bZeroSk) := by
  rw [show bZeroSk = chartX 5 from rfl, bZeroStoPh_X]; exact isUnit_invSelf _

theorem bZeroPtoSk_unit : IsUnit (bZeroPtoSk bZeroPh) := by
  rw [bZeroPtoSk_X]; exact isUnit_invSelf _

/-- **The ring isomorphism of the sparse / second-slope overlap** `S[1/k] ≃ P[1/h]`, on the
unchanged R54 sparse overlap ring. -/
def bZeroSPEquiv : BZeroIncidenceOverlapRing .sparse ≃+* BZeroPOverlapS :=
  awayChartEquiv bZeroSk bZeroPh bZeroStoPh bZeroPtoSk bZeroStoPh_unit bZeroPtoSk_unit
    (by
      have hi : locX bZeroSk 5 * locInv bZeroSk = 1 :=
        IsLocalization.Away.mul_invSelf (S := BZeroIncidenceOverlapRing .sparse) bZeroSk
      intro k
      rw [bZeroStoPh_X]
      fin_cases k <;> simp [bZeroStoPhVals, IsLocalization.Away.lift_eq, bZeroPtoSk_X,
        bZeroPtoSkVals]
      · linear_combination locX bZeroSk 1 * hi
      · apply lift_invSelf_eq
        erw [bZeroPtoSk_X]
        simpa [bZeroPtoSkVals, mul_comm] using hi)
    (by
      have hi : locX bZeroPh 5 * locInv bZeroPh = 1 := IsLocalization.Away.mul_invSelf _
      intro k
      rw [bZeroPtoSk_X]
      fin_cases k <;> simp [bZeroPtoSkVals, IsLocalization.Away.lift_eq, bZeroStoPh_X,
        bZeroStoPhVals]
      · linear_combination locX bZeroPh 1 * hi
      · apply lift_invSelf_eq
        erw [bZeroStoPh_X]
        simpa [bZeroStoPhVals, mul_comm] using hi)

theorem bZeroSPEquiv_algebraMap (x : BZeroIncidenceChartRing .sparse) :
    bZeroSPEquiv (algebraMap _ _ x) = bZeroStoPh x :=
  IsLocalization.Away.lift_eq _ bZeroStoPh_unit x

theorem bZeroSPEquiv_symm_algebraMap (x : BZeroSecondChartRing .slope) :
    bZeroSPEquiv.symm (algebraMap _ _ x) = bZeroPtoSk x :=
  IsLocalization.Away.lift_eq _ bZeroPtoSk_unit x

end
end E11Paper1
