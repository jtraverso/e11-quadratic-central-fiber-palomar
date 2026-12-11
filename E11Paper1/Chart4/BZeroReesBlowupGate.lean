module

public import E11Paper1.Chart4.BZeroReesBlowupGluing

@[expose] public section

/-!
# R-REES-GEOMETRIC-IDENTIFICATION, part 4 (RG4): the hypothesis-free consumer

For THE fixed `S = BZeroThirdSlopeSubstRing`, `I = (bZeroSubstW, bZeroSubstS)` and THE fixed
morphism `bZeroResToSubst : BZeroThirdSlopeResolved ⟶ Spec S`, the structure
`BZeroReesGeometricIdentification` collects RG1–RG3, and
`bZeroReesGeometricIdentification_holds` proves it with no hypotheses.

Scope: this identifies the EXISTING glued resolution `BZeroThirdSlopeResolved` with mathlib's
actual `Proj` of the genuine graded Rees algebra of `(w, s)`, over `Spec S`, compatibly with the
fixed charts, their overlap and the original parameter maps.  NOT claimed: that this is a finite
integral normalization of the singular source, projectivity, properness, crepancy, or the
universal property of blowing up.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- **The RG1–RG3 certificate** for the fixed `S`, `I = (w, s)` and `bZeroResToSubst`. -/
structure BZeroReesGeometricIdentification : Prop where
  /-- RG1: the canonical grading of the genuine Rees algebra is an internal direct sum. -/
  grading_isInternal : DirectSum.IsInternal BZeroReesGrade
  /-- RG1: the Rees algebra is generated over `A₀` by `wT, sT`. -/
  rees_generated : Algebra.adjoin (BZeroReesGrade 0) (Set.range ![bZeroReesWT, bZeroReesST]) = ⊤
  /-- RG1: `D₊(wT) ∪ D₊(sT)` covers EVERY point of `Proj` (exceptional locus included). -/
  basicOpen_cover : ∀ x : BZeroReesBlowup,
    x ∈ Proj.basicOpen BZeroReesGrade bZeroReesWT ∨ x ∈ Proj.basicOpen BZeroReesGrade bZeroReesST
  /-- RG1: every point lies in the image of one of the two standard open immersions. -/
  chart_cover : ∀ x : BZeroReesBlowup,
    (∃ y, bZeroReesAwayιW y = x) ∨ (∃ y, bZeroReesAwayιS y = x)
  /-- RG2: `A_(wT) → S[1/w]` is a bijection onto the fixed `S[s/w]`. -/
  chartW_bijective : Function.Bijective bZeroReesChartHomW
  /-- RG2: `A_(sT) → S[1/s]` is a bijection onto the fixed `S[w/s]`. -/
  chartS_bijective : Function.Bijective bZeroReesChartHomS
  /-- RG2: the identifications `A_(wT) ≃ S[s/w]`, `A_(sT) ≃ S[w/s]` preserve `S`. -/
  blowupW_base : ∀ c : BZeroThirdSlopeSubstRing,
    (bZeroReesAwayEquivBlowupW (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesWT) (reesC (I := bZeroReesIdeal) c)) :
      Localization.Away bZeroSubstW) = algebraMap _ _ c
  blowupS_base : ∀ c : BZeroThirdSlopeSubstRing,
    (bZeroReesAwayEquivBlowupS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) c)) :
      Localization.Away bZeroSubstS) = algebraMap _ _ c
  /-- RG2: `S → A₀ → A_(wT) ≃ R_w` is the fixed chart map. -/
  baseW : bZeroReesHomW.comp ((fromZeroRingHom BZeroReesGrade _).comp
    (algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0))) = (bZeroResFromSubst .w).toRingHom
  /-- RG2: `S → A₀ → A_(sT) ≃ R_s` is the fixed chart map (with its signs). -/
  baseS : bZeroReesHomS.comp ((fromZeroRingHom BZeroReesGrade _).comp
    (algebraMap BZeroThirdSlopeSubstRing (BZeroReesGrade 0))) = (bZeroResFromSubst .s).toRingHom
  /-- RG2: `sT/wT ↦ r` and `wT/sT ↦ v`. -/
  ratios : bZeroReesEquivW (reesRatio bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem) =
      resX 3 ∧
    bZeroReesEquivS (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem) = resX 3
  /-- RG2: the `s`-chart signs `w ↦ -(v² x₃)`, `s ↦ -(v x₃)`. -/
  signsS : bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) bZeroSubstW)) =
      -(resX 3 ^ 2 * resX 2) ∧
    bZeroReesEquivS (fromZeroRingHom BZeroReesGrade (Submonoid.powers bZeroReesST) (reesC (I := bZeroReesIdeal) bZeroSubstS)) =
      -(resX 3 * resX 2)
  /-- RG2: the scheme-level charts commute with the fixed chart morphisms to `Spec S`. -/
  chartW_over : bZeroReesChartW ≫ bZeroReesBlowupMap =
    Spec.map (CommRingCat.ofHom (bZeroResFromSubst .w).toRingHom)
  chartS_over : bZeroReesChartS ≫ bZeroReesBlowupMap =
    Spec.map (CommRingCat.ofHom (bZeroResFromSubst .s).toRingHom)
  /-- RG3: the transition from `A_(wT)` is the existing `R_w → R_w[1/r]`. -/
  overlap_left : ∀ x, bZeroReesOvHom (bZeroReesAwayMapL x) = algebraMap _ _ (bZeroReesHomW x)
  /-- RG3: the transition from `A_(sT)` is the existing `bZeroResStoW`. -/
  overlap_right : ∀ x, bZeroReesOvHom (bZeroReesAwayMapR x) = bZeroResStoW (bZeroReesHomS x)
  /-- RG3: through the existing `bZeroResOverlapEquiv`, it is `R_s → R_s[1/v]`. -/
  overlap_reciprocal : ∀ x, bZeroResOverlapEquiv (bZeroReesOvHom (bZeroReesAwayMapR x)) =
    algebraMap _ (BZeroResOverlap .s) (bZeroReesHomS x)
  /-- RG3: the overlap ring identification is a ring isomorphism. -/
  overlap_iso : bZeroReesOvHom.comp bZeroReesOvInv = RingHom.id _ ∧
    bZeroReesOvInv.comp bZeroReesOvHom = RingHom.id _
  /-- RG3: the ENTIRE intersection: `D₊(wT) ∩ D₊(sT) = D₊(wT·sT)`. -/
  intersection : Proj.basicOpen BZeroReesGrade bZeroReesWT ⊓
    Proj.basicOpen BZeroReesGrade bZeroReesST =
    Proj.basicOpen BZeroReesGrade (bZeroReesWT * bZeroReesST)
  /-- RG3: the actual pullback, identified with `BZeroResOverlapScheme`, has the existing
  `bZeroResInclW/S` as its projections. -/
  overlap_fst : (bZeroReesOverlapIso.hom ≫ bZeroResInclW) ≫ bZeroReesChartIsoW.hom =
    pullback.fst bZeroReesAwayιW bZeroReesAwayιS
  overlap_snd : (bZeroReesOverlapIso.hom ≫ bZeroResInclS) ≫ bZeroReesChartIsoS.hom =
    pullback.snd bZeroReesAwayιW bZeroReesAwayιS
  /-- RG3: `Φ` is over `Spec S`, with inverse commutation. -/
  phi_over : bZeroReesPhi.hom ≫ bZeroReesBlowupMap = bZeroResToSubst
  phi_inv_over : bZeroReesPhi.inv ≫ bZeroResToSubst = bZeroReesBlowupMap
  /-- RG3: chartwise agreement with both fixed embeddings. -/
  phi_charts : bZeroResι .w ≫ bZeroReesPhi.hom = bZeroReesChartIsoW.hom ≫ bZeroReesAwayιW ∧
    bZeroResι .s ≫ bZeroReesPhi.hom = bZeroReesChartIsoS.hom ≫ bZeroReesAwayιS ∧
    bZeroReesAwayιW ≫ bZeroReesPhi.inv = bZeroReesChartIsoW.inv ≫ bZeroResι .w ∧
    bZeroReesAwayιS ≫ bZeroReesPhi.inv = bZeroReesChartIsoS.inv ≫ bZeroResι .s
  /-- RG3: `Φ` preserves the actual parameter maps (via `bZeroResToQuadChart` and
  `bZeroThirdSlopeSubstEquiv`). -/
  phi_quadChart : bZeroReesPhi.hom ≫ bZeroReesToQuadChart = bZeroResToQuadChart
  phi_global : bZeroReesPhi.hom ≫ bZeroReesToGlobal = bZeroResToGlobal
  phi_parameter : bZeroReesPhi.hom ≫ bZeroReesParameter = bZeroResParameter
  phi_originalParameter : bZeroReesPhi.hom ≫ bZeroReesOriginalParameter = bZeroResOriginalParameter
  /-- `t = s²` on the genuine Rees blow-up. -/
  t_eq_s_sq : bZeroReesOriginalParameter = bZeroReesParameter ≫ bZeroIncidenceSquareParameter

/-- **RG4: the hypothesis-free consumer.** -/
theorem bZeroReesGeometricIdentification_holds : BZeroReesGeometricIdentification where
  grading_isInternal := reesGrade_isInternal _
  rees_generated := rees_adjoin_eq_top bZeroReesIdeal_eq_ws bZeroReesW_mem bZeroReesS_mem
  basicOpen_cover := bZeroRees_basicOpen_cover
  chart_cover := bZeroRees_chart_cover
  chartW_bijective := bZeroReesChartHomW_bijective
  chartS_bijective := bZeroReesChartHomS_bijective
  blowupW_base := bZeroReesAwayEquivBlowupW_base
  blowupS_base := bZeroReesAwayEquivBlowupS_base
  baseW := bZeroReesEquivW_comp_base
  baseS := bZeroReesEquivS_comp_base
  ratios := ⟨bZeroReesEquivW_ratio, bZeroReesEquivS_ratio⟩
  signsS := bZeroReesEquivS_signs
  chartW_over := bZeroReesChartW_over
  chartS_over := bZeroReesChartS_over
  overlap_left := bZeroReesOvHom_awayMapL
  overlap_right := bZeroReesOvHom_awayMapR
  overlap_reciprocal := bZeroReesOvHom_awayMapR_reciprocal
  overlap_iso := ⟨bZeroReesOvHom_comp_inv, bZeroReesOvInv_comp_hom⟩
  intersection := bZeroRees_basicOpen_inter
  overlap_fst := bZeroReesOverlapIso_fst
  overlap_snd := bZeroReesOverlapIso_snd
  phi_over := bZeroReesPhi_over
  phi_inv_over := bZeroReesPhi_inv_over
  phi_charts := bZeroReesPhi_charts
  phi_quadChart := bZeroReesPhi_toQuadChart
  phi_global := bZeroReesPhi_toGlobal
  phi_parameter := bZeroReesPhi_parameter
  phi_originalParameter := bZeroReesPhi_originalParameter
  t_eq_s_sq := bZeroRees_t_eq_s_sq

/-- The headline: a concrete isomorphism `BZeroThirdSlopeResolved ≅ Proj (Rees (w, s))` over
`Spec S`. -/
theorem bZeroThirdSlopeResolved_iso_reesProj :
    ∃ Φ : BZeroThirdSlopeResolved ≅ BZeroReesBlowup,
      Φ.hom ≫ bZeroReesBlowupMap = bZeroResToSubst ∧
      Φ.inv ≫ bZeroResToSubst = bZeroReesBlowupMap :=
  ⟨bZeroReesPhi, bZeroReesPhi_over, bZeroReesPhi_inv_over⟩

/-! Typed examples. -/

example : bZeroReesPhi.hom ≫ bZeroReesBlowupMap = bZeroResToSubst :=
  bZeroReesGeometricIdentification_holds.phi_over

example (x : BZeroReesBlowup) :
    (∃ y, bZeroReesAwayιW y = x) ∨ (∃ y, bZeroReesAwayιS y = x) :=
  bZeroReesGeometricIdentification_holds.chart_cover x

example : bZeroReesPhi.inv ≫ bZeroResOriginalParameter = bZeroReesOriginalParameter :=
  bZeroReesPhi_inv_originalParameter

example : IsIso bZeroReesPhi.hom := inferInstance

end
end E11Paper1.Chart4
