module

public import E11Paper1.BZeroSPOverlapGeneric
public import E11Paper1.OriginalPencilFacePencilOpen
public import E11Paper1.OriginalSectorFaceOpens
public import E11Paper1.OriginalSectorGraphFaceCharts
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Changing separator multiplicities on the same full face. In particular,
the squared original face denominator is retained, rather than replaced by
a dense torus or by a different graph quotient. -/

namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorWeightedFaces
open OriginalSectorFaces OriginalSectorCartier

def weightsEquiv (c : Fin 15) (w v : Fin 5 → ℕ)
    (h : UniversalSectorFan.zeroRays c w = UniversalSectorFan.zeroRays c v) :
    Localization.Away (UniversalSectorFan.monomialDenominator c w) ≃+*
      Localization.Away (UniversalSectorFan.monomialDenominator c v) :=
  (UniversalSectorFan.faceEquiv c w).trans
    ((AddMonoidAlgebra.domCongr ℂ ℂ (dualEquivOfEq h)).toRingEquiv.trans
      (UniversalSectorFan.faceEquiv c v).symm)

theorem weightsEquiv_monomial (c : Fin 15) (w v : Fin 5 → ℕ)
    (h : UniversalSectorFan.zeroRays c w = UniversalSectorFan.zeroRays c v)
    (m : UniversalSectorFan.Cone c) (a : ℂ) :
    weightsEquiv c w v h (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) =
      algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a) := by
  apply (UniversalSectorFan.faceEquiv c v).injective
  simp only [weightsEquiv, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  have hw := RingHom.congr_fun (UniversalSectorFan.faceEquiv_comp c w)
    (AddMonoidAlgebra.single m a)
  have hv := RingHom.congr_fun (UniversalSectorFan.faceEquiv_comp c v)
    (AddMonoidAlgebra.single m a)
  change UniversalSectorFan.faceEquiv c w
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) = _ at hw
  change UniversalSectorFan.faceEquiv c v
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) = _ at hv
  rw [hw, hv, UniversalSectorFan.faceMap_single, UniversalSectorFan.faceMap_single]
  change (AddMonoidAlgebra.domCongr ℂ ℂ (dualEquivOfEq h))
      (AddMonoidAlgebra.single (addSemigroupInclusion (UniversalSectorFan.faceData c w) m) a) = _
  calc
    _ = AddMonoidAlgebra.single
        (dualEquivOfEq h (addSemigroupInclusion (UniversalSectorFan.faceData c w) m)) a :=
      AddMonoidAlgebra.domCongr_single (R := ℂ) (A := ℂ) _ _ a
    _ = _ := rfl

theorem weightsEquiv_base (c : Fin 15) (w v : Fin 5 → ℕ)
    (h : UniversalSectorFan.zeroRays c w = UniversalSectorFan.zeroRays c v) :
    (weightsEquiv c w v h).toRingHom.comp (algebraMap (UniversalSectorFan.A c) _) =
      algebraMap (UniversalSectorFan.A c) _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    exact weightsEquiv_monomial c w v h 0 a
  · intro m
    exact weightsEquiv_monomial c w v h m 1

theorem restricted_weight (i j : Fin 10) (c : Fin 15) :
    OriginalSectorFaceRings.weight i c (restrictedCodes i j c) = faceWeight i j c := by
  funext l
  have hc : rayCode i c l ∈ chartCodes i c :=
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  simp only [OriginalSectorFaceRings.weight, restrictedCodes, Finset.mem_filter, hc,
    true_and, faceWeight]

def actualWeight (i j : Fin 10) (c : Fin 15) : Fin 5 → ℕ :=
  OriginalSectorFaceOpens.weight i j c + OriginalSectorFaceOpens.weight i j c

theorem actual_denominator (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.monomialDenominator c (actualWeight i j c) =
      OriginalSectorFaceOpens.element i j c ^ 2 := by
  rw [actualWeight, UniversalSectorFan.monomialDenominator_add,
    OriginalSectorFaceOpens.element_denominator, pow_two]

theorem actual_zeroRays (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.zeroRays c (actualWeight i j c) =
      UniversalSectorFan.zeroRays c (OriginalSectorFaceRings.weight i c (restrictedCodes i j c)) := by
  rw [actualWeight, UniversalSectorFan.zeroRays_add, Finset.inter_self,
    OriginalSectorFaceOpens.zeroRays_eq, restricted_weight]

theorem restricted_subset (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j c ⊆ chartCodes i c := Finset.filter_subset _ _

def actualIso (i j : Fin 10) (c : Fin 15) :
    Localization.Away (UniversalSectorFan.monomialDenominator c (actualWeight i j c)) ≃+*
      FaceRing (restrictedCodes i j c) :=
  (weightsEquiv c (actualWeight i j c)
    (OriginalSectorFaceRings.weight i c (restrictedCodes i j c)) (actual_zeroRays i j c)).trans
    (OriginalSectorFaceRings.iso i c (restrictedCodes i j c) (restricted_subset i j c))

theorem actualIso_base (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    actualIso i j c (algebraMap (UniversalSectorFan.A c) _ a) =
      OriginalSectorFaceRings.iso i c (restrictedCodes i j c) (restricted_subset i j c)
        (algebraMap (UniversalSectorFan.A c) _ a) := by
  rw [actualIso, RingEquiv.trans_apply]
  apply congrArg (OriginalSectorFaceRings.iso i c (restrictedCodes i j c) (restricted_subset i j c))
  exact RingHom.congr_fun (weightsEquiv_base c (actualWeight i j c)
    (OriginalSectorFaceRings.weight i c (restrictedCodes i j c)) (actual_zeroRays i j c)) a

abbrev GraphChart (i j : Fin 10) (c : Fin 15) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (UniversalSectorFan.monomialDenominator c (actualWeight i j c)))

def graphChartIso (i j : Fin 10) (c : Fin 15) :
    GraphChart i j c ≃+* OriginalSectorGraphFaces.Quotient i c (restrictedCodes i j c)
      (restricted_subset i j c) :=
  (localizationQuotientRingEquiv (UniversalSectorFan.A c)
    (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (UniversalSectorFan.monomialDenominator c (actualWeight i j c))).trans
  (Ideal.quotientEquiv _ _ (actualIso i j c) (by
    rw [Ideal.map_map, Ideal.map_span]
    simp only [Set.image_singleton]
    change Ideal.span {OriginalSectorFaceRings.graphFace i c _ _} =
      Ideal.span {actualIso i j c (algebraMap (UniversalSectorFan.A c) _
        (OriginalSectorGlued.graphEquation i c))}
    rw [actualIso_base]
    rfl))

theorem graphChartIso_mk (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    graphChartIso i j c
      (algebraMap (OriginalSectorGlued.ChartRing i c) (GraphChart i j c) (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (OriginalSectorFaceRings.iso i c (restrictedCodes i j c)
        (restricted_subset i j c) (algebraMap (UniversalSectorFan.A c) _ a)) := by
  rw [graphChartIso, RingEquiv.trans_apply, localizationQuotientRingEquiv_mk,
    Ideal.quotientEquiv_mk, actualIso_base]

end OriginalSectorWeightedFaces
end
end E11Paper1


/-! Identification with the actual original-pencil face separator. The
factor two comes from the frozen integral dual generators of all eleven
original cones; the resulting square is retained literally. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorOriginalFaceOpens
open OriginalSectorFaces OriginalSectorSigned

def positions (i j : Fin 10) : Finset (Fin 4) :=
  originalPencilRayFacePositions i.succ (originalPencilCommonRays i.succ j.succ)

theorem mem_positions (i j : Fin 10) (k : Fin 4) :
    k ∈ positions i j ↔ originalPencilCone i.succ k ∈ sectorRays j := by
  have h : originalPencilCone i.succ k ∈ globalConeVertices (originalPencilCone i.succ) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  simp only [positions, originalPencilRayFacePositions, Finset.mem_filter,
    Finset.mem_univ, true_and, originalPencilCommonRays, Finset.mem_inter, h, sectorRays]

theorem separator_character (i j : Fin 10) :
    characterEquiv i (extend (originalPencilFaceSeparator i.succ (positions i j))) =
      (2 : ℤ) • OriginalSectorFaceOpens.exponent i j := by
  rw [character_extend, OriginalSectorFaceOpens.exponent, OriginalSectorFaceOpens.outside,
    Finset.sum_filter, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← originalCharacterRayPairing_matrix, originalPencilFaceSeparator_pairing]
  by_cases h : originalPencilCone i.succ k ∈ sectorRays j
  · rw [if_pos ((mem_positions i j k).mpr h), if_neg (not_not.mpr h)]
    simp
  · rw [if_neg (fun h' => h ((mem_positions i j k).mp h')), if_pos h]

def coefficientAlg (c : Fin 15) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] UniversalSectorFan.A c :=
  (UniversalSectorFan.ambientAlg c).comp OriginalSectorGlued.ambientCoefficientAlg

theorem coefficient_global (i : Fin 10) (c : Fin 15)
    (m : OriginalPencilConeMonoid i.succ) :
    toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
      (coefficientAlg c (originalPencilSmoothCoefficientEquiv i (AddMonoidAlgebra.single m 1)))) =
      AddMonoidAlgebra.single (extend m.val) 1 := by
  rw [originalPencilSmoothCoefficientEquiv_single]
  have ha := RingHom.congr_fun (UniversalSectorFan.ambientHom_common c)
    (OriginalSectorGlued.ambientCoefficientAlg (MvPolynomial.monomial
      (originalPencilSmoothExponentEquiv i m) 1))
  change UniversalSectorFan.embed (UniversalSectorFan.rays c)
      (coefficientAlg c (MvPolynomial.monomial (originalPencilSmoothExponentEquiv i m) 1)) =
    UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoefficientAlg
      (MvPolynomial.monomial (originalPencilSmoothExponentEquiv i m) 1)) at ha
  rw [ha]
  change ((ambientAlg i).comp OriginalSectorGlued.ambientCoefficientAlg)
    (MvPolynomial.monomial (originalPencilSmoothExponentEquiv i m) 1) = _
  have he : (ambientAlg i).comp OriginalSectorGlued.ambientCoefficientAlg =
      MvPolynomial.aeval (fun k => AddMonoidAlgebra.single (globalX i k) (1 : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, OriginalSectorGlued.ambientCoefficientAlg,
      MvPolynomial.aeval_X]
    exact ambient_original i k
  rw [he]
  change MvPolynomial.eval₂ (algebraMap ℂ K)
    (fun k => AddMonoidAlgebra.single (globalX i k) 1)
      (MvPolynomial.monomial (originalPencilSmoothExponentEquiv i m) 1) = _
  rw [eval_monomial, original_exponent]

def denominator (i j : Fin 10) : OriginalPencilConeAlgebra i.succ :=
  originalPencilRayFaceCoefficientDenominator i.succ (originalPencilCommonRays i.succ j.succ)
    Finset.inter_subset_left

theorem denominator_square (i j : Fin 10) (c : Fin 15) :
    coefficientAlg c (originalPencilSmoothCoefficientEquiv i (denominator i j)) =
      OriginalSectorFaceOpens.element i j c ^ 2 := by
  apply (toGlobal i).injective.comp (UniversalSectorFan.embed_injective (UniversalSectorFan.rays c))
  change toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (coefficientAlg c (originalPencilSmoothCoefficientEquiv i (denominator i j)))) = _
  change toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (coefficientAlg c (originalPencilSmoothCoefficientEquiv i
      (AddMonoidAlgebra.single
        (originalPencilFaceDenominatorExponent i.succ (positions i j)) 1)))) = _
  rw [coefficient_global]
  change _ = toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (OriginalSectorFaceOpens.element i j c ^ 2))
  rw [map_pow, OriginalSectorFaceOpens.element_common, AddMonoidAlgebra.single_pow,
    one_pow, toGlobal_single]
  have he : (characterEquiv i).symm ((2 : ℕ) • OriginalSectorFaceOpens.exponent i j) =
      extend (originalPencilFaceSeparator i.succ (positions i j)) := by
    apply (characterEquiv i).injective
    rw [AddEquiv.apply_symm_apply, separator_character]
    simp only [two_smul]
  rw [he]
  have hz : ((2 : ℕ) • OriginalSectorFaceOpens.exponent i j) 4 =
      2 * OriginalSectorFaceOpens.exponent i j 4 := by simp
  rw [hz]
  have hs : (-1 : ℂˣ) ^ (2 : ℤ) = 1 := by
    apply Units.ext
    norm_num
  change AddMonoidAlgebra.single (extend (originalPencilFaceSeparator i.succ (positions i j))) 1 =
    AddMonoidAlgebra.single (extend (originalPencilFaceSeparator i.succ (positions i j)))
      (1 * (((-1 : ℂˣ) ^ (2 * OriginalSectorFaceOpens.exponent i j 4) : ℂˣ) : ℂ))
  simp only [zpow_mul, hs, one_zpow, Units.val_one, mul_one]

def originalHom (i : Fin 10) (c : Fin 15) :
    OriginalPencilChartAlgebra i.succ →+* OriginalSectorGlued.ChartRing i c :=
  (OriginalSectorGlued.rawChartHom i c).comp (originalPencilSmoothChartEquiv i).toRingHom

theorem raw_coefficient (i : Fin 10) (c : Fin 15) (f : MvPolynomial (Fin 4) ℂ) :
    OriginalSectorGlued.rawChartHom i c (Ideal.Quotient.mk _ (Polynomial.C f)) =
      Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) (coefficientAlg c f) := by
  have h := RingHom.congr_fun (OriginalSectorGlued.rawChartHom_lift i c) (Polynomial.C f)
  simpa only [RingHom.comp_apply, OriginalSectorGlued.ambientPencilHom,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, coefficientAlg,
    AlgHom.comp_apply, UniversalSectorFan.ambientHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] using h

theorem original_separator_pullback (i j : Fin 10) (c : Fin 15) :
    originalHom i c
      (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
        Finset.inter_subset_left) =
      Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
        (OriginalSectorFaceOpens.element i j c ^ 2) := by
  change OriginalSectorGlued.rawChartHom i c
    (originalPencilSmoothChartEquiv i
      (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
        Finset.inter_subset_left)) = _
  unfold originalPencilRayFacePencilElement
  erw [originalPencilSmoothChartEquiv_coefficient, raw_coefficient]
  exact congrArg (Ideal.Quotient.mk _) (denominator_square i j c)

abbrev GraphChart (i j : Fin 10) (c : Fin 15) :=
  Localization.Away (originalHom i c
    (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
      Finset.inter_subset_left))

def localizationIso (i j : Fin 10) (c : Fin 15) :
    GraphChart i j c ≃ₐ[OriginalSectorGlued.ChartRing i c]
      OriginalSectorWeightedFaces.GraphChart i j c := by
  let x : OriginalSectorGlued.ChartRing i c :=
    Ideal.Quotient.mk _ (UniversalSectorFan.monomialDenominator c
      (OriginalSectorWeightedFaces.actualWeight i j c))
  have he : x = originalHom i c
      (originalPencilRayFacePencilElement i.succ (originalPencilCommonRays i.succ j.succ)
        Finset.inter_subset_left) := by
    rw [original_separator_pullback]
    exact congrArg (Ideal.Quotient.mk _) (OriginalSectorWeightedFaces.actual_denominator i j c)
  letI : IsLocalization.Away x (GraphChart i j c) := by rw [he]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers x) _ _

def graphChartIso (i j : Fin 10) (c : Fin 15) :
    GraphChart i j c ≃+* OriginalSectorGraphFaces.Quotient i c (restrictedCodes i j c)
      (OriginalSectorWeightedFaces.restricted_subset i j c) :=
  (localizationIso i j c).toRingEquiv.trans (OriginalSectorWeightedFaces.graphChartIso i j c)

theorem graphChartIso_mk (i j : Fin 10) (c : Fin 15) (a : UniversalSectorFan.A c) :
    graphChartIso i j c
      (algebraMap (OriginalSectorGlued.ChartRing i c) (GraphChart i j c) (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk _ (OriginalSectorFaceRings.iso i c (restrictedCodes i j c)
        (OriginalSectorWeightedFaces.restricted_subset i j c)
        (algebraMap (UniversalSectorFan.A c) _ a)) := by
  change OriginalSectorWeightedFaces.graphChartIso i j c
    (localizationIso i j c (algebraMap (OriginalSectorGlued.ChartRing i c) _
      (Ideal.Quotient.mk _ a))) = _
  rw [(localizationIso i j c).commutes, OriginalSectorWeightedFaces.graphChartIso_mk]

end OriginalSectorOriginalFaceOpens
end
end E11Paper1


/-! Maps from each complete restricted ambient chart to its matching chart
in the other original sector. They are defined on the whole face, and their
common-character identity is proved before imposing the graph equation. -/

namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorFaceChartMaps
open OriginalSectorFaces OriginalSectorSigned OriginalSectorCartier OriginalSectorFaceRings

abbrev Piece (i j : Fin 10) (c : Fin 15) :=
  Localization.Away (UniversalSectorFan.monomialDenominator c
    (OriginalSectorWeightedFaces.actualWeight i j c))

theorem target_subset (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j c ⊆ chartCodes j (matchingChart i j c) :=
  (matchingChart_spec i j c).trans (Finset.filter_subset _ _)

def target (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.A (matchingChart i j c) →+* FaceRing (restrictedCodes i j c) :=
  (iso j (matchingChart i j c) (restrictedCodes i j c) (target_subset i j c)).toRingHom.comp
    (algebraMap (UniversalSectorFan.A (matchingChart i j c)) _)

def beta (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.A (matchingChart i j c) →+* Piece i j c :=
  (OriginalSectorWeightedFaces.actualIso i j c).symm.toRingHom.comp (target i j c)

def embedding (i j : Fin 10) (c : Fin 15) : Piece i j c →+* UniversalSectorFan.K :=
  (UniversalSectorFan.embed (globalRays (restrictedCodes i j c))).comp
    (OriginalSectorWeightedFaces.actualIso i j c).toRingHom

theorem embedding_injective (i j : Fin 10) (c : Fin 15) :
    Function.Injective (embedding i j c) :=
  (UniversalSectorFan.embed_injective _).comp
    (OriginalSectorWeightedFaces.actualIso i j c).injective

theorem embedding_base (i j : Fin 10) (c : Fin 15) :
    (embedding i j c).comp (algebraMap (UniversalSectorFan.A c) _) =
      (toGlobal i).toRingHom.comp (UniversalSectorFan.embed (UniversalSectorFan.rays c)) := by
  apply RingHom.ext
  intro a
  change UniversalSectorFan.embed _
    (OriginalSectorWeightedFaces.actualIso i j c (algebraMap (UniversalSectorFan.A c) _ a)) = _
  rw [OriginalSectorWeightedFaces.actualIso_base]
  exact RingHom.congr_fun (embedding_comp i c (restrictedCodes i j c)
    (OriginalSectorWeightedFaces.restricted_subset i j c)) a

theorem beta_global (i j : Fin 10) (c : Fin 15) :
    (embedding i j c).comp (beta i j c) = (toGlobal j).toRingHom.comp
      (UniversalSectorFan.embed (UniversalSectorFan.rays (matchingChart i j c))) := by
  apply RingHom.ext
  intro a
  change UniversalSectorFan.embed _ (OriginalSectorWeightedFaces.actualIso i j c
    ((OriginalSectorWeightedFaces.actualIso i j c).symm (target i j c a))) = _
  rw [RingEquiv.apply_symm_apply]
  exact RingHom.congr_fun (embedding_comp j (matchingChart i j c) (restrictedCodes i j c)
    (target_subset i j c)) a

theorem beta_root (i j : Fin 10) (c : Fin 15) :
    beta i j c (UniversalSectorFan.charMonomial (matchingChart i j c) 4) =
      algebraMap (UniversalSectorFan.A c) _ (UniversalSectorFan.charMonomial c 4) := by
  apply embedding_injective i j c
  have hl := RingHom.congr_fun (beta_global i j c)
    (UniversalSectorFan.charMonomial (matchingChart i j c) 4)
  have hr := RingHom.congr_fun (embedding_base i j c) (UniversalSectorFan.charMonomial c 4)
  change embedding i j c (beta i j c (UniversalSectorFan.charMonomial (matchingChart i j c) 4)) =
    toGlobal j (UniversalSectorFan.embed _ (UniversalSectorFan.charMonomial (matchingChart i j c) 4)) at hl
  change embedding i j c (algebraMap (UniversalSectorFan.A c) _ (UniversalSectorFan.charMonomial c 4)) =
    toGlobal i (UniversalSectorFan.embed _ (UniversalSectorFan.charMonomial c 4)) at hr
  rw [hl, hr, UniversalSectorFan.embed_character, UniversalSectorFan.embed_character,
    root_fixed, root_fixed]

theorem on_original_face (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j c ∈ facesOn i (sectorRays j) := by
  apply (mem_facesOn i _ _).mpr
  exact ⟨c, OriginalSectorWeightedFaces.restricted_subset i j c,
    fun _ hr => (Finset.mem_filter.mp hr).2⟩

def graphFaceMap (i j : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.ChartRing j (matchingChart i j c) →+*
      OriginalSectorGraphFaces.Quotient i c (restrictedCodes i j c)
        (OriginalSectorWeightedFaces.restricted_subset i j c) :=
  Ideal.quotientMap _ (target i j c) (by
    rw [Ideal.span_singleton_le_iff_mem]
    change graphFace j (matchingChart i j c) (restrictedCodes i j c) (target_subset i j c) ∈
      Ideal.span {(graphFace i c (restrictedCodes i j c)
        (OriginalSectorWeightedFaces.restricted_subset i j c))}
    rw [graph_ideal_eq i j c (matchingChart i j c) (restrictedCodes i j c)
      (OriginalSectorWeightedFaces.restricted_subset i j c) (target_subset i j c)
        (on_original_face i j c)]
    exact Ideal.subset_span (Set.mem_singleton _))

def graphBeta (i j : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.ChartRing j (matchingChart i j c) →+*
      OriginalSectorWeightedFaces.GraphChart i j c :=
  (OriginalSectorWeightedFaces.graphChartIso i j c).symm.toRingHom.comp (graphFaceMap i j c)

theorem graphBeta_root (i j : Fin 10) (c : Fin 15) :
    graphBeta i j c (OriginalSectorGlued.root j (matchingChart i j c)) =
      algebraMap (OriginalSectorGlued.ChartRing i c) _ (OriginalSectorGlued.root i c) := by
  apply (OriginalSectorWeightedFaces.graphChartIso i j c).injective
  change OriginalSectorWeightedFaces.graphChartIso i j c
    ((OriginalSectorWeightedFaces.graphChartIso i j c).symm
      (graphFaceMap i j c (OriginalSectorGlued.root j (matchingChart i j c)))) = _
  rw [RingEquiv.apply_symm_apply]
  simp only [OriginalSectorGlued.root]
  rw [OriginalSectorWeightedFaces.graphChartIso_mk]
  change Ideal.Quotient.mk _ (OriginalSectorGraphFaces.faceRoot j (matchingChart i j c)
      (restrictedCodes i j c) (target_subset i j c)) =
    Ideal.Quotient.mk _ (OriginalSectorGraphFaces.faceRoot i c (restrictedCodes i j c)
      (OriginalSectorWeightedFaces.restricted_subset i j c))
  exact congrArg (Ideal.Quotient.mk _) (OriginalSectorGraphFaces.faceRoot_eq j i
    (matchingChart i j c) c (restrictedCodes i j c) (target_subset i j c)
    (OriginalSectorWeightedFaces.restricted_subset i j c))

end OriginalSectorFaceChartMaps
end
end E11Paper1


/-! Restrictions to genuine cross intersections of the ambient face pieces.
The overlap element is the product used by the existing KGlueInput atlas. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorFaceRestrictions
open OriginalSectorFaces OriginalSectorSigned OriginalSectorCartier

abbrev fanDenominator (c d : Fin 15) : UniversalSectorFan.A c :=
  UniversalSectorFan.monomialDenominator c (UniversalSectorFan.weight c d)

theorem liftRay_injective (i : Fin 10) : Function.Injective (liftRay i) := by
  intro r t h
  apply (unimodularLatticeAddEquiv (latticeMatrix i) (latticeMatrix_unit i)).injective
  simpa only [unimodularLatticeAddEquiv_apply, ← liftRay_matrix] using h

theorem code_mem (i : Fin 10) (c d : Fin 15) (l : Fin 5) :
    rayCode i c l ∈ chartCodes i d ↔ UniversalSectorFan.ray c l ∈ UniversalSectorFan.rays d := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    have he := congrArg (fun a => decode (rayData a)) hk
    change decode (rayData (rayCode i d k)) = decode (rayData (rayCode i c l)) at he
    rw [rayCode_original, rayCode_original] at he
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, liftRay_injective i he⟩
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_univ _, ?_⟩
    apply decode_injective
    change decode (rayData (rayCode i d k)) = decode (rayData (rayCode i c l))
    rw [rayCode_original, rayCode_original, hk]

theorem separator_zero (i : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hc : f ⊆ chartCodes i c) (hd : f ⊆ chartCodes i d) :
    ∀ r ∈ globalRays f, UniversalSectorFan.pair r
      ((characterEquiv i).symm (UniversalSectorFan.separator c (UniversalSectorFan.weight c d))) = 0 := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (hc ha)
  rw [rayCode_original, pairing_transport, AddEquiv.apply_symm_apply,
    UniversalSectorFan.separator_pairing]
  have hz : UniversalSectorFan.weight c d l = 0 :=
    (UniversalSectorFan.weight_eq_zero c d l).mpr ((code_mem i c d l).mp (hd ha))
  rw [hz, Nat.cast_zero]

def face (i j : Fin 10) (c d : Fin 15) : Finset RayCode :=
  restrictedCodes i j c ∩ chartCodes i d

theorem face_source (i j : Fin 10) (c d : Fin 15) : face i j c d ⊆ chartCodes i c :=
  Finset.inter_subset_left.trans (OriginalSectorWeightedFaces.restricted_subset i j c)

theorem face_target_left (i j : Fin 10) (c d : Fin 15) :
    face i j c d ⊆ chartCodes j (matchingChart i j c) :=
  Finset.inter_subset_left.trans (OriginalSectorFaceChartMaps.target_subset i j c)

theorem face_target_right (i j : Fin 10) (c d : Fin 15) :
    face i j c d ⊆ chartCodes j (matchingChart i j d) := by
  intro r hr
  obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hr
  apply OriginalSectorFaceChartMaps.target_subset i j d
  exact Finset.mem_filter.mpr ⟨hd, (Finset.mem_filter.mp hc).2⟩

def weight (i j : Fin 10) (c d : Fin 15) : Fin 5 → ℕ :=
  OriginalSectorWeightedFaces.actualWeight i j c + UniversalSectorFan.weight c d

theorem weight_zero (i j : Fin 10) (c d : Fin 15) (l : Fin 5) :
    weight i j c d l = 0 ↔ rayCode i c l ∈ face i j c d := by
  have hc : rayCode i c l ∈ chartCodes i c :=
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  simp only [weight, OriginalSectorWeightedFaces.actualWeight, Pi.add_apply,
    Nat.add_eq_zero_iff, and_self, OriginalSectorFaceOpens.weight_zero,
    faceWeight_zero, face, Finset.mem_inter, restrictedCodes, Finset.mem_filter,
    hc, true_and, UniversalSectorFan.weight_eq_zero, code_mem]

theorem zeroRays_eq (i j : Fin 10) (c d : Fin 15) :
    UniversalSectorFan.zeroRays c (weight i j c d) =
      UniversalSectorFan.zeroRays c (OriginalSectorFaceRings.weight i c (face i j c d)) := by
  unfold UniversalSectorFan.zeroRays
  apply congrArg (fun s : Finset (Fin 5) => s.image (UniversalSectorFan.ray c))
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, weight_zero,
    OriginalSectorFaceRings.weight, ite_eq_left_iff, one_ne_zero, imp_false, not_not]

def weightedIso (i j : Fin 10) (c d : Fin 15) :
    Localization.Away (UniversalSectorFan.monomialDenominator c (weight i j c d)) ≃+*
      FaceRing (face i j c d) :=
  (OriginalSectorWeightedFaces.weightsEquiv c (weight i j c d)
    (OriginalSectorFaceRings.weight i c (face i j c d)) (zeroRays_eq i j c d)).trans
    (OriginalSectorFaceRings.iso i c _ (face_source i j c d))

theorem weightedIso_base (i j : Fin 10) (c d : Fin 15) (a : UniversalSectorFan.A c) :
    weightedIso i j c d (algebraMap (UniversalSectorFan.A c) _ a) =
      OriginalSectorFaceRings.iso i c _ (face_source i j c d)
        (algebraMap (UniversalSectorFan.A c) _ a) := by
  rw [weightedIso, RingEquiv.trans_apply]
  apply congrArg (OriginalSectorFaceRings.iso i c (face i j c d) (face_source i j c d))
  exact RingHom.congr_fun (OriginalSectorWeightedFaces.weightsEquiv_base c (weight i j c d)
    (OriginalSectorFaceRings.weight i c (face i j c d)) (zeroRays_eq i j c d)) a

abbrev Overlap (i j : Fin 10) (c d : Fin 15) :=
  Localization.Away (UniversalSectorFan.monomialDenominator c
    (OriginalSectorWeightedFaces.actualWeight i j c) * fanDenominator c d)

def overlapLocalizationIso (i j : Fin 10) (c d : Fin 15) :
    Overlap i j c d ≃ₐ[UniversalSectorFan.A c]
      Localization.Away (UniversalSectorFan.monomialDenominator c (weight i j c d)) := by
  let x := UniversalSectorFan.monomialDenominator c (weight i j c d)
  have he : x = UniversalSectorFan.monomialDenominator c
      (OriginalSectorWeightedFaces.actualWeight i j c) * fanDenominator c d :=
    UniversalSectorFan.monomialDenominator_add c _ _
  letI : IsLocalization.Away x (Overlap i j c d) := by rw [he]; infer_instance
  exact IsLocalization.algEquiv (Submonoid.powers x) _ _

def overlapIso (i j : Fin 10) (c d : Fin 15) :
    Overlap i j c d ≃+* FaceRing (face i j c d) :=
  (overlapLocalizationIso i j c d).toRingEquiv.trans (weightedIso i j c d)

theorem overlapIso_base (i j : Fin 10) (c d : Fin 15) (a : UniversalSectorFan.A c) :
    overlapIso i j c d (algebraMap (UniversalSectorFan.A c) _ a) =
      OriginalSectorFaceRings.iso i c _ (face_source i j c d)
        (algebraMap (UniversalSectorFan.A c) _ a) := by
  change weightedIso i j c d
    (overlapLocalizationIso i j c d (algebraMap (UniversalSectorFan.A c) _ a)) = _
  rw [(overlapLocalizationIso i j c d).commutes, weightedIso_base]

def overlapEmbedding (i j : Fin 10) (c d : Fin 15) :
    Overlap i j c d →+* UniversalSectorFan.K :=
  (UniversalSectorFan.embed (globalRays (face i j c d))).comp (overlapIso i j c d).toRingHom

theorem overlapEmbedding_res (i j : Fin 10) (c d : Fin 15) :
    (overlapEmbedding i j c d).comp (kRes
      (UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c))
        (fanDenominator c d)) = OriginalSectorFaceChartMaps.embedding i j c := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c)))
  apply RingHom.ext
  intro a
  change overlapEmbedding i j c d (kRes _ _ (algebraMap (UniversalSectorFan.A c) _ a)) =
    OriginalSectorFaceChartMaps.embedding i j c (algebraMap (UniversalSectorFan.A c) _ a)
  rw [kRes_algebraMap]
  change UniversalSectorFan.embed _ (overlapIso i j c d (algebraMap (UniversalSectorFan.A c) _ a)) = _
  rw [overlapIso_base]
  exact (RingHom.congr_fun (OriginalSectorFaceRings.embedding_comp i c _ (face_source i j c d)) a).trans
    (RingHom.congr_fun (OriginalSectorFaceChartMaps.embedding_base i j c) a).symm

def monomialUnit (f : Finset RayCode) (m : UniversalSectorFan.Lattice)
    (hm : ∀ r ∈ globalRays f, UniversalSectorFan.pair r m = 0) (a : ℂˣ) : (FaceRing f)ˣ where
  val := AddMonoidAlgebra.single ⟨m, fun r hr => le_of_eq (hm r hr).symm⟩ a.val
  inv := AddMonoidAlgebra.single ⟨-m, by
    intro r hr
    rw [map_neg, hm r hr, neg_zero]⟩ (↑(a⁻¹))
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    have he : (⟨m, fun r hr => le_of_eq (hm r hr).symm⟩ : UniversalSectorFan.dualMonoid (globalRays f)) +
        ⟨-m, by intro r hr; rw [map_neg, hm r hr, neg_zero]⟩ = 0 :=
      Subtype.ext (add_neg_cancel m)
    rw [he, Units.mul_inv, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single]
    have he : (⟨-m, by intro r hr; rw [map_neg, hm r hr, neg_zero]⟩ :
        UniversalSectorFan.dualMonoid (globalRays f)) +
        ⟨m, fun r hr => le_of_eq (hm r hr).symm⟩ = 0 := Subtype.ext (neg_add_cancel m)
    rw [he, Units.inv_mul, AddMonoidAlgebra.one_def]

theorem isUnit_of_embed_single (f : Finset RayCode) (x : FaceRing f)
    (m : UniversalSectorFan.Lattice) (a : ℂˣ)
    (hm : ∀ r ∈ globalRays f, UniversalSectorFan.pair r m = 0)
    (he : UniversalSectorFan.embed (globalRays f) x = AddMonoidAlgebra.single m a.val) : IsUnit x := by
  have hx : x = (monomialUnit f m hm a : FaceRing f) := by
    apply UniversalSectorFan.embed_injective (globalRays f)
    change UniversalSectorFan.embed (globalRays f) x =
      UniversalSectorFan.embed (globalRays f) (AddMonoidAlgebra.single
        (⟨m, fun r hr => le_of_eq (hm r hr).symm⟩ : UniversalSectorFan.dualMonoid (globalRays f)) a.val)
    rw [he, UniversalSectorFan.embed_single]
  rw [hx]
  exact (monomialUnit f m hm a).isUnit

theorem beta_overlap_unit (i j : Fin 10) (c d : Fin 15) :
    IsUnit (kRes
      (UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c))
      (fanDenominator c d)
      (OriginalSectorFaceChartMaps.beta i j c
        (fanDenominator (matchingChart i j c) (matchingChart i j d)))) := by
  let b := kRes
    (UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c))
    (fanDenominator c d)
    (OriginalSectorFaceChartMaps.beta i j c
      (fanDenominator (matchingChart i j c) (matchingChart i j d)))
  let m := UniversalSectorFan.separator (matchingChart i j c)
    (UniversalSectorFan.weight (matchingChart i j c) (matchingChart i j d))
  have he : UniversalSectorFan.embed (globalRays (face i j c d)) (overlapIso i j c d b) =
      AddMonoidAlgebra.single ((characterEquiv j).symm m) (((-1 : ℂˣ) ^ m 4).val) := by
    calc
      _ = OriginalSectorFaceChartMaps.embedding i j c
          (OriginalSectorFaceChartMaps.beta i j c
            (fanDenominator (matchingChart i j c) (matchingChart i j d))) :=
        RingHom.congr_fun (overlapEmbedding_res i j c d) _
      _ = toGlobal j (UniversalSectorFan.embed (UniversalSectorFan.rays (matchingChart i j c))
          (fanDenominator (matchingChart i j c) (matchingChart i j d))) :=
        RingHom.congr_fun (OriginalSectorFaceChartMaps.beta_global i j c) _
      _ = _ := by
        change toGlobal j (UniversalSectorFan.embed _
          (AddMonoidAlgebra.single (UniversalSectorFan.denominator _ _) 1)) = _
        rw [UniversalSectorFan.embed_single, toGlobal_single, one_mul]
        rfl
  have hu : IsUnit (overlapIso i j c d b) :=
    isUnit_of_embed_single _ _ _ _
      (separator_zero j (matchingChart i j c) (matchingChart i j d) _
        (face_target_left i j c d) (face_target_right i j c d)) he
  have hmap := hu.map (overlapIso i j c d).symm.toRingHom
  change IsUnit ((overlapIso i j c d).symm (overlapIso i j c d b)) at hmap
  simpa only [RingEquiv.symm_apply_apply] using hmap

abbrev element (i j : Fin 10) (c : Fin 15) : UniversalSectorFan.A c :=
  UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c)

def commonElement (i j : Fin 10) : UniversalSectorFan.K :=
  AddMonoidAlgebra.single ((2 : ℕ) • OriginalSectorFaceOpens.exponent i j) 1

theorem element_common (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.input.φ c (element i j c) = commonElement i j := by
  change UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (UniversalSectorFan.monomialDenominator c (OriginalSectorWeightedFaces.actualWeight i j c)) = _
  rw [OriginalSectorWeightedFaces.actual_denominator, map_pow,
    OriginalSectorFaceOpens.element_common, AddMonoidAlgebra.single_pow, one_pow]
  rfl

theorem commonElement_unit (i j : Fin 10) : IsUnit (commonElement i j) := by
  rw [← element_common i j 0]
  exact UniversalSectorFan.monomialDenominator_unit 0 _

theorem embedding_eq_kLoc (i j : Fin 10) (c : Fin 15)
    (hu : IsUnit (((toGlobal i).toRingHom.comp (UniversalSectorFan.embed (UniversalSectorFan.rays c))) (element i j c))) :
    OriginalSectorFaceChartMaps.embedding i j c =
      kLoc ((toGlobal i).toRingHom.comp (UniversalSectorFan.embed (UniversalSectorFan.rays c))) (element i j c) hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (element i j c))
  apply RingHom.ext
  intro a
  change OriginalSectorFaceChartMaps.embedding i j c (algebraMap (UniversalSectorFan.A c) _ a) =
    kLoc _ _ hu (algebraMap (UniversalSectorFan.A c) _ a)
  rw [kLoc_algebraMap]
  exact RingHom.congr_fun (OriginalSectorFaceChartMaps.embedding_base i j c) a

theorem beta_compat (i j : Fin 10) {Y : Scheme} (c d : Fin 15)
    (a : Y ⟶ Spec (CommRingCat.of (OriginalSectorFaceChartMaps.Piece i j c)))
    (b : Y ⟶ Spec (CommRingCat.of (OriginalSectorFaceChartMaps.Piece i j d)))
    (h : a ≫ UniversalSectorFan.input.piece (fun c => c) (element i j) c =
      b ≫ UniversalSectorFan.input.piece (fun c => c) (element i j) d) :
    a ≫ Spec.map (CommRingCat.ofHom (OriginalSectorFaceChartMaps.beta i j c)) ≫
        UniversalSectorFan.chart (matchingChart i j c) =
      b ≫ Spec.map (CommRingCat.ofHom (OriginalSectorFaceChartMaps.beta i j d)) ≫
        UniversalSectorFan.chart (matchingChart i j d) := by
  exact UniversalSectorFan.input.pieces_compat (fun c => c) (element i j) (commonElement i j)
    (element_common i j) UniversalSectorFan.input (toGlobal i).toRingHom
    ((commonElement_unit i j).map (toGlobal i).toRingHom)
    (fun c => (toGlobal i).injective.comp (UniversalSectorFan.embed_injective _))
    (toGlobal j).toRingHom (matchingChart i j) (OriginalSectorFaceChartMaps.beta i j)
    (fun c => by
      change (kLoc ((toGlobal i).toRingHom.comp
        (UniversalSectorFan.embed (UniversalSectorFan.rays c))) (element i j c) _).comp
          (OriginalSectorFaceChartMaps.beta i j c) =
        (toGlobal j).toRingHom.comp
          (UniversalSectorFan.embed (UniversalSectorFan.rays (matchingChart i j c)))
      erw [← embedding_eq_kLoc i j c]
      exact OriginalSectorFaceChartMaps.beta_global i j c)
    (beta_overlap_unit i j) c d a b h

end OriginalSectorFaceRestrictions
end
end E11Paper1


/-! Concrete affine comparisons for every pair of original smooth-sector
charts. These are inputs to the whole-model comparison, not that comparison
itself. In particular, the retained sector-1/4 Rees sources are not replaced. -/

namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OriginalSectorAffineComparisons
open OriginalSectorFaces OriginalSectorGraphFaces

def face (i j : Fin 10) (c d : Fin 15) : Finset RayCode := chartCodes i c ∩ chartCodes j d

theorem left (i j : Fin 10) (c d : Fin 15) : face i j c d ⊆ chartCodes i c :=
  Finset.inter_subset_left

theorem right (i j : Fin 10) (c d : Fin 15) : face i j c d ⊆ chartCodes j d :=
  Finset.inter_subset_right

theorem on_original_face (i j : Fin 10) (c d : Fin 15) :
    face i j c d ∈ facesOn i (sectorRays j) := by
  apply (mem_facesOn i _ _).mpr
  exact ⟨c, left i j c d, fun r hr => chartCodes_support j d (right i j c d hr)⟩

def chartIso (i j : Fin 10) (c d : Fin 15) :
    Chart i c (face i j c d) ≃+* Chart j d (face i j c d) :=
  comparison i j c d _ (left i j c d) (right i j c d) (on_original_face i j c d)

theorem chartIso_root (i j : Fin 10) (c d : Fin 15) :
    chartIso i j c d (root i c (face i j c d)) = root j d (face i j c d) :=
  comparison_root i j c d _ _ _ _

theorem chartIso_square (i j : Fin 10) (c d : Fin 15) :
    chartIso i j c d (root i c (face i j c d) ^ 2) = root j d (face i j c d) ^ 2 :=
  comparison_square i j c d _ _ _ _

def zeroFiberIso (i j : Fin 10) (c d : Fin 15) :
    (Chart i c (face i j c d) ⧸ Ideal.span {root i c (face i j c d)}) ≃+*
      (Chart j d (face i j c d) ⧸ Ideal.span {root j d (face i j c d)}) :=
  zeroFiberComparison i j c d _ (left i j c d) (right i j c d) (on_original_face i j c d)

theorem complete :
    (∀ (i j : Fin 10) (c d : Fin 15), Nonempty
      (Chart i c (face i j c d) ≃+* Chart j d (face i j c d))) ∧
    (∀ (i j : Fin 10) (c d : Fin 15),
      chartIso i j c d (root i c (face i j c d)) = root j d (face i j c d)) ∧
    (∀ (i j : Fin 10) (c d : Fin 15), Nonempty
      ((Chart i c (face i j c d) ⧸ Ideal.span {root i c (face i j c d)}) ≃+*
        (Chart j d (face i j c d) ⧸ Ideal.span {root j d (face i j c d)}))) ∧
    (∀ (i j : Fin 10) (c : Fin 15), Nonempty
      (OriginalSectorOriginalFaceOpens.GraphChart i j c ≃+*
        OriginalSectorGraphFaces.Quotient i c (restrictedCodes i j c)
          (OriginalSectorWeightedFaces.restricted_subset i j c))) :=
  ⟨fun i j c d => ⟨chartIso i j c d⟩, chartIso_root, fun i j c d => ⟨zeroFiberIso i j c d⟩,
    fun i j c => ⟨OriginalSectorOriginalFaceOpens.graphChartIso i j c⟩⟩

end OriginalSectorAffineComparisons
end
end E11Paper1


/-! An exact paired-face cover, obtained by finite maximality rather than
another table. This supplies the pieces for the existing whole-open gluing
helper; the whole-model isomorphism is not asserted here. -/
namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace OriginalSectorFaceCover
open OriginalSectorFaces

def candidates (i j : Fin 10) (c : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter fun a => restrictedCodes i j c ⊆ restrictedCodes i j a

theorem exists_chart (i j : Fin 10) (c : Fin 15) :
    ∃ a : Fin 15, restrictedCodes i j c ⊆ restrictedCodes i j a ∧
      ∀ b : Fin 15, restrictedCodes i j c ⊆ restrictedCodes i j b →
        (restrictedCodes i j b).card ≤ (restrictedCodes i j a).card := by
  have hc : c ∈ candidates i j c := by simp [candidates]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (candidates i j c)
    (fun a => (restrictedCodes i j a).card) ⟨c, hc⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
  intro b hb
  exact hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

def chart (i j : Fin 10) (c : Fin 15) : Fin 15 := Classical.choose (exists_chart i j c)

theorem source_subset (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j c ⊆ restrictedCodes i j (chart i j c) :=
  (Classical.choose_spec (exists_chart i j c)).1

def target (i j : Fin 10) (c : Fin 15) : Fin 15 := matchingChart i j (chart i j c)

theorem paired (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j (chart i j c) = restrictedCodes j i (target i j c) := by
  have h1 : restrictedCodes i j (chart i j c) ⊆ restrictedCodes j i (target i j c) :=
    matchingChart_spec i j (chart i j c)
  have h2 : restrictedCodes j i (target i j c) ⊆
      restrictedCodes i j (matchingChart j i (target i j c)) := matchingChart_spec j i (target i j c)
  apply Finset.eq_of_subset_of_card_le h1
  exact (Finset.card_le_card h2).trans
    ((Classical.choose_spec (exists_chart i j c)).2 _ ((source_subset i j c).trans (h1.trans h2)))

theorem target_cover (i j : Fin 10) (d : Fin 15) :
    ∃ c : Fin 15, restrictedCodes j i d ⊆ restrictedCodes i j (chart i j c) :=
  ⟨matchingChart j i d, (matchingChart_spec j i d).trans (source_subset i j (matchingChart j i d))⟩

end OriginalSectorFaceCover
end
end E11Paper1
