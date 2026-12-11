module

public import E11Paper1.OriginalSectorBaseTransport

@[expose] public section

/-! The actual ORIGINAL chart homomorphisms agree in the common graph
quotient, on all coefficients and on the original parameter t=s². -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
  OriginalSectorWholeGraph.originalOverlapOpen
namespace OriginalSectorOriginalBase
open OriginalSectorFaces OriginalSectorSigned OriginalSectorFaceRings OriginalSectorCartier
open OriginalSectorGraphEmbeddings OriginalSectorOriginalFaceOpens

theorem quotient_scalar (a : ℂ) :
    quotient (algebraMap ℂ UniversalSectorFan.K a) = algebraMap ℂ Common a := by
  let I : Ideal (FaceRing ∅) := Ideal.span {graphFace 0 0 ∅ (Finset.empty_subset _)}
  change Ideal.Quotient.mk I (emptyRing.symm (algebraMap ℂ UniversalSectorFan.K a)) =
    algebraMap ℂ Common a
  calc
    _ = Ideal.Quotient.mk I (algebraMap ℂ (FaceRing ∅) a) :=
      congrArg (Ideal.Quotient.mk I) ((emptyRing.symm).commutes a)
    _ = _ := (Ideal.Quotient.mkₐ ℂ I).commutes a

theorem graph_embedding_scalar (i : Fin 10) (c : Fin 15) (a : ℂ) :
    embedding i c (algebraMap ℂ (OriginalSectorGlued.ChartRing i c) a) = algebraMap ℂ Common a := by
  change embedding i c (Ideal.Quotient.mk _ (algebraMap ℂ (UniversalSectorFan.A c) a)) = _
  rw [embedding_mk]
  change quotient (toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (algebraMap ℂ (UniversalSectorFan.A c) a))) = _
  rw [UniversalSectorFan.embed_scalar, (toGlobal i).commutes, quotient_scalar]

theorem toCommon_scalar_coefficient (a : ℂ) :
    toCommon (Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℂ E11AnticanonicalLaurentPolynomial a))) =
      algebraMap ℂ Common a := by
  change Polynomial.eval₂ coefficientHom (rootValue ^ 2)
    (Polynomial.C (algebraMap ℂ E11AnticanonicalLaurentPolynomial a)) = _
  rw [Polynomial.eval₂_C]
  change coefficientHom (AddMonoidAlgebra.single 0 a) = _
  rw [coefficient_single, map_zero]
  exact quotient_scalar a

theorem graph_embedding_root (i : Fin 10) (c : Fin 15) :
    embedding i c (OriginalSectorGlued.root i c) = rootValue := by
  rw [OriginalSectorGlued.root, embedding_mk]
  change quotient (toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (UniversalSectorFan.charMonomial c 4))) = rootValue
  rw [UniversalSectorFan.embed_character, root_fixed]
  rfl

theorem originalHom_parameter (i : Fin 10) (c : Fin 15) :
    originalHom i c (originalPencilChartParameter i.succ) = OriginalSectorGlued.root i c ^ 2 := by
  change OriginalSectorGlued.rawChartHom i c
    (originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ)) = _
  rw [originalPencilSmoothChartEquiv_parameter]
  have h := RingHom.congr_fun (OriginalSectorGlued.rawChartHom_lift i c) Polynomial.X
  simpa only [RingHom.comp_apply, OriginalSectorGlued.ambientPencilHom,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_pow,
    UniversalSectorFan.ambientHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    UniversalSectorFan.ambientAlg, MvPolynomial.aeval_X, OriginalSectorGlued.root] using h

theorem chart_parameter (i : Fin 10) (c : Fin 15) :
    embedding i c (originalHom i c (originalPencilChartParameter i.succ)) =
      toCommon (originalPencilChartToLaurentHom i.succ (originalPencilChartParameter i.succ)) := by
  rw [originalHom_parameter, map_pow, graph_embedding_root, originalPencilChartParameter,
    originalPencilChartToLaurentHom_mk, Polynomial.map_X, toCommon_parameter]

theorem chart_coefficient (i : Fin 10) (c : Fin 15) (m : OriginalPencilConeMonoid i.succ) :
    embedding i c (originalHom i c (Ideal.Quotient.mk _
      (Polynomial.C (AddMonoidAlgebra.single m 1)))) =
      toCommon (originalPencilChartToLaurentHom i.succ (Ideal.Quotient.mk _
        (Polynomial.C (AddMonoidAlgebra.single m 1)))) := by
  change embedding i c (OriginalSectorGlued.rawChartHom i c
    (originalPencilSmoothChartEquiv i (Ideal.Quotient.mk _
      (Polynomial.C (AddMonoidAlgebra.single m 1))))) = _
  rw [originalPencilSmoothChartEquiv_coefficient, raw_coefficient, embedding_mk]
  change quotient (toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
    (coefficientAlg c (originalPencilSmoothCoefficientEquiv i (AddMonoidAlgebra.single m 1))))) = _
  rw [coefficient_global, originalPencilChartToLaurentHom_mk, Polynomial.map_C]
  change _ = toCommon (Ideal.Quotient.mk _ (Polynomial.C
    ((originalPencilToTorus i.succ) (AddMonoidAlgebra.single m 1))))
  rw [originalPencilToTorus_single, toCommon_coefficient]

theorem chart_scalar (i : Fin 10) (c : Fin 15) (a : ℂ) :
    embedding i c (originalHom i c (Ideal.Quotient.mk _
      (Polynomial.C (algebraMap ℂ (OriginalPencilConeAlgebra i.succ) a)))) =
      toCommon (originalPencilChartToLaurentHom i.succ (Ideal.Quotient.mk _
        (Polynomial.C (algebraMap ℂ (OriginalPencilConeAlgebra i.succ) a)))) := by
  change embedding i c (OriginalSectorGlued.rawChartHom i c
    (originalPencilSmoothChartEquiv i (Ideal.Quotient.mk _
      (Polynomial.C (algebraMap ℂ (OriginalPencilConeAlgebra i.succ) a))))) = _
  rw [originalPencilSmoothChartEquiv_coefficient, raw_coefficient,
    (originalPencilSmoothCoefficientEquiv i).commutes, (coefficientAlg c).commutes]
  change embedding i c (algebraMap ℂ (OriginalSectorGlued.ChartRing i c) a) = _
  rw [graph_embedding_scalar, originalPencilChartToLaurentHom_mk, Polynomial.map_C]
  change _ = toCommon (Ideal.Quotient.mk _ (Polynomial.C
    ((originalPencilToTorus i.succ) (algebraMap ℂ (OriginalPencilConeAlgebra i.succ) a))))
  rw [(originalPencilToTorus i.succ).commutes, toCommon_scalar_coefficient]

theorem chart_comparison (i : Fin 10) (c : Fin 15) :
    (embedding i c).comp (originalHom i c) = toCommon.comp (originalPencilChartToLaurentHom i.succ) := by
  have hc : ((embedding i c).comp (originalHom i c)).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C) =
      (toCommon.comp (originalPencilChartToLaurentHom i.succ)).comp
        ((Ideal.Quotient.mk _).comp Polynomial.C) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro a
      exact chart_scalar i c a
    · intro m
      exact chart_coefficient i c m
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · exact RingHom.congr_fun hc
  · exact chart_parameter i c

end OriginalSectorOriginalBase
end
end E11Paper1

/-! DRAFT: comparison in the ACTUAL original glued pencil through its
frozen overlap localization. No separatedness hypothesis is introduced. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
namespace OriginalSectorOriginalBase

local instance originalChartCommRing (i : Fin 11) : CommRing (OriginalPencilChartAlgebra i) :=
  Ideal.Quotient.commRing _

local instance originalChartSelfAction (i : Fin 11) :
    DistribMulAction (OriginalPencilChartAlgebra i) (OriginalPencilChartAlgebra i) :=
  (Semiring.toModule : Module (OriginalPencilChartAlgebra i)
    (OriginalPencilChartAlgebra i)).toDistribMulAction

abbrev originalSeparator (i j : Fin 11) : OriginalPencilChartAlgebra i :=
  originalPencilRayFacePencilElement i (originalPencilCommonRays i j) Finset.inter_subset_left

theorem overlapEquiv_base (i j : Fin 11) (a : OriginalPencilChartAlgebra i) :
    originalPencilOverlapLeftEquiv i j
      (algebraMap (OriginalPencilChartAlgebra i) (Localization.Away (originalSeparator i j)) a) =
      originalPencilOverlapLeftHom i j a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [originalPencilOverlapLeftHom_mk]
  exact originalPencilRayFacePencilEquiv_mk i (originalPencilCommonRays i j) Finset.inter_subset_left f

section common
variable {B L : Type} [CommRing B] [CommRing L]

def overlapLift (i j : Fin 11) (β : OriginalPencilChartAlgebra i →+* B)
    (hu : IsUnit (β (originalSeparator i j))) : OriginalPencilOverlapAlgebra i j →+* B :=
  (IsLocalization.Away.lift (originalSeparator i j)
    (S := Localization.Away (originalSeparator i j)) (g := β) hu).comp
      (originalPencilOverlapLeftEquiv i j).symm.toRingHom

theorem overlapLift_left (i j : Fin 11) (β : OriginalPencilChartAlgebra i →+* B)
    (hu : IsUnit (β (originalSeparator i j))) :
    (overlapLift i j β hu).comp (originalPencilOverlapLeftHom i j) = β := by
  apply RingHom.ext
  intro a
  change IsLocalization.Away.lift (originalSeparator i j) (g := β) hu
    ((originalPencilOverlapLeftEquiv i j).symm (originalPencilOverlapLeftHom i j a)) = β a
  rw [← overlapEquiv_base, RingEquiv.symm_apply_apply, IsLocalization.Away.lift_eq]

theorem overlapLift_common (i j : Fin 11) (κ : B →+* L) (θ : E11LaurentPencilAlgebra →+* L)
    (β : OriginalPencilChartAlgebra i →+* B) (hu : IsUnit (β (originalSeparator i j)))
    (hβ : κ.comp β = θ.comp (originalPencilChartToLaurentHom i)) :
    κ.comp (overlapLift i j β hu) = θ.comp (originalPencilOverlapToLaurentHom i j) := by
  have hh : (κ.comp (overlapLift i j β hu)).comp (originalPencilOverlapLeftEquiv i j).toRingHom =
      (θ.comp (originalPencilOverlapToLaurentHom i j)).comp
        (originalPencilOverlapLeftEquiv i j).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (originalSeparator i j))
    apply RingHom.ext
    intro a
    change κ (overlapLift i j β hu (originalPencilOverlapLeftEquiv i j
      (algebraMap (OriginalPencilChartAlgebra i) _ a))) =
      θ (originalPencilOverlapToLaurentHom i j (originalPencilOverlapLeftEquiv i j
        (algebraMap (OriginalPencilChartAlgebra i) _ a)))
    rw [overlapEquiv_base]
    have hl := RingHom.congr_fun (overlapLift_left i j β hu) a
    have ht := RingHom.congr_fun (originalPencilOverlapToLaurentHom_left i j) a
    change overlapLift i j β hu (originalPencilOverlapLeftHom i j a) = β a at hl
    change originalPencilOverlapToLaurentHom i j (originalPencilOverlapLeftHom i j a) =
      originalPencilChartToLaurentHom i a at ht
    rw [hl, ht]
    exact RingHom.congr_fun hβ a
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := (originalPencilOverlapLeftEquiv i j).surjective a
  exact RingHom.congr_fun hh z

theorem overlapLift_right (i j : Fin 11) (κ : B →+* L) (hκ : Function.Injective κ)
    (θ : E11LaurentPencilAlgebra →+* L)
    (βi : OriginalPencilChartAlgebra i →+* B) (βj : OriginalPencilChartAlgebra j →+* B)
    (hi : κ.comp βi = θ.comp (originalPencilChartToLaurentHom i))
    (hj : κ.comp βj = θ.comp (originalPencilChartToLaurentHom j))
    (hu : IsUnit (βi (originalSeparator i j))) :
    (overlapLift i j βi hu).comp (originalPencilOverlapRightHom i j) = βj := by
  apply RingHom.ext
  intro a
  apply hκ
  have h := RingHom.congr_fun (overlapLift_common i j κ θ βi hu hi)
    (originalPencilOverlapRightHom i j a)
  have ht := RingHom.congr_fun (originalPencilOverlapToLaurentHom_right i j) a
  change originalPencilOverlapToLaurentHom i j (originalPencilOverlapRightHom i j a) =
    originalPencilChartToLaurentHom j a at ht
  change κ (overlapLift i j βi hu (originalPencilOverlapRightHom i j a)) =
    θ (originalPencilOverlapToLaurentHom i j (originalPencilOverlapRightHom i j a)) at h
  rw [ht] at h
  exact h.trans (RingHom.congr_fun hj a).symm

theorem original_spec_eq (i j : Fin 11) (κ : B →+* L) (hκ : Function.Injective κ)
    (θ : E11LaurentPencilAlgebra →+* L)
    (βi : OriginalPencilChartAlgebra i →+* B) (βj : OriginalPencilChartAlgebra j →+* B)
    (hi : κ.comp βi = θ.comp (originalPencilChartToLaurentHom i))
    (hj : κ.comp βj = θ.comp (originalPencilChartToLaurentHom j))
    (hu : IsUnit (βi (originalSeparator i j))) :
    Spec.map (CommRingCat.ofHom βi) ≫ originalPencilGlobalFamilyChart i =
      Spec.map (CommRingCat.ofHom βj) ≫ originalPencilGlobalFamilyChart j := by
  let f := overlapLift i j βi hu
  have hl : f.comp (originalPencilOverlapLeftHom i j) = βi := overlapLift_left i j βi hu
  have hr : f.comp (originalPencilOverlapRightHom i j) = βj :=
    overlapLift_right i j κ hκ θ βi βj hi hj hu
  have hg : originalPencilSchemeLeft i j ≫ originalPencilGlobalFamilyChart i =
      originalPencilSchemeRight i j ≫ originalPencilGlobalFamilyChart j := by
    change originalPencilSchemeLeft i j ≫ originalPencilGlobalCompleteGate.gluing.glueData.ι i = _
    rw [← originalPencilGlobalCompleteGate.gluing.right_triangle, Category.assoc]
    exact (originalPencilGlobalCompleteGate.gluing.glueData.glue_condition i j).symm
  calc
    _ = Spec.map (CommRingCat.ofHom f) ≫ originalPencilSchemeLeft i j ≫
        originalPencilGlobalFamilyChart i := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hl]
    _ = Spec.map (CommRingCat.ofHom f) ≫ originalPencilSchemeRight i j ≫
        originalPencilGlobalFamilyChart j := by rw [hg]
    _ = _ := by
      have hs : Spec.map (CommRingCat.ofHom f) ≫ originalPencilSchemeRight i j =
          Spec.map (CommRingCat.ofHom βj) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun a => a ≫ originalPencilGlobalFamilyChart j) hs)

end common
end OriginalSectorOriginalBase
end
end E11Paper1
