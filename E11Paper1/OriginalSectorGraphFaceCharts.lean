module

public import E11Paper1.BZeroSparseResolutionCharts
public import E11Paper1.LocalizationQuotientCommutation
public import E11Paper1.OriginalSectorFaceRings
public import E11Paper1.OriginalSectorGraphCoordinates

@[expose] public section

/-! Full affine graph-face comparisons. The source is the actual
localization of the accepted graph-chart quotient. The parameter is the
literal original s; quotienting by s is done after the comparison. -/

namespace E11Paper1
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorGraphFaces
open OriginalSectorFaces OriginalSectorSigned OriginalSectorCartier OriginalSectorFaceRings

local instance ambientCommRing (c : Fin 15) : CommRing (UniversalSectorFan.A c) :=
  AddMonoidAlgebra.commRing

local instance ambientSelfAction (c : Fin 15) :
    DistribMulAction (UniversalSectorFan.A c) (UniversalSectorFan.A c) :=
  (Semiring.toModule : Module (UniversalSectorFan.A c) (UniversalSectorFan.A c)).toDistribMulAction

local instance chartBaseCommRing (i : Fin 10) (c : Fin 15) :
    CommRing (OriginalSectorGlued.ChartRing i c) := Ideal.Quotient.commRing _

-- Avoid quotient-scalar backtracking when constructing a localization.
local instance graphSelfAction (i : Fin 10) (c : Fin 15) :
    DistribMulAction (OriginalSectorGlued.ChartRing i c) (OriginalSectorGlued.ChartRing i c) :=
  (Semiring.toModule : Module (OriginalSectorGlued.ChartRing i c)
    (OriginalSectorGlued.ChartRing i c)).toDistribMulAction

abbrev Chart (i : Fin 10) (c : Fin 15) (f : Finset RayCode) :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (UniversalSectorFan.monomialDenominator c (weight i c f)))

abbrev Quotient (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) := FaceRing f ⧸ Ideal.span {graphFace i c f hf}

def chartIso (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) :
    Chart i c f ≃+* Quotient i c f hf :=
  (localizationQuotientRingEquiv (UniversalSectorFan.A c)
    (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (UniversalSectorFan.monomialDenominator c (weight i c f))).trans
  (Ideal.quotientEquiv _ _ (iso i c f hf) (by
    rw [Ideal.map_map, Ideal.map_span]
    simp only [Set.image_singleton]
    rfl))

theorem chartIso_mk (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) (a : UniversalSectorFan.A c) :
    chartIso i c f hf
      (algebraMap (OriginalSectorGlued.ChartRing i c) (Chart i c f)
        (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c}) a)) =
      Ideal.Quotient.mk (Ideal.span {graphFace i c f hf})
        (iso i c f hf (algebraMap (UniversalSectorFan.A c) _ a)) := by
  rw [chartIso, RingEquiv.trans_apply, localizationQuotientRingEquiv_mk,
    Ideal.quotientEquiv_mk]

def comparison (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) : Chart i c f ≃+* Chart j d f :=
  (chartIso i c f hi).trans
    ((graphQuotientIso i j c d f hi hj hface).toRingEquiv.trans (chartIso j d f hj).symm)

theorem comparison_coefficients (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) (a : FaceRing f) :
    comparison i j c d f hi hj hface ((chartIso i c f hi).symm (Ideal.Quotient.mk _ a)) =
      (chartIso j d f hj).symm (Ideal.Quotient.mk _ a) := by
  change (chartIso j d f hj).symm (graphQuotientIso i j c d f hi hj hface
    (chartIso i c f hi ((chartIso i c f hi).symm (Ideal.Quotient.mk _ a)))) = _
  rw [RingEquiv.apply_symm_apply, graphQuotientIso_mk]

def faceRoot (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) : FaceRing f :=
  iso i c f hf (algebraMap (UniversalSectorFan.A c) _ (UniversalSectorFan.charMonomial c 4))

theorem faceRoot_embed (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) :
    UniversalSectorFan.embed (globalRays f) (faceRoot i c f hf) =
      AddMonoidAlgebra.single globalRoot 1 := by
  have h := RingHom.congr_fun (embedding_comp i c f hf) (UniversalSectorFan.charMonomial c 4)
  change UniversalSectorFan.embed (globalRays f) (faceRoot i c f hf) =
    toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
      (UniversalSectorFan.charMonomial c 4)) at h
  rw [h, UniversalSectorFan.embed_character, root_fixed]

theorem faceRoot_eq (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d) :
    faceRoot i c f hi = faceRoot j d f hj := by
  apply UniversalSectorFan.embed_injective (globalRays f)
  rw [faceRoot_embed, faceRoot_embed]

def root (i : Fin 10) (c : Fin 15) (f : Finset RayCode) : Chart i c f :=
  algebraMap (OriginalSectorGlued.ChartRing i c) (Chart i c f) (OriginalSectorGlued.root i c)

theorem chartIso_root (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) :
    chartIso i c f hf (root i c f) =
      Ideal.Quotient.mk (Ideal.span {graphFace i c f hf}) (faceRoot i c f hf) :=
  chartIso_mk i c f hf (UniversalSectorFan.charMonomial c 4)

theorem comparison_root (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    comparison i j c d f hi hj hface (root i c f) = root j d f := by
  apply (chartIso j d f hj).injective
  simp only [comparison, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rw [chartIso_root]
  change graphQuotientIso i j c d f hi hj hface
    (Ideal.Quotient.mk _ (faceRoot i c f hi)) = _
  rw [graphQuotientIso_mk, chartIso_root, faceRoot_eq i j c d f hi hj]

theorem comparison_square (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    comparison i j c d f hi hj hface (root i c f ^ 2) = root j d f ^ 2 := by
  rw [map_pow, comparison_root]

def zeroFiberComparison (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    (Chart i c f ⧸ Ideal.span {root i c f}) ≃+* (Chart j d f ⧸ Ideal.span {root j d f}) :=
  Ideal.quotientEquiv _ _ (comparison i j c d f hi hj hface) (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {root j d f} =
      Ideal.span {comparison i j c d f hi hj hface (root i c f)}
    rw [comparison_root])

theorem zeroFiberComparison_mk (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) (a : Chart i c f) :
    zeroFiberComparison i j c d f hi hj hface (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (comparison i j c d f hi hj hface a) := rfl

theorem comparison_triangle (i j k : Fin 10) (c d e : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d) (hk : f ⊆ chartCodes k e)
    (hij : f ∈ facesOn i (sectorRays j)) (hjk : f ∈ facesOn j (sectorRays k))
    (hik : f ∈ facesOn i (sectorRays k)) :
    (comparison i j c d f hi hj hij).trans (comparison j k d e f hj hk hjk) =
      comparison i k c e f hi hk hik := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (chartIso i c f hi x)
  have hx : x = (chartIso i c f hi).symm (Ideal.Quotient.mk _ a) := by
    rw [ha, RingEquiv.symm_apply_apply]
  rw [hx, RingEquiv.trans_apply, comparison_coefficients, comparison_coefficients,
    comparison_coefficients]

end OriginalSectorGraphFaces
end
end E11Paper1


/-! The eight retained S-chart ray matrices in the ambient five-dimensional
lattice. This is a lattice identification, not yet a whole Rees-model iso. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OriginalSectorSparseLattice

def chart : Fin 8 → BZeroSpChart := ![.cA, .cB, .cC, .cD, .m1, .m2, .m3, .m4]

def index (c : Fin 8) : Fin 15 := ⟨c.val, by omega⟩

def rayMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,2; 1,0,0,0; 0,1,0,0; 1,1,1,1]

theorem rayMatrix_det : rayMatrix.det = -1 := by decide +kernel

def quotientRay (r : UniversalSectorFan.Lattice) : Fin 4 → ℤ :=
  ![r 0-r 4, r 1, r 2, r 3]

theorem common_ray (c : Fin 15) :
    UniversalSectorFan.ray c 0 = ![1,0,0,0,1] := by
  fin_cases c <;> decide +kernel

theorem ray_bridge (c : Fin 8) (l : Fin 4) :
    quotientRay (UniversalSectorFan.ray (index c) l.succ) =
      rayMatrix.mulVec (spRayVec (spChartRay (chart c) l)) := by
  fin_cases c <;> fin_cases l <;> decide +kernel

def character : (Fin 4 → ℤ) →+ UniversalSectorFan.Lattice where
  toFun m := ![m 3-m 2, m 0-m 2, m 1-m 2, 2*m 2-m 3, m 2-m 3]
  map_zero' := by ext l; fin_cases l <;> simp
  map_add' m n := by ext l; fin_cases l <;> simp <;> ring

def inverseCharacter : UniversalSectorFan.Lattice →+ (Fin 4 → ℤ) where
  toFun m := ![m 1+m 3-m 4, m 2+m 3-m 4, m 3-m 4, m 3-2*m 4]
  map_zero' := by ext l; fin_cases l <;> simp
  map_add' m n := by ext l; fin_cases l <;> simp <;> ring

theorem character_pair (m : Fin 4 → ℤ) (r : UniversalSectorFan.Lattice) :
    UniversalSectorFan.pair r (character m) =
      spPair m ![r 1, r 2, -r 0-r 1-r 2+2*r 3+r 4, r 0-r 3-r 4] := by
  simp [UniversalSectorFan.pair, character, spPair, Fin.sum_univ_four, Fin.sum_univ_five]
  ring

theorem inverse_character (m : Fin 4 → ℤ) : inverseCharacter (character m) = m := by
  ext l
  fin_cases l <;> simp [inverseCharacter, character] <;> ring

theorem character_decomposition (m : UniversalSectorFan.Lattice) :
    (m 0+m 4) • ![1,0,0,0,0] + character (inverseCharacter m) = m := by
  ext l
  fin_cases l <;> simp [character, inverseCharacter] <;> ring

theorem dual_bridge (c : Fin 8) (l : Fin 4) :
    character (spDual (chart c) l) = UniversalSectorFan.dual (index c) l.succ := by
  fin_cases c <;> fin_cases l <;> decide +kernel

theorem root_character : character spCharS = UniversalSectorFan.character 4 := by
  decide +kernel

end OriginalSectorSparseLattice
end
end E11Paper1
