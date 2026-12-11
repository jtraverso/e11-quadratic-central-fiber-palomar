module

public import E11Paper1.OriginalSectorCartierFaces

@[expose] public section

/-! Full-face graph comparisons, before passing to whole glued models.
Cartier units live in the face rings. Injective Laurent embeddings prove
equalities in those rings before quotienting; s is not inverted in the models. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorFaceRings
open OriginalSectorFaces OriginalSectorSigned OriginalSectorCartier

def weight (i : Fin 10) (c : Fin 15) (f : Finset RayCode) : Fin 5 → ℕ :=
  fun l => if rayCode i c l ∈ f then 0 else 1

theorem rays_eq (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) :
    globalRays f = (UniversalSectorFan.zeroRays c (weight i c f)).image (liftRay i) := by
  have h : f = (Finset.univ.filter fun l : Fin 5 => rayCode i c l ∈ f).image (rayCode i c) := by
    ext a
    constructor
    · intro ha
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (hf ha)
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    · rintro ha
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hl).2
  change f.image (fun r => decode (rayData r)) = _
  conv_lhs => rw [h, Finset.image_image]
  rw [UniversalSectorFan.zeroRays, Finset.image_image]
  have hw : (Finset.univ.filter fun l : Fin 5 => rayCode i c l ∈ f) =
      Finset.univ.filter (fun l => weight i c f l = 0) := by
    ext l
    simp [weight]
  rw [hw]
  apply Finset.image_congr
  intro l _
  exact rayCode_original i c l

def dual (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) :
    UniversalSectorFan.dualMonoid (globalRays f) ≃+
      UniversalSectorFan.dualMonoid (UniversalSectorFan.zeroRays c (weight i c f)) :=
  (dualEquivOfEq (rays_eq i c f hf)).trans
    (localFaceEquiv i (UniversalSectorFan.zeroRays c (weight i c f)))

def pureIso (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) :
    Localization.Away (UniversalSectorFan.monomialDenominator c (weight i c f)) ≃+* FaceRing f :=
  (UniversalSectorFan.faceEquiv c (weight i c f)).trans
    (AddMonoidAlgebra.domCongr ℂ ℂ (dual i c f hf).symm).toRingEquiv

def grade (i : Fin 10) (f : Finset RayCode) :
    UniversalSectorFan.dualMonoid (globalRays f) →+ ℤ where
  toFun m := characterEquiv i m.val 4
  map_zero' := by simp
  map_add' m n := by simp

def sign (i : Fin 10) (f : Finset RayCode) : FaceRing f ≃ₐ[ℂ] FaceRing f :=
  gradedMonoidTwist (grade i f) (-1 : ℂˣ)

def iso (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) :
    Localization.Away (UniversalSectorFan.monomialDenominator c (weight i c f)) ≃+* FaceRing f :=
  (pureIso i c f hf).trans (sign i f).toRingEquiv

theorem pureIso_monomial (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) (m : UniversalSectorFan.Cone c) (a : ℂ) :
    pureIso i c f hf (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) =
      AddMonoidAlgebra.single ((dual i c f hf).symm
        (addSemigroupInclusion (UniversalSectorFan.faceData c (weight i c f)) m)) a := by
  have he := RingHom.congr_fun (UniversalSectorFan.faceEquiv_comp c (weight i c f))
    (AddMonoidAlgebra.single m a)
  change UniversalSectorFan.faceEquiv c (weight i c f)
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) =
      addSemigroupFaceMap ℂ (UniversalSectorFan.faceData c (weight i c f))
        (AddMonoidAlgebra.single m a) at he
  rw [UniversalSectorFan.faceMap_single] at he
  change (AddMonoidAlgebra.domCongr ℂ ℂ (dual i c f hf).symm)
    ((UniversalSectorFan.faceEquiv c (weight i c f))
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a))) = _
  calc
    _ = (AddMonoidAlgebra.domCongr ℂ ℂ (dual i c f hf).symm)
        (AddMonoidAlgebra.single
          (addSemigroupInclusion (UniversalSectorFan.faceData c (weight i c f)) m) a) :=
      congrArg (fun b => (AddMonoidAlgebra.domCongr ℂ ℂ (dual i c f hf).symm) b) he
    _ = _ := AddMonoidAlgebra.domCongr_single (R := ℂ) (A := ℂ) _ _ a

theorem dual_symm_value (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) (m : UniversalSectorFan.Cone c) :
    ((dual i c f hf).symm
      (addSemigroupInclusion (UniversalSectorFan.faceData c (weight i c f)) m)).val =
        (characterEquiv i).symm m.val := rfl

theorem embedding_monomial (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) (m : UniversalSectorFan.Cone c) (a : ℂ) :
    UniversalSectorFan.embed (globalRays f)
      (iso i c f hf (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a))) =
      toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c) (AddMonoidAlgebra.single m a)) := by
  change UniversalSectorFan.embed (globalRays f)
    (sign i f (pureIso i c f hf (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)))) = _
  rw [pureIso_monomial, sign, gradedMonoidTwist_single, UniversalSectorFan.embed_single,
    UniversalSectorFan.embed_single, toGlobal_single]
  have hg : grade i f ((dual i c f hf).symm
      (addSemigroupInclusion (UniversalSectorFan.faceData c (weight i c f)) m)) = m.val 4 := by
    change (characterEquiv i
      (((dual i c f hf).symm
        (addSemigroupInclusion (UniversalSectorFan.faceData c (weight i c f)) m)).val)) 4 = _
    rw [dual_symm_value, AddEquiv.apply_symm_apply]
  rw [hg, dual_symm_value]

theorem embedding_comp (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) :
    (UniversalSectorFan.embed (globalRays f)).comp
      ((iso i c f hf).toRingHom.comp (algebraMap (UniversalSectorFan.A c) _)) =
      (toGlobal i).toRingHom.comp (UniversalSectorFan.embed (UniversalSectorFan.rays c)) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro a
    exact embedding_monomial i c f hf 0 a
  · intro m
    exact embedding_monomial i c f hf m 1

def graphFace (i : Fin 10) (c : Fin 15) (f : Finset RayCode) (hf : f ⊆ chartCodes i c) : FaceRing f :=
  iso i c f hf (algebraMap (UniversalSectorFan.A c) _ (OriginalSectorGlued.graphEquation i c))

theorem graphFace_embed (i : Fin 10) (c : Fin 15) (f : Finset RayCode)
    (hf : f ⊆ chartCodes i c) :
    UniversalSectorFan.embed (globalRays f) (graphFace i c f hf) =
      AddMonoidAlgebra.single (shift i) 1 * commonGraph := by
  have he := RingHom.congr_fun (embedding_comp i c f hf) (OriginalSectorGlued.graphEquation i c)
  change UniversalSectorFan.embed (globalRays f) (graphFace i c f hf) =
    toGlobal i (UniversalSectorFan.embed (UniversalSectorFan.rays c)
      (OriginalSectorGlued.graphEquation i c)) at he
  rw [he]
  have ha := RingHom.congr_fun (UniversalSectorFan.ambientHom_common c)
    (OriginalSectorGlued.graphPolynomial i)
  change UniversalSectorFan.embed (UniversalSectorFan.rays c)
      (OriginalSectorGlued.graphEquation i c) =
    UniversalSectorFan.commonAlg (OriginalSectorGlued.graphPolynomial i) at ha
  rw [ha]
  exact graph_image i

theorem graph_comparison (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    graphFace i c f hi = (unit i j f hface : FaceRing f) * graphFace j d f hj := by
  apply UniversalSectorFan.embed_injective (globalRays f)
  rw [map_mul, graphFace_embed, unit_embed, graphFace_embed, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, sub_add_cancel]

theorem graph_ideal_eq (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    Ideal.span {graphFace i c f hi} = Ideal.span {graphFace j d f hj} := by
  rw [graph_comparison i j c d f hi hj hface]
  exact Ideal.span_singleton_mul_left_unit (unit i j f hface).isUnit _

def graphQuotientIso (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) :
    (FaceRing f ⧸ Ideal.span {graphFace i c f hi}) ≃ₐ[ℂ]
      (FaceRing f ⧸ Ideal.span {graphFace j d f hj}) :=
  Ideal.quotientEquivAlgOfEq ℂ (graph_ideal_eq i j c d f hi hj hface)

theorem graphQuotientIso_mk (i j : Fin 10) (c d : Fin 15) (f : Finset RayCode)
    (hi : f ⊆ chartCodes i c) (hj : f ⊆ chartCodes j d)
    (hface : f ∈ facesOn i (sectorRays j)) (a : FaceRing f) :
    graphQuotientIso i j c d f hi hj hface (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  Ideal.quotientEquivAlgOfEq_mk _ _ a

end OriginalSectorFaceRings
end
end E11Paper1
