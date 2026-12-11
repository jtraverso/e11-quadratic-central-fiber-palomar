module

public import E11Paper1.OriginalPencilGlobalFaceRanges
public import E11Paper1.OriginalPencilGlobalGluingTask

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/-! # Transitions, triple pullbacks and cocycle for the ORIGINAL eleven charts

Pair transitions are the restriction maps between the face pencil rings of
the two charts along the common ray set (the pencil polynomials differ by the
Cartier unit); the pullback of two overlaps inside a chart is the face pencil
open along the triple common ray set, and the triple transitions are again
restriction maps, so the cocycle is functoriality of the restriction maps. -/

theorem originalPencilCommonRays_sub_left (i j : Fin 11) :
    originalPencilCommonRays i j ⊆ originalPencilRays i :=
  Finset.inter_subset_left

theorem originalPencilCommonRays_sub_comm (i j : Fin 11) :
    originalPencilCommonRays i j ⊆ originalPencilCommonRays j i := by
  intro v hv
  simp only [originalPencilCommonRays, Finset.mem_inter] at hv ⊢
  exact ⟨hv.2, hv.1⟩

/-- Rays common to the three original cones `i`, `j`, `k`, seen from chart `i`. -/
def originalPencilTripleRays (i j k : Fin 11) : Finset GlobalVertex :=
  originalPencilCommonRays i j ∩ originalPencilCommonRays i k

theorem originalPencilTripleRays_sub_left (i j k : Fin 11) :
    originalPencilTripleRays i j k ⊆ originalPencilCommonRays i j :=
  Finset.inter_subset_left

theorem originalPencilTripleRays_sub_right (i j k : Fin 11) :
    originalPencilTripleRays i j k ⊆ originalPencilCommonRays i k :=
  Finset.inter_subset_right

theorem originalPencilTripleRays_sub_chart (i j k : Fin 11) :
    originalPencilTripleRays i j k ⊆ originalPencilRays i :=
  (originalPencilTripleRays_sub_left i j k).trans (originalPencilCommonRays_sub_left i j)

theorem originalPencilTripleRays_sub_rotate (i j k : Fin 11) :
    originalPencilTripleRays i j k ⊆ originalPencilTripleRays j k i := by
  intro v hv
  simp only [originalPencilTripleRays, originalPencilCommonRays, Finset.mem_inter] at hv ⊢
  tauto

theorem originalPencilTripleRays_sub_unrotate (i j k : Fin 11) :
    originalPencilTripleRays j k i ⊆ originalPencilTripleRays i j k := by
  intro v hv
  simp only [originalPencilTripleRays, originalPencilCommonRays, Finset.mem_inter] at hv ⊢
  tauto

/-! ## Pair transitions -/

/-- The transition `V i j ≅ V j i` between the frozen overlap spectra. -/
def originalPencilPairTransition (i j : Fin 11) :
    OriginalPencilSchemeOverlap i j ≅ OriginalPencilSchemeOverlap j i :=
  originalPencilFaceSchemeIso i j (originalPencilCommonRays j i) (originalPencilCommonRays i j)
    (originalPencilCommonRays_sub_comm j i) (originalPencilCommonRays_sub_comm i j)
    (originalPencilCommonRays_sub_left i j) (originalPencilCommonRays_sub_left j i)

theorem originalPencilPairTransition_hom (i j : Fin 11) :
    (originalPencilPairTransition i j).hom =
      originalPencilFaceSchemeMap i j (originalPencilCommonRays j i)
        (originalPencilCommonRays i j) (originalPencilCommonRays_sub_comm i j)
        (originalPencilCommonRays_sub_left i j) (originalPencilCommonRays_sub_left j i) :=
  rfl

theorem originalPencilPairTransition_ring (i j : Fin 11) :
    (originalPencilFaceRingMap i j (originalPencilCommonRays j i)
        (originalPencilCommonRays i j) (originalPencilCommonRays_sub_comm i j)
        (originalPencilCommonRays_sub_left i j) (originalPencilCommonRays_sub_left j i)).comp
        (originalPencilOverlapLeftHom j i) =
      originalPencilOverlapRightHom i j := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  exact (originalPencilFaceRingMap_pencil i j _ _ _ _ _ f).trans
    (originalPencilOverlapRightHom_mk i j f).symm

theorem originalPencilPairTransition_right_triangle (i j : Fin 11) :
    (originalPencilPairTransition i j).hom ≫ originalPencilSchemeLeft j i =
      originalPencilSchemeRight i j := by
  rw [originalPencilPairTransition_hom]
  unfold originalPencilFaceSchemeMap originalPencilSchemeLeft originalPencilSchemeRight
  erw [originalPencil_spec_map_comp, originalPencilPairTransition_ring i j] <;> rfl

theorem originalPencilPairTransition_self (i : Fin 11) :
    (originalPencilPairTransition i i).hom = 𝟙 _ :=
  originalPencilFaceSchemeMap_refl i _ _

/-! ## Diagonal -/

theorem originalPencilSchemeLeft_range (i j : Fin 11) :
    Set.range (originalPencilSchemeLeft i j) =
      originalPencilChartFaceSet i
        (originalPencilRayFacePositions i (originalPencilCommonRays i j)) :=
  originalPencilRayFacePencilHom_range i _ _

theorem originalPencilSchemeLeft_diagonal (i : Fin 11) :
    IsIso (originalPencilSchemeLeft i i) := by
  haveI := originalPencilOverlapLeftHom_isOpenImmersion i i
  have hr : Set.range (originalPencilSchemeLeft i i) =
      Set.range (𝟙 (OriginalPencilSchemeChart i)) := by
    rw [originalPencilSchemeLeft_range]
    have hc : originalPencilCommonRays i i = originalPencilRays i := Finset.inter_self _
    rw [hc, originalPencilRayFacePositions_rays, originalPencilChartFaceSet_univ]
    symm
    exact Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (originalPencilSchemeLeft i i) _ hr,
    Category.comp_id]
  infer_instance

/-! ## Triple pullbacks -/

theorem originalPencilTriple_range (i j k : Fin 11) :
    Set.range (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i
        (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_chart i j k)))) =
      Set.range (originalPencilSchemeLeft i j) ∩ Set.range (originalPencilSchemeLeft i k) :=
  (originalPencilRayFacePencilHom_range i _ _).trans <|
    (congrArg (originalPencilChartFaceSet i) (originalPencilRayFacePositions_inter i
      (originalPencilCommonRays i j) (originalPencilCommonRays i k))).trans <|
    (originalPencilChartFaceSet_inter i _ _).trans <|
    congrArg₂ (· ∩ ·) (originalPencilSchemeLeft_range i j).symm
      (originalPencilSchemeLeft_range i k).symm

/-- The pullback of the overlaps `V i j` and `V i k` inside chart `i` is the face
pencil open along the triple common ray set. -/
def originalPencilTriplePullbackIso (i j k : Fin 11) :
    pullback (originalPencilSchemeLeft i j) (originalPencilSchemeLeft i k) ≅
      OriginalPencilFaceScheme i (originalPencilTripleRays i j k)
        (originalPencilTripleRays_sub_chart i j k) :=
  @pullbackIsoOfRangeInter _ _ _ _ (originalPencilSchemeLeft i j) (originalPencilSchemeLeft i k)
    (originalPencilOverlapLeftHom_isOpenImmersion i j)
    (originalPencilOverlapLeftHom_isOpenImmersion i k)
    (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i
      (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_chart i j k))))
    (originalPencilRayFacePencilHom_isOpenImmersion i _ _)
    (originalPencilTriple_range i j k)

theorem originalPencilFaceSchemeMap_comp_pencil (i : Fin 11) (S T : Finset GlobalVertex)
    (hTS : T ⊆ S) (hT : T ⊆ originalPencilRays i) (hS : S ⊆ originalPencilRays i) :
    originalPencilFaceSchemeMap i i S T hTS hT hS ≫
        Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i S hS)) =
      Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i T hT)) :=
  (originalPencil_spec_map_comp _ _).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (originalPencilFaceRingMap_comp_pencil_self i S T hTS hT hS))

theorem originalPencilTriplePullbackIso_inv_fst (i j k : Fin 11) :
    (originalPencilTriplePullbackIso i j k).inv ≫ pullback.fst _ _ =
      originalPencilFaceSchemeMap i i (originalPencilCommonRays i j)
        (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_left i j k)
        (originalPencilTripleRays_sub_chart i j k) (originalPencilCommonRays_sub_left i j) :=
  @pullbackIsoOfRangeInter_inv_fst _ _ _ _ (originalPencilSchemeLeft i j)
    (originalPencilSchemeLeft i k)
    (originalPencilOverlapLeftHom_isOpenImmersion i j)
    (originalPencilOverlapLeftHom_isOpenImmersion i k)
    (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i
      (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_chart i j k))))
    (originalPencilRayFacePencilHom_isOpenImmersion i _ _)
    (originalPencilTriple_range i j k) _
    (originalPencilFaceSchemeMap_comp_pencil i _ _ _ _ _)

theorem originalPencilTriplePullbackIso_inv_snd (i j k : Fin 11) :
    (originalPencilTriplePullbackIso i j k).inv ≫ pullback.snd _ _ =
      originalPencilFaceSchemeMap i i (originalPencilCommonRays i k)
        (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_right i j k)
        (originalPencilTripleRays_sub_chart i j k) (originalPencilCommonRays_sub_left i k) :=
  @pullbackIsoOfRangeInter_inv_snd _ _ _ _ (originalPencilSchemeLeft i j)
    (originalPencilSchemeLeft i k)
    (originalPencilOverlapLeftHom_isOpenImmersion i j)
    (originalPencilOverlapLeftHom_isOpenImmersion i k)
    (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i
      (originalPencilTripleRays i j k) (originalPencilTripleRays_sub_chart i j k))))
    (originalPencilRayFacePencilHom_isOpenImmersion i _ _)
    (originalPencilTriple_range i j k) _
    (originalPencilFaceSchemeMap_comp_pencil i _ _ _ _ _)

/-- The triple transition between triple-face pencil opens of charts `i` and `j`. -/
def originalPencilTripleTransition (i j k : Fin 11) :
    OriginalPencilFaceScheme i (originalPencilTripleRays i j k)
        (originalPencilTripleRays_sub_chart i j k) ≅
      OriginalPencilFaceScheme j (originalPencilTripleRays j k i)
        (originalPencilTripleRays_sub_chart j k i) :=
  originalPencilFaceSchemeIso i j (originalPencilTripleRays j k i) (originalPencilTripleRays i j k)
    (originalPencilTripleRays_sub_unrotate i j k) (originalPencilTripleRays_sub_rotate i j k)
    (originalPencilTripleRays_sub_chart i j k) (originalPencilTripleRays_sub_chart j k i)

/-- The triple-pullback transition `t'`. -/
def originalPencilTripleLift (i j k : Fin 11) :
    pullback (originalPencilSchemeLeft i j) (originalPencilSchemeLeft i k) ⟶
      pullback (originalPencilSchemeLeft j k) (originalPencilSchemeLeft j i) :=
  (originalPencilTriplePullbackIso i j k).hom ≫ (originalPencilTripleTransition i j k).hom ≫
    (originalPencilTriplePullbackIso j k i).inv

/-- Abstract shape of the triangle condition for conjugated transitions. -/
theorem originalPencil_conj_triangle {C : Type*} [Category C] {P₁ P₂ F₁ F₂ Q R : C}
    (I₁ : P₁ ≅ F₁) (I₂ : P₂ ≅ F₂) (τ : F₁ ⟶ F₂) (s : P₂ ⟶ Q) (f : P₁ ⟶ R) (t : R ⟶ Q)
    (rs : F₂ ⟶ Q) (rf : F₁ ⟶ R) (hs : I₂.inv ≫ s = rs) (hf : I₁.inv ≫ f = rf)
    (h : τ ≫ rs = rf ≫ t) :
    (I₁.hom ≫ τ ≫ I₂.inv) ≫ s = f ≫ t := by
  rw [Category.assoc, Category.assoc, hs, h, ← hf, ← Category.assoc, Iso.hom_inv_id_assoc]

/-- Abstract shape of the cocycle condition for conjugated transitions. -/
theorem originalPencil_conj_cocycle {C : Type*} [Category C] {P₁ P₂ P₃ F₁ F₂ F₃ : C}
    (I₁ : P₁ ≅ F₁) (I₂ : P₂ ≅ F₂) (I₃ : P₃ ≅ F₃) (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (c : F₃ ⟶ F₁)
    (h : a ≫ b ≫ c = 𝟙 _) :
    (I₁.hom ≫ a ≫ I₂.inv) ≫ (I₂.hom ≫ b ≫ I₃.inv) ≫ (I₃.hom ≫ c ≫ I₁.inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Iso.hom_inv_id]

theorem originalPencilTripleLift_triangle (i j k : Fin 11) :
    originalPencilTripleLift i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (originalPencilPairTransition i j).hom :=
  originalPencil_conj_triangle (originalPencilTriplePullbackIso i j k)
    (originalPencilTriplePullbackIso j k i) (originalPencilTripleTransition i j k).hom
    (pullback.snd _ _) (pullback.fst _ _) (originalPencilPairTransition i j).hom _ _
    (originalPencilTriplePullbackIso_inv_snd j k i)
    (originalPencilTriplePullbackIso_inv_fst i j k)
    ((originalPencilFaceSchemeMap_comp _ _ _ _ _ _ _ _ _ _ _).trans
      (originalPencilFaceSchemeMap_comp _ _ _ _ _ _ _ _ _ _ _).symm)

theorem originalPencilTripleTransition_cocycle (i j k : Fin 11) :
    (originalPencilTripleTransition i j k).hom ≫ (originalPencilTripleTransition j k i).hom ≫
      (originalPencilTripleTransition k i j).hom = 𝟙 _ :=
  (originalPencilFaceSchemeMap_comp_assoc _ _ _ _ _ _ _ _ _ _ _ _).trans <|
    (originalPencilFaceSchemeMap_comp _ _ _ _ _ _ _ _ _ _ _).trans
      (originalPencilFaceSchemeMap_refl _ _ _)

theorem originalPencilTripleLift_cocycle (i j k : Fin 11) :
    originalPencilTripleLift i j k ≫ originalPencilTripleLift j k i ≫
      originalPencilTripleLift k i j = 𝟙 _ :=
  originalPencil_conj_cocycle (originalPencilTriplePullbackIso i j k)
    (originalPencilTriplePullbackIso j k i) (originalPencilTriplePullbackIso k i j) _ _ _
    (originalPencilTripleTransition_cocycle i j k)

/-! ## The unconditional gluing gate -/

/-- The original eleven-chart gluing gate, constructed unconditionally. -/
def originalPencilGluingGate : OriginalPencilGluingGate where
  transition := originalPencilPairTransition
  right_triangle := originalPencilPairTransition_right_triangle
  diagonal := originalPencilSchemeLeft_diagonal
  transition_self := originalPencilPairTransition_self
  tripleLift := originalPencilTripleLift
  triple_triangle := originalPencilTripleLift_triangle
  triple_cocycle := originalPencilTripleLift_cocycle

end
end E11Paper1
