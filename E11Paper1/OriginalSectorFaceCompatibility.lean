module

public import E11Paper1.OriginalSectorFaceData
public import E11Paper1.UniversalSectorFanAlgebra

@[expose] public section

/-! Compatibility on the FULL original smooth-sector common faces.
This proves equality of the restricted fans and identifies their intrinsic
monoid rings with the actual localizations of the existing ambient charts.
It does not yet construct the graph-model scheme isomorphisms of T1F-05. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace OriginalSectorFaces

theorem raySupport_subsector (i : Fin 10) (c : Fin 15) (l : Fin 5) :
    raySupport (rayCode i c l) ⊆ sectorRays i := by
  rw [rayCode, raySupport_spec]
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem chartCodes_support (i : Fin 10) (c : Fin 15) {r : RayCode}
    (h : r ∈ chartCodes i c) : raySupport r ⊆ sectorRays i := by
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp h
  exact raySupport_subsector i c l

def facesOn (i : Fin 10) (T : Finset GlobalVertex) : Finset (Finset RayCode) :=
  Finset.univ.biUnion (fun c : Fin 15 =>
    ((chartCodes i c).filter fun r => raySupport r ⊆ T).powerset)

theorem mem_facesOn (i : Fin 10) (T : Finset GlobalVertex) (f : Finset RayCode) :
    f ∈ facesOn i T ↔ ∃ c, f ⊆ chartCodes i c ∧ ∀ r ∈ f, raySupport r ⊆ T := by
  simp only [facesOn, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun r hr => (Finset.mem_filter.mp (hc hr)).1,
      fun r hr => (Finset.mem_filter.mp (hc hr)).2⟩
  · rintro ⟨c, hc, hT⟩
    exact ⟨c, fun r hr => Finset.mem_filter.mpr ⟨hc hr, hT r hr⟩⟩

/-- Arbitrary further face restrictions commute with changing original sector. -/
theorem common_face_restriction (i j : Fin 10) (T : Finset GlobalVertex) :
    facesOn i (sectorRays j ∩ T) = facesOn j (sectorRays i ∩ T) := by
  suffices h : ∀ i j : Fin 10,
      facesOn i (sectorRays j ∩ T) ⊆ facesOn j (sectorRays i ∩ T) from
    Finset.Subset.antisymm (h i j) (h j i)
  intro i j f hf
  obtain ⟨c, hc, hT⟩ := (mem_facesOn i _ f).mp hf
  have hs : f ⊆ restrictedCodes i j c := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨hc hr, (Finset.subset_inter_iff.mp (hT r hr)).1⟩
  have hm := hs.trans (matchingChart_spec i j c)
  apply (mem_facesOn j _ f).mpr
  refine ⟨matchingChart i j c, ?_, ?_⟩
  · exact fun r hr => (Finset.mem_filter.mp (hm hr)).1
  · intro r hr
    exact Finset.subset_inter (chartCodes_support i c (hc hr))
      ((Finset.subset_inter_iff.mp (hT r hr)).2)

/-- All 45 unordered pairs, on the entire common face and all its subfaces. -/
theorem pair_faces (i j : Fin 10) : facesOn i (sectorRays j) = facesOn j (sectorRays i) := by
  simpa using common_face_restriction i j Finset.univ

theorem triple_faces (i j k : Fin 10) :
    facesOn i (sectorRays j ∩ sectorRays k) =
      facesOn j (sectorRays k ∩ sectorRays i) := by
  rw [common_face_restriction, Finset.inter_comm (sectorRays i)]

theorem decode_injective : Function.Injective (fun r : RayCode => decode (rayData r)) := by
  decide +kernel

def globalRays (f : Finset RayCode) : Finset UniversalSectorFan.Lattice :=
  f.image (fun r => decode (rayData r))

theorem globalRays_inter (f g : Finset RayCode) :
    globalRays (f ∩ g) = globalRays f ∩ globalRays g :=
  Finset.image_inter f g decode_injective

theorem pair_global_faces (i j : Fin 10) :
    (facesOn i (sectorRays j)).image globalRays =
      (facesOn j (sectorRays i)).image globalRays := by rw [pair_faces]

/-- Zero weights retain exactly the rays lying on the original common face. -/
def faceWeight (i j : Fin 10) (c : Fin 15) : Fin 5 → ℕ :=
  fun l => if raySupport (rayCode i c l) ⊆ sectorRays j then 0 else 1

theorem faceWeight_zero (i j : Fin 10) (c : Fin 15) (l : Fin 5) :
    faceWeight i j c l = 0 ↔ raySupport (rayCode i c l) ⊆ sectorRays j := by
  simp [faceWeight]

/-- The retained face is exactly the vanishing of coordinates outside the ORIGINAL common rays. -/
theorem faceWeight_original (i j : Fin 10) (c : Fin 15) (l : Fin 5) :
    faceWeight i j c l = 0 ↔ ∀ k : Fin 4,
      originalPencilCone i.succ k ∉ sectorRays j →
        baseWeights (UniversalSectorFan.ray c l) k = 0 := by
  rw [faceWeight_zero, rayCode, raySupport_spec, localCode_spec]
  constructor
  · intro h k hk
    by_contra hn
    exact hk (h (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩))
  · intro h v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    by_contra hn
    exact (Finset.mem_filter.mp hk).2 (h k hn)

theorem restricted_global_rays (i j : Fin 10) (c : Fin 15) :
    globalRays (restrictedCodes i j c) =
      (UniversalSectorFan.zeroRays c (faceWeight i j c)).image (liftRay i) := by
  rw [globalRays, restrictedCodes, chartCodes, Finset.filter_image, Finset.image_image]
  rw [UniversalSectorFan.zeroRays, Finset.image_image]
  have hw : (Finset.univ.filter fun l : Fin 5 =>
      raySupport (rayCode i c l) ⊆ sectorRays j) =
      Finset.univ.filter (fun l => faceWeight i j c l = 0) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, faceWeight_zero]
  rw [hw]
  apply Finset.image_congr
  intro l _
  exact rayCode_original i c l

/-- The actual integral matrix from local ambient valuations to global base and s. -/
def latticeMatrix (i : Fin 10) : Matrix (Fin 5) (Fin 5) ℤ := fun v =>
  if h : v.val < 4 then
    let g := fun k : Fin 4 => globalRayCoord (originalPencilCone i.succ k) ⟨v.val, h⟩
    ![g 0-g 3, g 1-g 3, g 2-g 3, 2*g 3, g 3]
  else ![0,0,0,1,0]

theorem latticeMatrix_unit (i : Fin 10) : IsUnit (latticeMatrix i).det := by
  exact (by decide +kernel : ∀ i, IsUnit (latticeMatrix i).det) i

theorem liftRay_matrix (i : Fin 10) (r : UniversalSectorFan.Lattice) :
    liftRay i r = (latticeMatrix i).mulVec r := by
  funext v
  fin_cases v <;>
    simp [liftRay, latticeMatrix, baseWeights, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.sum_univ_four] <;> ring

def characterEquiv (i : Fin 10) : UniversalSectorFan.Lattice ≃+ UniversalSectorFan.Lattice :=
  unimodularLatticeAddEquiv (latticeMatrix i).transpose
    (Matrix.isUnit_det_transpose _ (latticeMatrix_unit i))

def globalRoot : UniversalSectorFan.Lattice := ![0,0,0,0,1]

/-- The character itself is fixed: this is stronger than preserving its valuations. -/
theorem characterEquiv_root (i : Fin 10) :
    characterEquiv i globalRoot = UniversalSectorFan.character 4 := by
  rw [characterEquiv, unimodularLatticeAddEquiv_apply]
  funext l
  fin_cases l <;>
    simp [latticeMatrix, globalRoot, UniversalSectorFan.character,
      Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_five]

theorem pairing_transport (i : Fin 10) (r m : UniversalSectorFan.Lattice) :
    UniversalSectorFan.pair (liftRay i r) m =
      UniversalSectorFan.pair r (characterEquiv i m) := by
  rw [liftRay_matrix]
  change (∑ v, m v * ((latticeMatrix i).mulVec r) v) =
    ∑ l, (characterEquiv i m) l * r l
  rw [characterEquiv, unimodularLatticeAddEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Intrinsic FULL-face dual monoids in the common global character lattice. -/
def localFaceEquiv (i : Fin 10) (S : Finset UniversalSectorFan.Lattice) :
    UniversalSectorFan.dualMonoid (S.image (liftRay i)) ≃+
      UniversalSectorFan.dualMonoid S where
  toFun m := ⟨characterEquiv i m.val, by
    intro r hr
    rw [← pairing_transport]
    exact m.property _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)⟩
  invFun n := ⟨(characterEquiv i).symm n.val, by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    rw [pairing_transport, AddEquiv.apply_symm_apply]
    exact n.property v hv⟩
  left_inv m := Subtype.ext ((characterEquiv i).symm_apply_apply m.val)
  right_inv n := Subtype.ext ((characterEquiv i).apply_symm_apply n.val)
  map_add' m n := Subtype.ext (map_add (characterEquiv i) m.val n.val)

def dualEquivOfEq {S T : Finset UniversalSectorFan.Lattice} (h : S = T) :
    UniversalSectorFan.dualMonoid S ≃+ UniversalSectorFan.dualMonoid T where
  toFun m := ⟨m.val, by rw [← h]; exact m.property⟩
  invFun m := ⟨m.val, by rw [h]; exact m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def restrictedDualEquiv (i j : Fin 10) (c : Fin 15) :
    UniversalSectorFan.dualMonoid (globalRays (restrictedCodes i j c)) ≃+
      UniversalSectorFan.dualMonoid (UniversalSectorFan.zeroRays c (faceWeight i j c)) :=
  (dualEquivOfEq (restricted_global_rays i j c)).trans
    (localFaceEquiv i (UniversalSectorFan.zeroRays c (faceWeight i j c)))

/-- Actual chart localization, retaining boundary points; no dense torus substitution. -/
def faceLocalization (i j : Fin 10) (c : Fin 15) :
    Localization.Away (UniversalSectorFan.monomialDenominator c (faceWeight i j c)) ≃+*
      AddMonoidAlgebra ℂ (UniversalSectorFan.dualMonoid (globalRays (restrictedCodes i j c))) :=
  (UniversalSectorFan.faceEquiv c (faceWeight i j c)).trans
    (AddMonoidAlgebra.domCongr ℂ ℂ (restrictedDualEquiv i j c).symm).toRingEquiv

theorem faceLocalization_monomial (i j : Fin 10) (c : Fin 15)
    (m : UniversalSectorFan.Cone c) (a : ℂ) :
    faceLocalization i j c
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) =
      AddMonoidAlgebra.single ((restrictedDualEquiv i j c).symm
        (addSemigroupInclusion (UniversalSectorFan.faceData c (faceWeight i j c)) m)) a := by
  have he := RingHom.congr_fun (UniversalSectorFan.faceEquiv_comp c (faceWeight i j c))
    (AddMonoidAlgebra.single m a)
  change UniversalSectorFan.faceEquiv c (faceWeight i j c)
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a)) =
      addSemigroupFaceMap ℂ (UniversalSectorFan.faceData c (faceWeight i j c))
        (AddMonoidAlgebra.single m a) at he
  rw [UniversalSectorFan.faceMap_single] at he
  change (AddMonoidAlgebra.domCongr ℂ ℂ (restrictedDualEquiv i j c).symm)
    ((UniversalSectorFan.faceEquiv c (faceWeight i j c))
      (algebraMap (UniversalSectorFan.A c) _ (AddMonoidAlgebra.single m a))) = _
  calc
    _ = (AddMonoidAlgebra.domCongr ℂ ℂ (restrictedDualEquiv i j c).symm)
        (AddMonoidAlgebra.single
          (addSemigroupInclusion (UniversalSectorFan.faceData c (faceWeight i j c)) m) a) :=
      congrArg (fun b => (AddMonoidAlgebra.domCongr ℂ ℂ (restrictedDualEquiv i j c).symm) b) he
    _ = _ := AddMonoidAlgebra.domCongr_single (R := ℂ) (A := ℂ) _ _ a

theorem root_valuation_preserved (i : Fin 10) (c : Fin 15) (l : Fin 5) :
    decode (rayData (rayCode i c l)) 4 = UniversalSectorFan.ray c l 3 := by
  rw [rayCode_original]
  simp [liftRay]

/-- Combinatorial and full-face algebra inputs only, not the later scheme comparison gate. -/
theorem complete :
    (∀ i j, facesOn i (sectorRays j) = facesOn j (sectorRays i)) ∧
    (∀ i j k, facesOn i (sectorRays j ∩ sectorRays k) =
      facesOn j (sectorRays k ∩ sectorRays i)) ∧
    (∀ i j c, Nonempty
      (Localization.Away (UniversalSectorFan.monomialDenominator c (faceWeight i j c)) ≃+*
        AddMonoidAlgebra ℂ (UniversalSectorFan.dualMonoid (globalRays (restrictedCodes i j c))))) ∧
    (∀ i, characterEquiv i globalRoot = UniversalSectorFan.character 4) ∧
    (∀ i c l, decode (rayData (rayCode i c l)) 4 = UniversalSectorFan.ray c l 3) :=
  ⟨pair_faces, triple_faces, fun i j c => ⟨faceLocalization i j c⟩,
    characterEquiv_root, root_valuation_preserved⟩

end OriginalSectorFaces
end
end E11Paper1
