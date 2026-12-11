module

public import E11Paper1.HodgeFacetGeometry
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

@[expose] public section

namespace E11Paper1

open Finset Set

noncomputable section

/-!
# Native simplicial-complex structures for the two E11 boundaries

The maximal tetrahedra were already proved to cover the two boundaries and
to intersect in the convex hull of their common vertices.  This file closes
the downward-closure step and packages every nonempty subface in mathlib's
`Geometry.SimplicialComplex` structure.
-/

def generatedNonemptyFaceFamily {ι E : Type*}
    (vertices : ι → Finset E) : Set (Finset E) :=
  {s | ∃ k, s ⊆ vertices k}

theorem generatedNonemptyFaceFamily_isLowerSet {ι E : Type*}
    (vertices : ι → Finset E) :
    IsLowerSet (generatedNonemptyFaceFamily vertices) := by
  rw [isLowerSet_iff_Iic_subset]
  intro s hs t hts
  obtain ⟨k, hsk⟩ := hs
  refine ⟨k, ?_⟩
  exact Finset.Subset.trans hts hsk

theorem affineIndependent_mono_finset
    {E : Type*} [AddCommGroup E] [Module ℝ E] {s t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hst : s ⊆ t) :
    AffineIndependent ℝ ((↑) : s → E) := by
  change AffineIndependent ℝ (fun x : (s : Set E) => (x : E))
  change AffineIndependent ℝ (fun x : (t : Set E) => (x : E)) at ht
  exact ht.mono (by simpa using hst)

theorem generatedNonemptyFaceFamily_inter_subset {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (vertices : ι → Finset E)
    (hindep : ∀ k, AffineIndependent ℝ ((↑) : vertices k → E))
    (hmax : ∀ k l,
      convexHull ℝ (vertices k : Set E) ∩
          convexHull ℝ (vertices l : Set E) =
        convexHull ℝ ((vertices k : Set E) ∩ (vertices l : Set E)))
    {s t : Finset E}
    (hs : s ∈ generatedNonemptyFaceFamily vertices)
    (ht : t ∈ generatedNonemptyFaceFamily vertices) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  obtain ⟨k, hsk⟩ := hs
  obtain ⟨l, htl⟩ := ht
  let S := vertices k
  let T := vertices l
  let U := S ∩ T
  let A := s ∩ U
  let B := t ∩ U
  have hmax' :
      convexHull ℝ (S : Set E) ∩ convexHull ℝ (T : Set E) =
        convexHull ℝ (U : Set E) := by
    simpa [S, T, U] using hmax k l
  have hSI : AffineIndependent ℝ ((↑) : S → E) := by
    simpa [S] using hindep k
  have hTI : AffineIndependent ℝ ((↑) : T → E) := by
    simpa [T] using hindep l
  have hUS : U ⊆ S := by
    simp [U]
  have hUT : U ⊆ T := by
    simp [U]
  have hAU : A ⊆ U := by
    simp [A]
  have hBU : B ⊆ U := by
    simp [B]
  intro x hx
  have hxU : x ∈ convexHull ℝ (U : Set E) := by
    rw [← hmax']
    exact ⟨convexHull_mono hsk hx.1, convexHull_mono htl hx.2⟩
  have hxSU : x ∈ convexHull ℝ (A : Set E) := by
    have hface := hSI.convexHull_inter hsk hUS
    have hface' : convexHull ℝ (A : Set E) =
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (U : Set E) := by
      simpa [A] using hface
    rw [hface']
    exact ⟨hx.1, hxU⟩
  have hxTU : x ∈ convexHull ℝ (B : Set E) := by
    have hface := hTI.convexHull_inter htl hUT
    have hface' : convexHull ℝ (B : Set E) =
        convexHull ℝ (t : Set E) ∩ convexHull ℝ (U : Set E) := by
      simpa [B] using hface
    rw [hface']
    exact ⟨hx.2, hxU⟩
  have hUI : AffineIndependent ℝ ((↑) : U → E) :=
    affineIndependent_mono_finset hSI hUS
  have hfinal := hUI.convexHull_inter hAU hBU
  have hxAB : x ∈ convexHull ℝ ((A : Set E) ∩ (B : Set E)) := by
    rw [hfinal]
    exact ⟨hxSU, hxTU⟩
  have hAB : A ∩ B = s ∩ t := by
    ext y
    simp only [A, B, U, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hys, -⟩, hyt, -⟩
      exact ⟨hys, hyt⟩
    · rintro ⟨hys, hyt⟩
      exact ⟨⟨hys, hsk hys, htl hyt⟩, hyt, hsk hys, htl hyt⟩
  have hABset : (A : Set E) ∩ (B : Set E) =
      (s : Set E) ∩ (t : Set E) := by
    ext y
    change (y ∈ A ∧ y ∈ B) ↔ (y ∈ s ∧ y ∈ t)
    rw [← Finset.mem_inter, ← Finset.mem_inter, hAB]
  rwa [hABset] at hxAB

noncomputable def simplicialComplexOfMaximalFaces {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (vertices : ι → Finset E)
    (hindep : ∀ k, AffineIndependent ℝ ((↑) : vertices k → E))
    (hmax : ∀ k l,
      convexHull ℝ (vertices k : Set E) ∩
          convexHull ℝ (vertices l : Set E) =
        convexHull ℝ ((vertices k : Set E) ∩ (vertices l : Set E))) :
    Geometry.SimplicialComplex ℝ E :=
  Geometry.SimplicialComplex.ofErase
    (generatedNonemptyFaceFamily vertices)
    (fun s hs => by
      obtain ⟨k, hsk⟩ := hs
      exact affineIndependent_mono_finset (hindep k) hsk)
    (generatedNonemptyFaceFamily_isLowerSet vertices)
    (fun _ hs _ ht =>
      generatedNonemptyFaceFamily_inter_subset vertices hindep hmax hs ht)

def globalBoundaryVertexFamily (k : GlobalTriangulationConeIndex) :
    Fin 4 → GlobalRealPoint := fun j =>
  latticePointToReal (globalRayCoord (globalTriangulationCone k j))

def deltaBoundaryVertexFamily (k : DeltaTriangulationConeIndex) :
    Fin 4 → GlobalRealPoint := fun j =>
  latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j))

theorem globalBoundaryVertexFamily_linearIndependent
    (k : GlobalTriangulationConeIndex) :
    LinearIndependent ℝ (globalBoundaryVertexFamily k) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    (globalConeMatrix (globalTriangulationCone k)).map (Int.castRingHom ℝ)
  have hdet : A.det ≠ 0 := by
    have hcast :
        ((globalConeMatrix (globalTriangulationCone k)).det : ℝ) ≠ 0 := by
      exact_mod_cast globalTriangulationCone_determinant_ne_zero k
    change (Int.castRingHom ℝ)
      (globalConeMatrix (globalTriangulationCone k)).det ≠ 0 at hcast
    rw [(Int.castRingHom ℝ).map_det] at hcast
    exact hcast
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  simpa [A, Matrix.col, globalBoundaryVertexFamily, globalConeMatrix,
    latticePointToReal] using! hcols

theorem deltaBoundaryVertexFamily_linearIndependent
    (k : DeltaTriangulationConeIndex) :
    LinearIndependent ℝ (deltaBoundaryVertexFamily k) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    (deltaVertexConeMatrix (deltaTriangulationCone k)).map
      (Int.castRingHom ℝ)
  have hdet : A.det ≠ 0 := by
    have hcast :
        ((deltaVertexConeMatrix (deltaTriangulationCone k)).det : ℝ) ≠ 0 := by
      exact_mod_cast deltaTriangulationCone_determinant_ne_zero k
    change (Int.castRingHom ℝ)
      (deltaVertexConeMatrix (deltaTriangulationCone k)).det ≠ 0 at hcast
    rw [(Int.castRingHom ℝ).map_det] at hcast
    exact hcast
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  simpa [A, Matrix.col, deltaBoundaryVertexFamily, deltaVertexConeMatrix,
    latticePointToReal] using! hcols

theorem globalBoundaryVertexFamily_affineIndependent
    (k : GlobalTriangulationConeIndex) :
    AffineIndependent ℝ (globalBoundaryVertexFamily k) := by
  rw [affineIndependent_iff]
  intro s w _ hw
  exact (linearIndependent_iff'.mp
    (globalBoundaryVertexFamily_linearIndependent k)) s w hw

theorem deltaBoundaryVertexFamily_affineIndependent
    (k : DeltaTriangulationConeIndex) :
    AffineIndependent ℝ (deltaBoundaryVertexFamily k) := by
  rw [affineIndependent_iff]
  intro s w _ hw
  exact (linearIndependent_iff'.mp
    (deltaBoundaryVertexFamily_linearIndependent k)) s w hw

theorem globalBoundarySimplexVertexFinset_affineIndependent
    (k : GlobalTriangulationConeIndex) :
    AffineIndependent ℝ
      ((↑) : globalBoundarySimplexVertexFinset k → GlobalRealPoint) := by
  have heq : (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) =
      Set.range (globalBoundaryVertexFamily k) := by
    ext x
    simp [globalBoundarySimplexVertexFinset, globalBoundaryVertexFamily,
      globalTriangulationConeVertices]
  change AffineIndependent ℝ
    (fun x : (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) =>
      (x : GlobalRealPoint))
  rw [heq]
  exact (globalBoundaryVertexFamily_affineIndependent k).range

theorem deltaBoundarySimplexVertexFinset_affineIndependent
    (k : DeltaTriangulationConeIndex) :
    AffineIndependent ℝ
      ((↑) : deltaBoundarySimplexVertexFinset k → GlobalRealPoint) := by
  have heq : (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) =
      Set.range (deltaBoundaryVertexFamily k) := by
    ext x
    simp [deltaBoundarySimplexVertexFinset, deltaBoundaryVertexFamily,
      deltaTriangulationConeVertices]
  change AffineIndependent ℝ
    (fun x : (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) =>
      (x : GlobalRealPoint))
  rw [heq]
  exact (deltaBoundaryVertexFamily_affineIndependent k).range

theorem globalMaximalFaces_intersection :
    ∀ k l : GlobalTriangulationConeIndex,
      convexHull ℝ (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
          convexHull ℝ
            (globalBoundarySimplexVertexFinset l : Set GlobalRealPoint) =
        convexHull ℝ
          ((globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
            (globalBoundarySimplexVertexFinset l : Set GlobalRealPoint)) := by
  intro k l
  simpa [globalBoundarySimplex, globalBoundarySimplexCommonVertexFinset]
    using globalBoundarySimplex_pairwise_intersection k l

theorem deltaMaximalFaces_intersection :
    ∀ k l : DeltaTriangulationConeIndex,
      convexHull ℝ (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
          convexHull ℝ
            (deltaBoundarySimplexVertexFinset l : Set GlobalRealPoint) =
        convexHull ℝ
          ((deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
            (deltaBoundarySimplexVertexFinset l : Set GlobalRealPoint)) := by
  intro k l
  simpa [deltaBoundarySimplex, deltaBoundarySimplexCommonVertexFinset]
    using deltaBoundarySimplex_pairwise_intersection k l

noncomputable def globalBoundarySimplicialComplex :
    Geometry.SimplicialComplex ℝ GlobalRealPoint :=
  simplicialComplexOfMaximalFaces globalBoundarySimplexVertexFinset
    globalBoundarySimplexVertexFinset_affineIndependent
    globalMaximalFaces_intersection

noncomputable def deltaBoundarySimplicialComplex :
    Geometry.SimplicialComplex ℝ GlobalRealPoint :=
  simplicialComplexOfMaximalFaces deltaBoundarySimplexVertexFinset
    deltaBoundarySimplexVertexFinset_affineIndependent
    deltaMaximalFaces_intersection

theorem mem_globalBoundarySimplicialComplex_faces
    (s : Finset GlobalRealPoint) :
    s ∈ globalBoundarySimplicialComplex.faces ↔
      s.Nonempty ∧ ∃ k : GlobalTriangulationConeIndex,
        s ⊆ globalBoundarySimplexVertexFinset k := by
  simp [globalBoundarySimplicialComplex,
    simplicialComplexOfMaximalFaces, generatedNonemptyFaceFamily,
    Finset.nonempty_iff_ne_empty, and_comm]

theorem mem_deltaBoundarySimplicialComplex_faces
    (s : Finset GlobalRealPoint) :
    s ∈ deltaBoundarySimplicialComplex.faces ↔
      s.Nonempty ∧ ∃ k : DeltaTriangulationConeIndex,
        s ⊆ deltaBoundarySimplexVertexFinset k := by
  simp [deltaBoundarySimplicialComplex,
    simplicialComplexOfMaximalFaces, generatedNonemptyFaceFamily,
    Finset.nonempty_iff_ne_empty, and_comm]

theorem globalBoundarySimplexVertexFinset_mem_faces
    (k : GlobalTriangulationConeIndex) :
    globalBoundarySimplexVertexFinset k ∈
      globalBoundarySimplicialComplex.faces := by
  rw [mem_globalBoundarySimplicialComplex_faces]
  constructor
  · simp [globalBoundarySimplexVertexFinset,
      globalTriangulationConeVertices]
  · exact ⟨k, Finset.Subset.rfl⟩

theorem deltaBoundarySimplexVertexFinset_mem_faces
    (k : DeltaTriangulationConeIndex) :
    deltaBoundarySimplexVertexFinset k ∈
      deltaBoundarySimplicialComplex.faces := by
  rw [mem_deltaBoundarySimplicialComplex_faces]
  constructor
  · simp [deltaBoundarySimplexVertexFinset,
      deltaTriangulationConeVertices]
  · exact ⟨k, Finset.Subset.rfl⟩

theorem globalBoundarySimplexVertexFinset_card
    (k : GlobalTriangulationConeIndex) :
    (globalBoundarySimplexVertexFinset k).card = 4 := by
  calc
    (globalBoundarySimplexVertexFinset k).card =
        (globalBoundarySimplexCommonVertexFinset k k).card := by
      simp [globalBoundarySimplexCommonVertexFinset]
    _ = ((globalTriangulationConeVertices k) ∩
          (globalTriangulationConeVertices k)).card :=
      globalBoundarySimplexCommonVertexFinset_card k k
    _ = 4 := globalBoundaryCommonVertexCount_self k

theorem deltaBoundarySimplexVertexFinset_card
    (k : DeltaTriangulationConeIndex) :
    (deltaBoundarySimplexVertexFinset k).card = 4 := by
  calc
    (deltaBoundarySimplexVertexFinset k).card =
        (deltaBoundarySimplexCommonVertexFinset k k).card := by
      simp [deltaBoundarySimplexCommonVertexFinset]
    _ = ((deltaTriangulationConeVertices k) ∩
          (deltaTriangulationConeVertices k)).card :=
      deltaBoundarySimplexCommonVertexFinset_card k k
    _ = 4 := deltaBoundaryCommonVertexCount_self k

theorem globalBoundarySimplexVertexFinset_injective :
    Function.Injective globalBoundarySimplexVertexFinset := by
  intro k l hkl
  by_contra hne
  have hlt := globalBoundaryCommonVertexCount_lt_self k l hne
  have hcard :
      ((globalTriangulationConeVertices k) ∩
        (globalTriangulationConeVertices l)).card = 4 := by
    rw [← globalBoundarySimplexCommonVertexFinset_card]
    simp [globalBoundarySimplexCommonVertexFinset, hkl,
      globalBoundarySimplexVertexFinset_card]
  omega

theorem deltaBoundarySimplexVertexFinset_injective :
    Function.Injective deltaBoundarySimplexVertexFinset := by
  intro k l hkl
  by_contra hne
  have hlt := deltaBoundaryCommonVertexCount_lt_self k l hne
  have hcard :
      ((deltaTriangulationConeVertices k) ∩
        (deltaTriangulationConeVertices l)).card = 4 := by
    rw [← deltaBoundarySimplexCommonVertexFinset_card]
    simp [deltaBoundarySimplexCommonVertexFinset, hkl,
      deltaBoundarySimplexVertexFinset_card]
  omega

theorem globalBoundarySimplexVertexFinset_mem_facets
    (k : GlobalTriangulationConeIndex) :
    globalBoundarySimplexVertexFinset k ∈
      globalBoundarySimplicialComplex.facets := by
  rw [Geometry.SimplicialComplex.mem_facets]
  constructor
  · exact globalBoundarySimplexVertexFinset_mem_faces k
  · intro t ht hsubset
    obtain ⟨-, l, htl⟩ :=
      (mem_globalBoundarySimplicialComplex_faces t).mp ht
    have hkl : globalBoundarySimplexVertexFinset k ⊆
        globalBoundarySimplexVertexFinset l := hsubset.trans htl
    have heq : globalBoundarySimplexVertexFinset k =
        globalBoundarySimplexVertexFinset l :=
      Finset.eq_of_subset_of_card_le hkl (by
        rw [globalBoundarySimplexVertexFinset_card,
          globalBoundarySimplexVertexFinset_card])
    exact Finset.Subset.antisymm hsubset (by simpa [heq] using htl)

theorem deltaBoundarySimplexVertexFinset_mem_facets
    (k : DeltaTriangulationConeIndex) :
    deltaBoundarySimplexVertexFinset k ∈
      deltaBoundarySimplicialComplex.facets := by
  rw [Geometry.SimplicialComplex.mem_facets]
  constructor
  · exact deltaBoundarySimplexVertexFinset_mem_faces k
  · intro t ht hsubset
    obtain ⟨-, l, htl⟩ :=
      (mem_deltaBoundarySimplicialComplex_faces t).mp ht
    have hkl : deltaBoundarySimplexVertexFinset k ⊆
        deltaBoundarySimplexVertexFinset l := hsubset.trans htl
    have heq : deltaBoundarySimplexVertexFinset k =
        deltaBoundarySimplexVertexFinset l :=
      Finset.eq_of_subset_of_card_le hkl (by
        rw [deltaBoundarySimplexVertexFinset_card,
          deltaBoundarySimplexVertexFinset_card])
    exact Finset.Subset.antisymm hsubset (by simpa [heq] using htl)

theorem globalBoundarySimplicialComplex_facets :
    globalBoundarySimplicialComplex.facets =
      Set.range globalBoundarySimplexVertexFinset := by
  ext s
  constructor
  · intro hs
    have hsface :=
      globalBoundarySimplicialComplex.facets_subset hs
    obtain ⟨-, k, hsk⟩ :=
      (mem_globalBoundarySimplicialComplex_faces s).mp hsface
    exact ⟨k, ((Geometry.SimplicialComplex.mem_facets.mp hs).2
      (globalBoundarySimplexVertexFinset k)
      (globalBoundarySimplexVertexFinset_mem_faces k) hsk).symm⟩
  · rintro ⟨k, rfl⟩
    exact globalBoundarySimplexVertexFinset_mem_facets k

theorem deltaBoundarySimplicialComplex_facets :
    deltaBoundarySimplicialComplex.facets =
      Set.range deltaBoundarySimplexVertexFinset := by
  ext s
  constructor
  · intro hs
    have hsface := deltaBoundarySimplicialComplex.facets_subset hs
    obtain ⟨-, k, hsk⟩ :=
      (mem_deltaBoundarySimplicialComplex_faces s).mp hsface
    exact ⟨k, ((Geometry.SimplicialComplex.mem_facets.mp hs).2
      (deltaBoundarySimplexVertexFinset k)
      (deltaBoundarySimplexVertexFinset_mem_faces k) hsk).symm⟩
  · rintro ⟨k, rfl⟩
    exact deltaBoundarySimplexVertexFinset_mem_facets k

noncomputable def globalBoundarySimplicialFacetFinset :
    Finset (Finset GlobalRealPoint) :=
  Finset.univ.image globalBoundarySimplexVertexFinset

noncomputable def deltaBoundarySimplicialFacetFinset :
    Finset (Finset GlobalRealPoint) :=
  Finset.univ.image deltaBoundarySimplexVertexFinset

theorem globalBoundarySimplicialFacetFinset_coe :
    (globalBoundarySimplicialFacetFinset :
      Set (Finset GlobalRealPoint)) =
      globalBoundarySimplicialComplex.facets := by
  rw [globalBoundarySimplicialComplex_facets]
  ext s
  simp [globalBoundarySimplicialFacetFinset]

theorem deltaBoundarySimplicialFacetFinset_coe :
    (deltaBoundarySimplicialFacetFinset :
      Set (Finset GlobalRealPoint)) =
      deltaBoundarySimplicialComplex.facets := by
  rw [deltaBoundarySimplicialComplex_facets]
  ext s
  simp [deltaBoundarySimplicialFacetFinset]

theorem globalBoundarySimplicialFacetFinset_card :
    globalBoundarySimplicialFacetFinset.card = 11 := by
  rw [globalBoundarySimplicialFacetFinset,
    Finset.card_image_of_injective]
  · decide
  · exact globalBoundarySimplexVertexFinset_injective

theorem deltaBoundarySimplicialFacetFinset_card :
    deltaBoundarySimplicialFacetFinset.card = 9 := by
  rw [deltaBoundarySimplicialFacetFinset,
    Finset.card_image_of_injective]
  · decide
  · exact deltaBoundarySimplexVertexFinset_injective

theorem globalBoundarySimplicialComplex_space :
    globalBoundarySimplicialComplex.space =
      globalBoundaryTriangulationRegion := by
  ext x
  constructor
  · intro hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨-, k, hsk⟩ :=
      (mem_globalBoundarySimplicialComplex_faces s).mp hs
    rw [globalBoundaryTriangulationRegion]
    exact Set.mem_iUnion_of_mem k (by
      simpa [globalBoundarySimplex] using convexHull_mono hsk hxs)
  · intro hx
    rw [globalBoundaryTriangulationRegion] at hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    apply globalBoundarySimplicialComplex.convexHull_subset_space
      (globalBoundarySimplexVertexFinset_mem_faces k)
    simpa [globalBoundarySimplex] using hxk

theorem deltaBoundarySimplicialComplex_space :
    deltaBoundarySimplicialComplex.space =
      deltaBoundaryTriangulationRegion := by
  ext x
  constructor
  · intro hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨-, k, hsk⟩ :=
      (mem_deltaBoundarySimplicialComplex_faces s).mp hs
    rw [deltaBoundaryTriangulationRegion]
    exact Set.mem_iUnion_of_mem k (by
      simpa [deltaBoundarySimplex] using convexHull_mono hsk hxs)
  · intro hx
    rw [deltaBoundaryTriangulationRegion] at hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    apply deltaBoundarySimplicialComplex.convexHull_subset_space
      (deltaBoundarySimplexVertexFinset_mem_faces k)
    simpa [deltaBoundarySimplex] using hxk

structure E11NativeBoundarySimplicialComplexCertificate : Prop where
  globalFaceCharacterization : ∀ s : Finset GlobalRealPoint,
    s ∈ globalBoundarySimplicialComplex.faces ↔
      s.Nonempty ∧ ∃ k : GlobalTriangulationConeIndex,
        s ⊆ globalBoundarySimplexVertexFinset k
  deltaFaceCharacterization : ∀ s : Finset GlobalRealPoint,
    s ∈ deltaBoundarySimplicialComplex.faces ↔
      s.Nonempty ∧ ∃ k : DeltaTriangulationConeIndex,
        s ⊆ deltaBoundarySimplexVertexFinset k
  globalMaximalTetrahedraAreFaces : ∀ k : GlobalTriangulationConeIndex,
    globalBoundarySimplexVertexFinset k ∈
      globalBoundarySimplicialComplex.faces
  deltaMaximalTetrahedraAreFaces : ∀ k : DeltaTriangulationConeIndex,
    deltaBoundarySimplexVertexFinset k ∈
      deltaBoundarySimplicialComplex.faces
  globalFacetsAreExactlyRecordedTetrahedra :
    globalBoundarySimplicialComplex.facets =
      Set.range globalBoundarySimplexVertexFinset
  deltaFacetsAreExactlyRecordedTetrahedra :
    deltaBoundarySimplicialComplex.facets =
      Set.range deltaBoundarySimplexVertexFinset
  globalRecordedTetrahedraDistinct :
    Function.Injective globalBoundarySimplexVertexFinset
  deltaRecordedTetrahedraDistinct :
    Function.Injective deltaBoundarySimplexVertexFinset
  globalFacetCount : globalBoundarySimplicialFacetFinset.card = 11
  deltaFacetCount : deltaBoundarySimplicialFacetFinset.card = 9
  globalSpaceIsBoundary :
    globalBoundarySimplicialComplex.space = polarRealBoundary
  deltaSpaceIsBoundary :
    deltaBoundarySimplicialComplex.space = deltaRealBoundary

theorem e11NativeBoundarySimplicialComplexCertificate :
    E11NativeBoundarySimplicialComplexCertificate where
  globalFaceCharacterization :=
    mem_globalBoundarySimplicialComplex_faces
  deltaFaceCharacterization :=
    mem_deltaBoundarySimplicialComplex_faces
  globalMaximalTetrahedraAreFaces :=
    globalBoundarySimplexVertexFinset_mem_faces
  deltaMaximalTetrahedraAreFaces :=
    deltaBoundarySimplexVertexFinset_mem_faces
  globalFacetsAreExactlyRecordedTetrahedra :=
    globalBoundarySimplicialComplex_facets
  deltaFacetsAreExactlyRecordedTetrahedra :=
    deltaBoundarySimplicialComplex_facets
  globalRecordedTetrahedraDistinct :=
    globalBoundarySimplexVertexFinset_injective
  deltaRecordedTetrahedraDistinct :=
    deltaBoundarySimplexVertexFinset_injective
  globalFacetCount := globalBoundarySimplicialFacetFinset_card
  deltaFacetCount := deltaBoundarySimplicialFacetFinset_card
  globalSpaceIsBoundary := by
    rw [globalBoundarySimplicialComplex_space,
      ← polarRealBoundary_eq_globalBoundaryTriangulationRegion]
  deltaSpaceIsBoundary := by
    rw [deltaBoundarySimplicialComplex_space,
      ← deltaRealBoundary_eq_deltaBoundaryTriangulationRegion]

end

end E11Paper1
