module

public import E11Paper1.OriginalPencilFacePencilOpen

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/-! # Face pencil rings of the ORIGINAL charts and their restriction maps

For an original chart `i` and any set `S` of rays of the original cone `i`, the
face pencil ring is the existing ring `OriginalPencilRayFacePencilAlgebra i S`,
i.e. the original pencil polynomial of chart `i` restricted to the actual dual
monoid of `S`.  For `T ⊆ S` and any two charts `i, j` containing the rays of `T`
(resp. `S`), the coefficient restriction `ℂ[S^∨] → ℂ[T^∨]` descends to a ring
map between the face pencil rings of chart `j` along `S` and chart `i` along `T`:
the two pencil polynomials differ by the Cartier transition unit
`χ^{m_i - m_j}`, which is an actual unit in `ℂ[T^∨]`.  These maps are functorial,
and this is the only input to the gluing cocycle. -/

/-- The ray set of the original cone `i`. -/
abbrev originalPencilRays (i : Fin 11) : Finset GlobalVertex :=
  globalConeVertices (originalPencilCone i)

theorem originalPencilRayDualMonoid_anti {S T : Finset GlobalVertex} (h : T ⊆ S) :
    originalPencilRayDualMonoid S ≤ originalPencilRayDualMonoid T :=
  fun _ hm v hv => hm v (h hv)

/-- Coefficient restriction between ray-dual monoid algebras. -/
def originalPencilFaceCoeffRestrict {S T : Finset GlobalVertex} (h : T ⊆ S) :
    AddMonoidAlgebra ℂ (originalPencilRayDualMonoid S) →+*
      AddMonoidAlgebra ℂ (originalPencilRayDualMonoid T) :=
  AddMonoidAlgebra.mapDomainRingHom ℂ
    (AddSubmonoid.inclusion (originalPencilRayDualMonoid_anti h))

theorem originalPencilFaceCoeffRestrict_single {S T : Finset GlobalVertex} (h : T ⊆ S)
    (m : originalPencilRayDualMonoid S) (c : ℂ) :
    originalPencilFaceCoeffRestrict h (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single ⟨m.val, originalPencilRayDualMonoid_anti h m.property⟩ c := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem originalPencilFaceCoeffRestrict_comp {S T U : Finset GlobalVertex}
    (h₁ : T ⊆ S) (h₂ : U ⊆ T) :
    (originalPencilFaceCoeffRestrict h₂).comp (originalPencilFaceCoeffRestrict h₁) =
      originalPencilFaceCoeffRestrict (h₂.trans h₁) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilFaceCoeffRestrict_single]
  · intro m
    simp only [RingHom.comp_apply, originalPencilFaceCoeffRestrict_single]

theorem originalPencilFaceCoeffRestrict_refl (S : Finset GlobalVertex) :
    originalPencilFaceCoeffRestrict (Finset.Subset.refl S) = RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.id_apply, originalPencilFaceCoeffRestrict_single]
  · intro m
    simp only [RingHom.id_apply, originalPencilFaceCoeffRestrict_single]

theorem originalPencilFaceCoeffRestrict_comp_ray (i : Fin 11) {S T : Finset GlobalVertex}
    (h : T ⊆ S) (hS : S ⊆ originalPencilRays i) (hT : T ⊆ originalPencilRays i) :
    (originalPencilFaceCoeffRestrict h).comp (originalPencilRayFaceRestriction i S hS) =
      originalPencilRayFaceRestriction i T hT := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilRayFaceRestriction_single,
      originalPencilFaceCoeffRestrict_single]
    rfl
  · intro m
    simp only [RingHom.comp_apply, originalPencilRayFaceRestriction_single,
      originalPencilFaceCoeffRestrict_single]
    rfl

/-! ## Cartier transition units on an arbitrary common face -/

/-- The Cartier exponent `m_i - m_j` on any face contained in both cones. -/
def originalPencilFaceUnitExponent (i j : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) (hj : T ⊆ originalPencilRays j) :
    originalPencilRayDualMonoid T :=
  ⟨originalPencilCartierShift i - originalPencilCartierShift j, by
    intro v hv
    rw [map_sub, originalPencilCartierShift_on_ray i v (hi hv),
      originalPencilCartierShift_on_ray j v (hj hv)]
    norm_num⟩

theorem originalPencilFaceTransition_central (i j : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) (hj : T ⊆ originalPencilRays j) :
    originalPencilRayFaceRestriction i T hi (originalPencilCentralSection i) =
      AddMonoidAlgebra.single (originalPencilFaceUnitExponent i j T hi hj) 1 *
        originalPencilRayFaceRestriction j T hj (originalPencilCentralSection j) := by
  simp only [originalPencilCentralSection, originalPencilRayFaceRestriction_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  change originalPencilCartierShift i =
    (originalPencilCartierShift i - originalPencilCartierShift j) + originalPencilCartierShift j
  exact (sub_add_cancel _ _).symm

theorem originalPencilFaceTransition_sparse (i j : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) (hj : T ⊆ originalPencilRays j) :
    originalPencilRayFaceRestriction i T hi (originalPencilSparseSection i) =
      AddMonoidAlgebra.single (originalPencilFaceUnitExponent i j T hi hj) 1 *
        originalPencilRayFaceRestriction j T hj (originalPencilSparseSection j) := by
  rw [originalPencilSparseSection, originalPencilSparseSection, map_sum, map_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [originalPencilRayFaceRestriction_single, AddMonoidAlgebra.single_mul_single,
    mul_one]
  congr 1
  apply Subtype.ext
  change deltaVertexCoord v + originalPencilCartierShift i =
    (originalPencilCartierShift i - originalPencilCartierShift j) +
      (deltaVertexCoord v + originalPencilCartierShift j)
  abel

/-- The original pencil polynomial of chart `i` restricted to the face `T`. -/
abbrev originalPencilFacePolynomial (i : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) :
    Polynomial (AddMonoidAlgebra ℂ (originalPencilRayDualMonoid T)) :=
  (rawAffinePencilPolynomial (originalPencilCentralSection i)
    (originalPencilSparseSection i)).map (originalPencilRayFaceRestriction i T hi)

theorem originalPencilFacePolynomial_transition (i j : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) (hj : T ⊆ originalPencilRays j) :
    originalPencilFacePolynomial i T hi =
      C (AddMonoidAlgebra.single (originalPencilFaceUnitExponent i j T hi hj) 1) *
        originalPencilFacePolynomial j T hj := by
  unfold originalPencilFacePolynomial rawAffinePencilPolynomial
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [originalPencilFaceTransition_central i j T hi hj,
    originalPencilFaceTransition_sparse i j T hi hj]
  simp only [map_mul]
  ring

theorem originalPencilFacePolynomial_mem_span (i j : Fin 11) (T : Finset GlobalVertex)
    (hi : T ⊆ originalPencilRays i) (hj : T ⊆ originalPencilRays j) :
    originalPencilFacePolynomial j T hj ∈ Ideal.span {originalPencilFacePolynomial i T hi} := by
  rw [originalPencilFacePolynomial_transition j i T hj hi, Ideal.mem_span_singleton]
  exact Dvd.intro_left _ rfl

/-! ## Restriction maps between face pencil rings -/

/-- The face pencil ring of chart `i` along the ray set `S`. -/
abbrev OriginalPencilFaceRing (i : Fin 11) (S : Finset GlobalVertex)
    (hS : S ⊆ originalPencilRays i) :=
  OriginalPencilRayFacePencilAlgebra i S hS

/-- Restriction from the face pencil ring of chart `j` along `S` to the face pencil
ring of chart `i` along `T ⊆ S`. -/
def originalPencilFaceRingMap (i j : Fin 11) (S T : Finset GlobalVertex) (hTS : T ⊆ S)
    (hi : T ⊆ originalPencilRays i) (hj : S ⊆ originalPencilRays j) :
    OriginalPencilFaceRing j S hj →+* OriginalPencilFaceRing i T hi :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (originalPencilFaceCoeffRestrict hTS)))
    (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      apply Ideal.mul_mem_left
      change (originalPencilFacePolynomial j S hj).map (originalPencilFaceCoeffRestrict hTS) ∈ _
      rw [Polynomial.map_map, originalPencilFaceCoeffRestrict_comp_ray j hTS hj (hTS.trans hj)]
      exact originalPencilFacePolynomial_mem_span i j T hi (hTS.trans hj))

theorem originalPencilFaceRingMap_mk (i j : Fin 11) (S T : Finset GlobalVertex)
    (hTS : T ⊆ S) (hi : T ⊆ originalPencilRays i) (hj : S ⊆ originalPencilRays j)
    (f : Polynomial (AddMonoidAlgebra ℂ (originalPencilRayDualMonoid S))) :
    originalPencilFaceRingMap i j S T hTS hi hj (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilFaceCoeffRestrict hTS)) :=
  Ideal.Quotient.lift_mk _ _ _

theorem originalPencilFaceRingMap_comp (i j k : Fin 11) (S T U : Finset GlobalVertex)
    (h₁ : T ⊆ S) (h₂ : U ⊆ T) (hi : U ⊆ originalPencilRays i)
    (hj : T ⊆ originalPencilRays j) (hk : S ⊆ originalPencilRays k) :
    (originalPencilFaceRingMap i j T U h₂ hi hj).comp
        (originalPencilFaceRingMap j k S T h₁ hj hk) =
      originalPencilFaceRingMap i k S U (h₂.trans h₁) hi hk := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply, originalPencilFaceRingMap_mk, Polynomial.map_map,
    originalPencilFaceCoeffRestrict_comp]

theorem originalPencilFaceRingMap_refl (i : Fin 11) (S : Finset GlobalVertex)
    (hi : S ⊆ originalPencilRays i) :
    originalPencilFaceRingMap i i S S (Finset.Subset.refl S) hi hi = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply, originalPencilFaceRingMap_mk,
    originalPencilFaceCoeffRestrict_refl, Polynomial.map_id, RingHom.id_apply]

theorem originalPencilFaceRingMap_pencil (i j : Fin 11) (S T : Finset GlobalVertex)
    (hTS : T ⊆ S) (hi : T ⊆ originalPencilRays i) (hj : S ⊆ originalPencilRays j)
    (f : Polynomial (OriginalPencilConeAlgebra j)) :
    originalPencilFaceRingMap i j S T hTS hi hj
        (originalPencilRayFacePencilHom j S hj (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk _ (f.map (originalPencilRayFaceRestriction j T (hTS.trans hj))) := by
  rw [originalPencilRayFacePencilHom_mk, originalPencilFaceRingMap_mk, Polynomial.map_map,
    originalPencilFaceCoeffRestrict_comp_ray j hTS hj (hTS.trans hj)]

theorem originalPencilFaceRingMap_comp_pencil_self (i : Fin 11) (S T : Finset GlobalVertex)
    (hTS : T ⊆ S) (hT : T ⊆ originalPencilRays i) (hS : S ⊆ originalPencilRays i) :
    (originalPencilFaceRingMap i i S T hTS hT hS).comp (originalPencilRayFacePencilHom i S hS) =
      originalPencilRayFacePencilHom i T hT := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun f => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    originalPencilFaceRingMap_pencil, originalPencilRayFacePencilHom_mk]

/-! ## Spectra -/

theorem originalPencil_spec_map_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (a : B →+* D) (b : A →+* B) :
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom b) =
      Spec.map (CommRingCat.ofHom (a.comp b)) := by
  rw [← Spec.map_comp]
  rfl

/-- The face pencil open of chart `i` along `S`. -/
abbrev OriginalPencilFaceScheme (i : Fin 11) (S : Finset GlobalVertex)
    (hS : S ⊆ originalPencilRays i) :=
  Spec (CommRingCat.of (OriginalPencilFaceRing i S hS))

/-- Spectrum of a restriction map. -/
abbrev originalPencilFaceSchemeMap (i j : Fin 11) (S T : Finset GlobalVertex) (hTS : T ⊆ S)
    (hi : T ⊆ originalPencilRays i) (hj : S ⊆ originalPencilRays j) :
    OriginalPencilFaceScheme i T hi ⟶ OriginalPencilFaceScheme j S hj :=
  Spec.map (CommRingCat.ofHom (originalPencilFaceRingMap i j S T hTS hi hj))

@[reassoc]
theorem originalPencilFaceSchemeMap_comp (i j k : Fin 11) (S T U : Finset GlobalVertex)
    (h₁ : T ⊆ S) (h₂ : U ⊆ T) (hi : U ⊆ originalPencilRays i)
    (hj : T ⊆ originalPencilRays j) (hk : S ⊆ originalPencilRays k) :
    originalPencilFaceSchemeMap i j T U h₂ hi hj ≫ originalPencilFaceSchemeMap j k S T h₁ hj hk =
      originalPencilFaceSchemeMap i k S U (h₂.trans h₁) hi hk := by
  rw [originalPencil_spec_map_comp, originalPencilFaceRingMap_comp]

theorem originalPencilFaceSchemeMap_refl (i : Fin 11) (S : Finset GlobalVertex)
    (hi : S ⊆ originalPencilRays i) :
    originalPencilFaceSchemeMap i i S S (Finset.Subset.refl S) hi hi = 𝟙 _ := by
  unfold originalPencilFaceSchemeMap
  rw [originalPencilFaceRingMap_refl]
  exact Spec.map_id _

/-- Isomorphism between face pencil opens of two charts along equal ray sets. -/
def originalPencilFaceSchemeIso (i j : Fin 11) (S T : Finset GlobalVertex)
    (hST : S ⊆ T) (hTS : T ⊆ S)
    (hi : T ⊆ originalPencilRays i) (hj : S ⊆ originalPencilRays j) :
    OriginalPencilFaceScheme i T hi ≅ OriginalPencilFaceScheme j S hj where
  hom := originalPencilFaceSchemeMap i j S T hTS hi hj
  inv := originalPencilFaceSchemeMap j i T S hST hj hi
  hom_inv_id := by
    rw [originalPencilFaceSchemeMap_comp, originalPencilFaceSchemeMap_refl]
  inv_hom_id := by
    rw [originalPencilFaceSchemeMap_comp, originalPencilFaceSchemeMap_refl]

end
end E11Paper1
