module

public import E11Paper1.SmoothPatternGlueData

@[expose] public section

namespace E11Paper1

noncomputable section

open MvPolynomial

/-!
# Coordinate-product ray generators and the actual smooth transitions

For a smooth cell `c` and a ray `r`, the intrinsic generator is the product
of the coordinates labelled by `r`. For an injective cell it is the actual
coordinate equation if `r` occurs and `1` otherwise. The actual common-face
transition of the fixed glue data carries the principal ideal of `r` on one
overlap exactly to the principal ideal of `r` on the other overlap.
-/

/-- Every cell of every certified pattern has four distinct rays. -/
theorem smoothDistinctPatternCellLists_injective :
    smoothDistinctPatternCellLists.Forall
      (fun P => P.Forall (fun c => ∀ a b : Fin 4, c a = c b → a = b)) := by
  decide

theorem smoothDistinctPattern_cell_injective {P : List SmoothCell}
    (hP : P ∈ smoothDistinctPatternCellLists) (i : Fin P.length) :
    Function.Injective (P.get i) := by
  have h := List.forall_iff_forall_mem.mp smoothDistinctPatternCellLists_injective P hP
  have h' := List.forall_iff_forall_mem.mp h (P.get i) (List.get_mem P i)
  exact fun a b hab => h' a b hab

/-- The intrinsic generator of ray `r` on the polynomial chart of cell `c`:
the product of the coordinates labelled by `r`. -/
abbrev smoothCellRayGenerator (R : Type) [CommRing R] (c : SmoothCell) (r : SmoothRay) :
    MvPolynomial (Fin 4) R :=
  ∏ l ∈ Finset.univ.filter (fun l => c l = r), MvPolynomial.X l

section Generators

variable {R : Type} [CommRing R]

theorem smoothCellRayGen_eq_X {c : SmoothCell} (hc : Function.Injective c)
    {k : Fin 4} {r : SmoothRay} (h : c k = r) :
    smoothCellRayGenerator R c r = X k := by
  have hf : Finset.univ.filter (fun l => c l = r) = {k} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      exact hc (hl.trans h.symm)
    · rintro rfl
      exact h
  rw [smoothCellRayGenerator, hf, Finset.prod_singleton]

theorem smoothCellRayGen_eq_one {c : SmoothCell} {r : SmoothRay} (h : ∀ k, c k ≠ r) :
    smoothCellRayGenerator R c r = 1 := by
  rw [smoothCellRayGenerator, Finset.filter_false_of_mem (fun l _ => h l), Finset.prod_empty]

/-- The product of all ray generators is the full coordinate product. -/
theorem smoothCellRayGen_prod (c : SmoothCell) :
    ∏ r : SmoothRay, smoothCellRayGenerator R c r = ∏ k : Fin 4, X k := by
  rw [Finset.prod_fiberwise]

/-- A coordinate outside a face is a unit on the face localization. -/
theorem faceLocalization_X_isUnit (face : Finset (Fin 4)) {k : Fin 4} (hk : k ∉ face) :
    IsUnit (algebraMap (MvPolynomial (Fin 4) R)
      (Localization.Away (faceComplementPolynomial R face)) (X k)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (faceComplementPolynomial R face)
    (S := Localization.Away (faceComplementPolynomial R face))
  have hk' : k ∈ faceᶜ := Finset.mem_compl.mpr hk
  have he : faceComplementPolynomial R face = X k * ∏ l ∈ faceᶜ.erase k, X l := by
    rw [faceComplementPolynomial, ← Finset.mul_prod_erase _ _ hk']
  have hu' : IsUnit (algebraMap (MvPolynomial (Fin 4) R)
      (Localization.Away (faceComplementPolynomial R face))
        (X k * ∏ l ∈ faceᶜ.erase k, X l)) := by
    rw [← he]; exact hu
  rw [map_mul] at hu'
  exact isUnit_of_mul_isUnit_left hu'

end Generators

section Transition

variable (R : Type) [CommRing R]

theorem smoothRayPairing_sub (r : SmoothRay) (m n : Fin 4 → ℤ) :
    smoothRayPairing r (m - n) = smoothRayPairing r m - smoothRayPairing r n := by
  simp [smoothRayPairing, mul_sub, Finset.sum_sub_distrib]

theorem smoothRayPairing_pairingEquiv_symm (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (v : Fin 4 → ℤ) (k : Fin 4) :
    smoothRayPairing (c k) ((smoothCellPairingEquiv c hc).symm v) = v k := by
  rw [← smoothCellPairingEquiv_apply c hc, AddEquiv.apply_symm_apply]

theorem smoothCellFaceLocalizationEquiv_X (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4)) (k : Fin 4) :
    smoothCellFaceLocalizationEquiv R c hc face
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R face)) (X k)) =
      AddMonoidAlgebra.single
        ((smoothCellFaceDualSemigroupEquiv c hc face).symm
          (faceIntegralOrthantGenerator face k)) 1 := by
  have h := RingHom.congr_fun (smoothCellFaceLocalizationEquiv_comp_polynomial R c hc face)
    (X k)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h, polynomialToFaceIntegralOrthantAlgebra_X]
  exact AddMonoidAlgebra.mapDomain_single

theorem smoothCellFaceDualSemigroupEquiv_symm_val (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (face : Finset (Fin 4))
    (z : faceIntegralOrthant face) :
    ((smoothCellFaceDualSemigroupEquiv c hc face).symm z).1 =
      (smoothCellPairingEquiv c hc).symm z.1 := rfl

/-- The actual common-face transition carries the coordinate of a shared ray
to the coordinate of the same ray in the other chart, up to a unit. -/
theorem smoothCellCommonFaceTransition_X (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (d : SmoothCell)
    (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (hci : Function.Injective c) (hdi : Function.Injective d)
    {k l : Fin 4} (hkl : c k = d l) :
    ∃ u, IsUnit u ∧ smoothCellCommonFaceTransition R c hc d hd
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace c d)))
            (X k)) =
      algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace d c)))
            (X l) * u := by
  classical
  set fc := smoothCellCommonRayFace c d
  set fd := smoothCellCommonRayFace d c
  set D := smoothCellCommonFaceDualEquiv c d
  set a := (smoothCellFaceDualSemigroupEquiv c hc fc).symm (faceIntegralOrthantGenerator fc k)
  set b := (smoothCellFaceDualSemigroupEquiv d hd fd).symm (faceIntegralOrthantGenerator fd l)
  have hval : ∀ l' ∈ fd, smoothRayPairing (d l') ((D a).1 - b.1) = 0 := by
    intro l' hl'
    have hmem := (Finset.mem_filter.mp hl').2
    obtain ⟨k'', _, hk''⟩ := Finset.mem_image.mp hmem
    rw [smoothRayPairing_sub]
    have h1 : smoothRayPairing (d l') (D a).1 = (Pi.single k (1 : ℤ) : Fin 4 → ℤ) k'' := by
      rw [← hk'']
      exact smoothRayPairing_pairingEquiv_symm c hc _ k''
    have h2 : smoothRayPairing (d l') b.1 = (Pi.single l (1 : ℤ) : Fin 4 → ℤ) l' :=
      smoothRayPairing_pairingEquiv_symm d hd _ l'
    rw [h1, h2]
    by_cases hk : k'' = k
    · subst hk
      have hl : l' = l := hdi (hk''.symm.trans hkl)
      subst hl
      simp
    · have hl : l' ≠ l := by
        rintro rfl
        exact hk (hci (hk''.trans hkl.symm))
      simp [hk, hl]
  have hn : (D a).1 - b.1 ∈ smoothCellFaceDualSemigroup d fd :=
    (mem_smoothCellFaceDualSemigroup_iff d fd _).mpr fun l' hl' => (hval l' hl').ge
  have hnn : b.1 - (D a).1 ∈ smoothCellFaceDualSemigroup d fd := by
    rw [mem_smoothCellFaceDualSemigroup_iff]
    intro l' hl'
    have := hval l' hl'
    rw [smoothRayPairing_sub] at this ⊢
    omega
  let n : smoothCellFaceDualSemigroup d fd := ⟨_, hn⟩
  let nn : smoothCellFaceDualSemigroup d fd := ⟨_, hnn⟩
  have hDa : D a = b + n := Subtype.ext (by simp [n])
  have hnsum : n + nn = 0 := Subtype.ext (by simp [n, nn])
  have hunit : IsUnit (AddMonoidAlgebra.single n (1 : R)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single nn 1) ?_
    rw [AddMonoidAlgebra.single_mul_single, hnsum, mul_one]
    rfl
  set Ed := smoothCellFaceLocalizationEquiv R d hd fd
  refine ⟨Ed.symm (AddMonoidAlgebra.single n 1), hunit.map Ed.symm, ?_⟩
  change Ed.symm (AddMonoidAlgebra.mapDomainRingEquiv R D
    (smoothCellFaceLocalizationEquiv R c hc fc _)) = _
  rw [smoothCellFaceLocalizationEquiv_X]
  have hmd : AddMonoidAlgebra.mapDomainRingEquiv R D (AddMonoidAlgebra.single a (1 : R)) =
      AddMonoidAlgebra.single (D a) 1 := by
    exact AddMonoidAlgebra.mapDomainRingEquiv_single _ _ _
  rw [hmd, hDa, ← one_mul (1 : R), ← AddMonoidAlgebra.single_mul_single, map_mul]
  rw [mul_one]
  congr 1
  rw [RingEquiv.symm_apply_eq]
  exact (smoothCellFaceLocalizationEquiv_X R d hd fd l).symm

/-- Ideal form: the actual transition carries the principal ideal of ray `r`
on the overlap of chart `c` to the principal ideal of `r` on the overlap of `d`. -/
theorem smoothCellCommonFaceTransition_rayIdeal (c : SmoothCell)
    (hc : IsUnit (smoothRelativeCellMatrix c).det) (d : SmoothCell)
    (hd : IsUnit (smoothRelativeCellMatrix d).det)
    (hci : Function.Injective c) (hdi : Function.Injective d) (r : SmoothRay) :
    Ideal.map (smoothCellCommonFaceTransition R c hc d hd)
        (Ideal.span {(algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace c d)))
            (smoothCellRayGenerator R c r))}) =
      Ideal.span {(algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R (smoothCellCommonRayFace d c)))
            (smoothCellRayGenerator R d r))} := by
  classical
  by_cases hk : ∃ k, c k = r
  · obtain ⟨k, hk⟩ := hk
    rw [smoothCellRayGen_eq_X hci hk]
    by_cases hl : ∃ l, d l = r
    · obtain ⟨l, hl⟩ := hl
      rw [smoothCellRayGen_eq_X hdi hl, Ideal.map_span, Set.image_singleton]
      obtain ⟨u, hu, he⟩ := smoothCellCommonFaceTransition_X R c hc d hd hci hdi
        (hk.trans hl.symm)
      rw [he]
      exact Ideal.span_singleton_mul_right_unit hu _
    · push_neg at hl
      rw [smoothCellRayGen_eq_one hl, map_one, Ideal.span_singleton_one]
      have hkf : k ∉ smoothCellCommonRayFace c d := by
        intro hkf
        obtain ⟨l, _, hl'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hkf).2
        exact hl l (hl'.trans hk)
      rw [Ideal.span_singleton_eq_top.mpr (faceLocalization_X_isUnit _ hkf), Ideal.map_top]
  · push_neg at hk
    rw [smoothCellRayGen_eq_one hk, map_one, Ideal.span_singleton_one, Ideal.map_top]
    by_cases hl : ∃ l, d l = r
    · obtain ⟨l, hl⟩ := hl
      rw [smoothCellRayGen_eq_X hdi hl]
      have hlf : l ∉ smoothCellCommonRayFace d c := by
        intro hlf
        obtain ⟨k, _, hk'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hlf).2
        exact hk k (hk'.trans hl)
      rw [Ideal.span_singleton_eq_top.mpr (faceLocalization_X_isUnit _ hlf)]
    · push_neg at hl
      rw [smoothCellRayGen_eq_one hl, map_one, Ideal.span_singleton_one]

end Transition

end

end E11Paper1
