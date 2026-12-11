module

public import E11Paper1.QuadraticUnitFormalSmoothDescent

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (u : Rˣ)

/-- Finite generators upstairs yield finite coefficient generators downstairs.
The proof uses the actual two-term normal form, not an Artin--Tate axiom. -/
theorem quadraticUnitCover_finiteType_descend [Invertible (2 : R)]
    [Algebra.FiniteType K (QuadraticUnitCover u)] : Algebra.FiniteType K R := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType K (QuadraticUnitCover u)).out
  choose a b hab using (fun x : QuadraticUnitCover u => quadraticEquation_exists_linear (u : R) x)
  let t : Finset R := s.image a ∪ s.image b ∪ {(u : R)}
  let D : Subalgebra K R := Algebra.adjoin K (t : Set R)
  have hu : (u : R) ∈ D := Algebra.subset_adjoin (by simp [t])
  have ha (x : QuadraticUnitCover u) (hx : x ∈ s) : a x ∈ D := by
    apply Algebra.subset_adjoin
    simp only [t, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have hb (x : QuadraticUnitCover u) (hx : x ∈ s) : b x ∈ D := by
    apply Algebra.subset_adjoin
    simp only [t, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have linear (x : QuadraticUnitCover u) (hx : x ∈ Algebra.adjoin K (s : Set (QuadraticUnitCover u))) :
      ∃ c d : R, c ∈ D ∧ d ∈ D ∧ x = algebraMap R (QuadraticUnitCover u) c +
        algebraMap R (QuadraticUnitCover u) d * AdjoinRoot.root (quadraticUnitPolynomial u) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨a x, b x, ha x hx, hb x hx, hab x⟩
    | algebraMap r =>
      refine ⟨algebraMap K R r, 0, D.algebraMap_mem r, D.zero_mem, ?_⟩
      simp only [map_zero, zero_mul, add_zero]
      rfl
    | add x y hx hy ihx ihy =>
      obtain ⟨c, d, hc, hd, rfl⟩ := ihx
      obtain ⟨e, f, he, hf, rfl⟩ := ihy
      refine ⟨c + e, d + f, D.add_mem hc he, D.add_mem hd hf, ?_⟩
      simp only [map_add]
      ring
    | mul x y hx hy ihx ihy =>
      obtain ⟨c, d, hc, hd, rfl⟩ := ihx
      obtain ⟨e, f, he, hf, rfl⟩ := ihy
      refine ⟨c * e + d * f * u, c * f + d * e,
        D.add_mem (D.mul_mem hc he) (D.mul_mem (D.mul_mem hd hf) hu),
        D.add_mem (D.mul_mem hc hf) (D.mul_mem hd he), ?_⟩
      simp only [map_add, map_mul]
      linear_combination algebraMap R (QuadraticUnitCover u) d * algebraMap R _ f *
        quadraticUnitCover_root_sq u
  refine ⟨⟨t, le_antisymm le_top ?_⟩⟩
  intro r _
  obtain ⟨c, d, hc, hd, h⟩ := linear (algebraMap R (QuadraticUnitCover u) r) (by rw [hs]; trivial)
  have hz : algebraMap R (QuadraticUnitCover u) (r - c) +
      algebraMap R (QuadraticUnitCover u) (-d) * AdjoinRoot.root (quadraticUnitPolynomial u) = 0 := by
    simp only [map_sub, map_neg]
    linear_combination h
  have he := (quadraticUnitCover_linear_eq_zero u (r - c) (-d) hz).1
  exact (sub_eq_zero.mp he).symm ▸ hc

/-- Smoothness descends along the root cover over a noetherian ground ring
with two invertible. Neither downstairs smoothness nor finite presentation
is supplied as an outcome premise. -/
theorem quadraticUnitCover_smooth_descend [IsNoetherianRing K] [Invertible (2 : K)]
    [Algebra.Smooth K (QuadraticUnitCover u)] : Algebra.Smooth K R := by
  have htwo : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : K)).map (algebraMap K R)
  letI := htwo.invertible
  letI : Algebra.FormallySmooth K R := quadraticUnitCover_formallySmooth_descend u
  letI : Algebra.FiniteType K R := quadraticUnitCover_finiteType_descend u
  letI : Algebra.FinitePresentation K R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

end
end E11Paper1
