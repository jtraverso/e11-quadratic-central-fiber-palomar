module

public import E11Paper1.OriginalPencilBZeroTransversality
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E11Paper1
noncomputable section
open MvPolynomial

/-! Cofactors obtained with Certo 0.26, checked again by Lean.
These are incidence identities, NOT an identification with a blowup or its strict transform. -/

theorem bZeroCertificateInverse {R : Type*} [CommRing R] (z : R)
    (h0 : z^4 + 1 = 0) : (-1 : R) * z^4 + (-1 : R) = 0 := by
  linear_combination (-1 : R) * h0

theorem bZeroCertificateX0 {R : Type*} [CommRing R] (x0 x1 x2 x3 t h : R)
    (h0 : x0^4 * x1^4 * x2^4 + x0^4 * x3^4 + (-1 : R) * x0 * h +
      x1^4 + x2^4 + x3^2 + 1 = 0)
    (h1 : x1 * x2 * x3 + t * h = 0) :
    x0^4 * x1^4 * x2^4 * t + x0^4 * x3^4 * t + x0*x1*x2*x3 +
      x1^4*t + x2^4*t + x3^2*t + t = 0 := by
  linear_combination t * h0 + x0 * h1

theorem bZeroCertificateB {R : Type*} [CommRing R] (x0 x1 x2 x3 t h : R)
    (h0 : (-1 : R)*x0^4*x1^4*x2^4*h + (-1 : R)*x0^4*x3^4*h + x0 +
      (-1 : R)*x1^4*h + (-1 : R)*x2^4*h + (-1 : R)*x3^2*h + (-1 : R)*h = 0)
    (h1 : x1*x2*x3*h + t = 0) :
    x0^4*x1^4*x2^4*t + x0^4*x3^4*t + x0*x1*x2*x3 +
      x1^4*t + x2^4*t + x3^2*t + t = 0 := by
  linear_combination (x1*x2*x3) * h0 +
    (x0^4*x1^4*x2^4 + x0^4*x3^4 + x1^4 + x2^4 + x3^2 + 1) * h1

theorem bZeroRoot_explicit_jacobian_inverse :
    (4 * bZeroRoot^3) * (-bZeroRoot / 4) = 1 := by
  have h0 : bZeroRoot^4 + 1 = 0 := by rw [bZeroRoot_pow_four]; ring
  have hc := bZeroCertificateInverse bZeroRoot h0
  calc
    (4 * bZeroRoot^3) * (-bZeroRoot / 4) = (-1 : ℂ)*bZeroRoot^4 := by ring
    _ = 1 := by linear_combination hc

/-- The SAME original sparse section evaluated in any complex algebra. -/
def bZeroIncidenceSparse {R : Type*} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) : R :=
  eval₂ (algebraMap ℂ R) x (originalPencilSmoothSparsePolynomial 0)

theorem bZeroIncidenceSparse_explicit {R : Type*} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) :
    bZeroIncidenceSparse x = x 3^2 + x 0^4*x 1^4*x 2^4 + x 1^4 + 1 +
      x 2^4 + x 0^4*x 3^4 := by
  rw [bZeroIncidenceSparse, originalPencilBZero_sparse_explicit]
  simp

theorem bZeroX0Incidence_equation {R : Type*} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t h : R)
    (h0 : bZeroIncidenceSparse x - x 0*h = 0)
    (h1 : x 1*x 2*x 3 + t*h = 0) :
    x 0*x 1*x 2*x 3 + t*bZeroIncidenceSparse x = 0 := by
  rw [bZeroIncidenceSparse_explicit] at h0 ⊢
  have hc := bZeroCertificateX0 (x 0) (x 1) (x 2) (x 3) t h
    (by linear_combination h0) h1
  linear_combination hc

theorem bZeroBIncidence_equation {R : Type*} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t h : R)
    (h0 : x 0 - bZeroIncidenceSparse x*h = 0)
    (h1 : h*x 1*x 2*x 3 + t = 0) :
    x 0*x 1*x 2*x 3 + t*bZeroIncidenceSparse x = 0 := by
  rw [bZeroIncidenceSparse_explicit] at h0 ⊢
  have hc := bZeroCertificateB (x 0) (x 1) (x 2) (x 3) t h
    (by linear_combination h0) (by linear_combination h1)
  linear_combination hc


/-- Universal map to a complex algebra satisfying the LITERAL original equation. -/
def bZeroIncidencePencilHom {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R)
    (heq : x 0*x 1*x 2*x 3 + t*bZeroIncidenceSparse x = 0) :
    OriginalPencilSmoothChartAlgebra 0 →+* R :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (algebraMap ℂ R) x) t) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      have hf : Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap ℂ R) x) t
          (rawAffinePencilPolynomial (∏ k : Fin 4, MvPolynomial.X k)
            (originalPencilSmoothSparsePolynomial 0)) = 0 := by
        have heq' := heq
        rw [mul_comm t (bZeroIncidenceSparse x)] at heq'
        simpa [rawAffinePencilPolynomial, Fin.prod_univ_four, bZeroIncidenceSparse] using heq'
      rw [hf, mul_zero])

/-- Both incidence presentations give actual ring maps from the original pencil. -/
def bZeroX0IncidencePencilHom {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t h : R)
    (h0 : bZeroIncidenceSparse x - x 0*h = 0)
    (h1 : x 1*x 2*x 3 + t*h = 0) :
    OriginalPencilSmoothChartAlgebra 0 →+* R :=
  bZeroIncidencePencilHom x t (bZeroX0Incidence_equation x t h h0 h1)

def bZeroBIncidencePencilHom {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t h : R)
    (h0 : x 0 - bZeroIncidenceSparse x*h = 0)
    (h1 : h*x 1*x 2*x 3 + t = 0) :
    OriginalPencilSmoothChartAlgebra 0 →+* R :=
  bZeroIncidencePencilHom x t (bZeroBIncidence_equation x t h h0 h1)

theorem bZeroIncidencePencilHom_parameter {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R)
    (heq : x 0*x 1*x 2*x 3 + t*bZeroIncidenceSparse x = 0) :
    bZeroIncidencePencilHom x t heq (Ideal.Quotient.mk _ Polynomial.X) = t := by
  simp [bZeroIncidencePencilHom]

theorem bZeroIncidencePencilHom_coefficient {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin 4 → R) (t : R)
    (heq : x 0*x 1*x 2*x 3 + t*bZeroIncidenceSparse x = 0)
    (f : MvPolynomial (Fin 4) ℂ) :
    bZeroIncidencePencilHom x t heq (Ideal.Quotient.mk _ (Polynomial.C f)) =
      MvPolynomial.eval₂ (algebraMap ℂ R) x f := by
  simp [bZeroIncidencePencilHom]

end
end E11Paper1

