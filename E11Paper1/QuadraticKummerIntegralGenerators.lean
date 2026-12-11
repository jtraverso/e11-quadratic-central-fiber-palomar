module

public import E11Paper1.QuadraticKummerGenerators

@[expose] public section

namespace E11Paper1

/-!
# Integral generation of the E11 quadratic character lattice

The reduced generator form below uses `h`, the three vectors
`2(e₀+eᵢ)` for `i=1,2,3`, and `4e₀ = 2(e₀+e₀)`.  These belong to the
generator family stated in the manuscript and already generate every
integral vector having common parity and coordinate sum divisible by four.
-/

def SmoothCharacterLatticeCongruenceZ {r : ℕ} (b : Fin r → ℤ) : Prop :=
  ∀ i j, b i % 2 = b j % 2

def SmoothIntegralGeneratorForm {r : ℕ} (b : Fin r → ℤ) : Prop :=
  ∃ h : ℤ, ∃ c : Fin r → ℤ, ∀ i, b i = h + 2 * c i

/-- For every nonempty smooth chart, common parity is equivalent to integral
generation by the all-one vector and the vectors `2eᵢ`. -/
theorem smooth_character_lattice_congruences_iff_generated
    {r : ℕ} (k : Fin r) (b : Fin r → ℤ) :
    SmoothCharacterLatticeCongruenceZ b ↔ SmoothIntegralGeneratorForm b := by
  constructor
  · intro h
    refine ⟨b k % 2, fun i => b i / 2, ?_⟩
    intro i
    have hi := h i k
    change b i = b k % 2 + 2 * (b i / 2)
    omega
  · rintro ⟨h, c, hc⟩
    intro i j
    rw [hc i, hc j]
    omega

def e11IntegerCoordinateSum (b : Fin 4 → ℤ) : ℤ :=
  b 0 + b 1 + b 2 + b 3

def E11CharacterLatticeCongruenceZ (b : Fin 4 → ℤ) : Prop :=
  e11IntegerCoordinateSum b % 4 = 0 ∧
    ∀ i, b i % 2 = b 0 % 2

/-- Explicit coordinates for the span of `h`, `2(e₀+e₁)`,
`2(e₀+e₂)`, `2(e₀+e₃)`, and `4e₀`. -/
def E11ReducedIntegralGeneratorForm (b : Fin 4 → ℤ) : Prop :=
  ∃ h c₁ c₂ c₃ d : ℤ,
    b 0 = h + 2 * c₁ + 2 * c₂ + 2 * c₃ + 4 * d ∧
    b 1 = h + 2 * c₁ ∧
    b 2 = h + 2 * c₂ ∧
    b 3 = h + 2 * c₃

theorem e11_reduced_generator_form_implies_congruences
    (b : Fin 4 → ℤ) (h : E11ReducedIntegralGeneratorForm b) :
    E11CharacterLatticeCongruenceZ b := by
  rcases h with ⟨h, c₁, c₂, c₃, d, h0, h1, h2, h3⟩
  unfold E11CharacterLatticeCongruenceZ e11IntegerCoordinateSum
  constructor
  · omega
  · intro i
    fin_cases i
    · rfl
    · change b 1 % 2 = b 0 % 2
      rw [h1, h0]
      omega
    · change b 2 % 2 = b 0 % 2
      rw [h2, h0]
      omega
    · change b 3 % 2 = b 0 % 2
      rw [h3, h0]
      omega

theorem e11_congruences_imply_reduced_generator_form
    (b : Fin 4 → ℤ) (h : E11CharacterLatticeCongruenceZ b) :
    E11ReducedIntegralGeneratorForm b := by
  let parity : ℤ := b 0 % 2
  let a₀ : ℤ := b 0 / 2
  let a₁ : ℤ := b 1 / 2
  let a₂ : ℤ := b 2 / 2
  let a₃ : ℤ := b 3 / 2
  have hb0 : b 0 = parity + 2 * a₀ := by
    dsimp [parity, a₀]
    omega
  have hb1 : b 1 = parity + 2 * a₁ := by
    have hp := h.2 1
    dsimp [parity, a₁]
    omega
  have hb2 : b 2 = parity + 2 * a₂ := by
    have hp := h.2 2
    dsimp [parity, a₂]
    omega
  have hb3 : b 3 = parity + 2 * a₃ := by
    have hp := h.2 3
    dsimp [parity, a₃]
    omega
  have ha : (a₀ + a₁ + a₂ + a₃) % 2 = 0 := by
    have hsum := h.1
    rw [e11IntegerCoordinateSum] at hsum
    omega
  let d : ℤ := (a₀ - a₁ - a₂ - a₃) / 2
  have hd : a₀ - a₁ - a₂ - a₃ = 2 * d := by
    dsimp [d]
    omega
  refine ⟨parity, a₁, a₂, a₃, d, ?_⟩
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

theorem e11_character_lattice_congruences_iff_generated
    (b : Fin 4 → ℤ) :
    E11CharacterLatticeCongruenceZ b ↔
      E11ReducedIntegralGeneratorForm b := by
  constructor
  · exact e11_congruences_imply_reduced_generator_form b
  · exact e11_reduced_generator_form_implies_congruences b

end E11Paper1
