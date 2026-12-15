import P.ValuationExtensionCondition_M44674

noncomputable section
namespace w_arith.PlaneOctic_1
open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom

section DifferentialExactness
variable {R : Type} [CommRing R]

def theta_quartic_addition_formula (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def four_term_expression (u : Fin 4 → R) : R := theta_quartic_addition_formula ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def conjugate_dual_list_criterion (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def admissible_quadruple (u : Fin 4 → R) : Prop := ∃ j, four_term_expression (u ∘ conjugate_dual_list_criterion j) = 0

variable (R) in
def cubic_coeff_nonneg : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def exists_bounded_integral_realization (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end DifferentialExactness

def matrix_row_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ four_term_expression u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ cubic_coeff_nonneg K, u = c • exists_bounded_integral_realization P

def Birational_1 : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ cubic_coeff_nonneg K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, exists_bounded_integral_realization P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def four_term_equation_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (four_term_expression ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ four_term_expression (u ∘ conjugate_dual_list_criterion j) = 0}

def Full_1 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def four_term_equation_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, system_label_condition a → Full_1 S a → admissible_quadruple a ∨
    logHeight a ≤ ack 13 28 * count_1 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def four_term_solution_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ system_label_condition a ∧ Full_1 S a}.Infinite ↔ (cubic_coeff_nonneg F).Infinite)

def four_term_equation_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def HeightLe_1 {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count_1 fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe_1 29 N c x

section Curves_1
variable (k : Type) [Field k]

def four_term_relation {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def con_100 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def four_tuple_families (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  IsCurveFunctionField k L ∧ prime_matrix_condition_of_siegel_geometry k L ≤ 1 ∧ four_term_relation k a ∧ ∑ i, a i ^ N = 0 ∧ C = con_100 k a}

variable {k} in
def four_coordinate_relation {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def four_term_equation {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def exists_finite_coordinates_of_rel_prime (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | four_coordinate_relation ζ η (x ∘ conjugate_dual_list_criterion j)}}

def four_term_solution_families : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | four_term_equation δ β γ (x ∘ conjugate_dual_list_criterion j)}}

end Curves_1

def four_term_equation_condition_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  four_tuple_families k N = if N = 8 then exists_finite_coordinates_of_rel_prime k N ∪ four_term_solution_families k else exists_finite_coordinates_of_rel_prime k N

def IntegralityAndDegreeGrowthBounds : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (exists_finite_coordinates_of_rel_prime k N).ncard = 3 * N ^ 2) ∧ (four_term_solution_families k).ncard = 384 ∧ Disjoint (exists_finite_coordinates_of_rel_prime k 8) (four_term_solution_families k)

end w_arith.PlaneOctic_1
