import P.FinsumOverFiberEqBaseAddIte_M72203
import P.FiniteSetLogBound_M32997
import P.EncardGeOfShortVector_M38007
import P.ReducedPeriodMatrix_M04187
import P.CollapseDualNumbers_M51621

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open AbcStatement_1 (tower_1)
open Fintype (card)

def directional_valuation_estimate {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, coordinate_minor x V (a w) ≠ 0) →
  (∀ w, coordinate_minor x V (b w) ≠ 0) → adelic_height (coordinate_minor x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def polynomial_coordinate_lift_1 (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, Bounded_1 (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ Tangent_1 (collapse_dual_numbers R) x V

def rational_basis_coordinate {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def polynomial_size_bound_4 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def quadratic_growth_sequence (a β : ℕ) : ℕ := valuation_exponent_bound 0 (polynomial_size_bound_4 a β) ^ 4

def depth (a β : ℕ) : ℕ := submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 9 * encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β)

def coefficient_degree_bound_1 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * quadratic_growth_sequence a β

def hypersurface_condition : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), Bounded_1 g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def arithmetic_scale_of_surjective_germ_embedding : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.GermEmbedding 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.ArithmeticScaleConditions a X L k → 𝒢'.ArithmeticScaleConditions a X L k

def arithmetic_polynomial_condition_22 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  polynomial_coordinate_lift_1 a β R x V → polynomial_size_bound_4 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.EquivariantDomainMap X L (c k) ∧ 𝒢.z.val (c k) = rational_basis_coordinate x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.GermEmbedding 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.ScaleSeparationBounds (polynomial_size_bound_4 a β) X (L + submodule_dimension_bound_of_span a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (collapse_dual_numbers R l) = 0) ∧
        bounded_algebraic_relation_1 (polynomial_size_bound_4 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def complementary_minor_place_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.ResidueBasisLifts n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.exists_complementary_rank_minor u f = U.map Rat.cast → (∀ w i, filtered_witt_bound w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      place_element_condition N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.exists_complementary_rank_minor u ξ)

def number_field_polynomial_bound_25 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.ArithmeticScaleConditions a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.EquivariantDomainMap X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → Tangent_1 ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.exists_complementary_rank_minor 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        projective_point_field_condition X (size (L + submodule_dimension_bound_of_span a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def binary_polynomial_decomposition : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.GermEmbedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.Wro_100 (quadratic_growth_sequence a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.EquivariantDomainMap X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.ScaleSeparationBounds (polynomial_size_bound_4 a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) ξ →
  bounded_algebraic_relation_1 (polynomial_size_bound_4 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        place_element_condition N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.exists_complementary_rank_minor 𝒢'.D ξ)

def polynomial_height_condition_54 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  polynomial_coordinate_lift_1 a β R x V → 𝒢.Wro_100 (quadratic_growth_sequence a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.EquivariantDomainMap X L (c k) ∧ 𝒢.z.val (c k) = rational_basis_coordinate x k ∧ logHeight₁ (rational_basis_coordinate x k) ≤ 2 * J) →
    Exceptional_1 (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ directional_valuation_estimate x V (J / 2 ^ β)

def exceptional_or_directional_valuation_estimate : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, polynomial_coordinate_lift_1 a β R x V →
  (2 ^ size (coefficient_degree_bound_1 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    Exceptional_1 (2 ^ size (coefficient_degree_bound_1 a β)) (x ∘ .inl) ∨ directional_valuation_estimate x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def arithmetic_evaluation_condition_7 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, polynomial_coordinate_lift_1 a β R x V →
    directional_valuation_estimate x V (polynomial_size_bound_4 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def scaled_polynomial_size_le_degree_growth : Prop := ∀ a β, polynomial_size_bound_4 a β * (1 + 2 ^ size (coefficient_degree_bound_1 a β)) ≤ degree_growth_bound a β

def height_conjecture_reduction : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → (∀ a, valuation_extension_polynomial_estimate a (power_growth_bound a)^[81]) → integral_absolute_value_condition_4 → absolute_value_integrality_condition_2 →
  arithmetic_polynomial_condition_22
def evaluation_height_bound : Prop := weighted_order_bound.Moc_101.tower_local_absolute_value_condition → One.arithmetic_abs_bound → graded_expansion_absolute_value_independence → complementary_minor_place_bound
def coefficient_height_bound_4 : Prop := absolute_value_integral_condition → polynomial_family_hypothesis_2 → pol_104 → number_field_polynomial_bound_25
def binary_polynomial_decomposition_of_place_bounds : Prop := absolute_value_integral_condition → integral_absolute_value_condition_4 → matrix_independence_hypothesis → hypersurface_condition → arithmetic_scale_of_surjective_germ_embedding → exists_independent_minor_and_residue_lifts → independent_lattice_frame_bound →
  complementary_minor_place_bound → binary_polynomial_decomposition
def coefficient_condition_1 : Prop := bombieri_lang_height_conjecture_1 → absolute_value_integral_condition → matrix_independence_hypothesis → arithmetic_scale_of_surjective_germ_embedding → arithmetic_polynomial_condition_22 → binary_polynomial_decomposition → number_field_polynomial_bound_25 → vanishing_relation_or_matrix_point_bound →
  abs_sum_le_card_factor_mul → polynomial_height_condition_54
def arithmetic_polynomial_reduction : Prop := EffectiveHeightBounds.Moc_101.minpoly_coeff_height_bound_1 → absolute_value_integral_condition → integral_absolute_value_condition_4 → matrix_independence_hypothesis → arithmetic_polynomial_condition → polynomial_height_condition_54 →
  exceptional_or_directional_valuation_estimate
def has_rational_zero : Prop := siegel_generator_iteration_bounds → bombieri_lang_height_conjecture_1 → has_negligible_height.height_approximation_condition_1 → IntegralMatrixWitness quot_of_size_height_bound → IntegralMatrixWitness effective_growth_condition_2 →
  IntegralMatrixWitness Lang_1.specialized_root_height_bound → arithmetic_evaluation_condition_7
def number_field_polynomial_height_bound : Prop := matrix_independence_hypothesis → scaled_polynomial_size_le_degree_growth
def specialization_height_bound : Prop := exceptional_or_directional_valuation_estimate → arithmetic_evaluation_condition_7 → scaled_polynomial_size_le_degree_growth → degree_growth_exponent_condition

end w_arith.V.number_field_polynomial_2
