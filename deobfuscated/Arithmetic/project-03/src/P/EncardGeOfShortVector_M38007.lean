module
public import P.SquareCornerBounds_M12944

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def matrix_independence_condition_6 : Prop := 𝒢.IterateUpperBound a X L J f ∧ LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f).row ∧ 𝒢.derivation_family_bound X L v u ∧
  derivation_subspace_condition (Submodule.span 𝒢.K (Set.range v))

def linear_independence_bound_5 (G : ℝ) : Prop := rational_matrix_bound_3 (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f) G

def number_field_extension_condition_15 : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), der_108 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.EquivariantDomainMap X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ bounded_algebraic_relation_1 a y (f ∘ I) f

def exists_extension_with_rational_approximation (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.IterateUpperBound a X L J (Sum.elim f f') ∧
  rational_linear_approximation (𝒢.z.val ∘ Sum.elim f f') (𝒢.exists_complementary_rank_minor v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def encard_ge_of_short_vector : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (submodule_dimension_bound_of_span (valuation_exponent_bound r (up r (up r a)) ^ 4) 13 * encard_ge_of_short_vector r (up r (up r a))) ^ (2 * r + 6)

def linear_independence_condition : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.Wro_100 a' X L (L + submodule_dimension_bound_of_span a' 7) J → 𝒢.matrix_independence_condition_6 a X L J f v u →
    𝒢.exists_extension_with_rational_approximation a' X (L + submodule_dimension_bound_of_span a' 7) J f v (J / k) ∨ 𝒢.number_field_extension_condition_15 a' X (L + submodule_dimension_bound_of_span a' 7) J f v

def chart_gluing_field_extension_condition : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  valuation_exponent_bound r a ^ 4 ≤ a' → 𝒢.Wro_100 a' X L (submodule_dimension_bound_of_span a' 11 * L) J → 𝒢.matrix_independence_condition_6 a X L J f v u →
  𝒢.number_field_extension_condition_15 a X L J f v → ¬ 𝒢.linear_independence_bound_5 f v u (2 * J / k)

def matrix_independence_condition_2 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → submodule_dimension_bound_of_span a' 10 ≤ A → 𝒢.Wro_100 a' X L (A ^ (2 * r + 3) * L) J → 𝒢.matrix_independence_condition_6 a X L J f v u → 0 ≤ G →
  𝒢.linear_independence_bound_5 f v u G → -J ≤ Λ → rational_linear_approximation (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.Wro_100 a' X' L' (A * L') J ∧ 𝒢'.matrix_independence_condition_6 a' X' L' J f' v' u' ∧
        𝒢'.linear_independence_bound_5 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def short_vector_matrix_independence_condition : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.Wro_100 a X L (encard_ge_of_short_vector n a * L) J → 𝒢.matrix_independence_condition_6 a X L J f v u → ¬ 𝒢.linear_independence_bound_5 f v u ((n + 2) ^ 2 * J / k)

def independent_lattice_frame_bound : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.Wro_100 a X L (encard_ge_of_short_vector (s + 1) a * L) J → 𝒢.IterateUpperBound a X L J f → LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f).row →
    IndependentLatticeFrame (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def matrix_independence_hypothesis : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ valuation_exponent_bound r a ∧
    valuation_exponent_bound r a ≤ valuation_exponent_bound r' a' ∧ 0 < encard_ge_of_short_vector r a ∧ encard_ge_of_short_vector r a ≤ encard_ge_of_short_vector r' a') ∧
  ∀ r a, encard_ge_of_short_vector r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def mv_polynomial_reduction_condition_1 : Prop := is_surjective_mod_prime.AbsoluteValueExtensionLaws → graded_expansion_absolute_value_independence → absolute_value_integral_condition → polynomial_family_hypothesis_2 → exists_diagonal_derivations → eval_eq_zero_imp_zero_of_derivations →
  matrix_independence_hypothesis → exists_independent_minor_and_residue_lifts → FiniteIndexData → chart_gluing_field_extension_condition
def matrix_column_independence_condition : Prop := rational_matrix_bound_transfer_and_empty_rows → absolute_value_integral_condition → matrix_independence_hypothesis → linear_independence_condition → chart_gluing_field_extension_condition → matrix_independence_condition_2 → short_vector_matrix_independence_condition
def short_vector_matrix_rank_condition : Prop := rational_matrix_bound_transfer_and_empty_rows → polynomial_system_elimination_condition → absolute_value_integral_condition → matrix_independence_hypothesis → matrix_independence_condition_2 → short_vector_matrix_independence_condition → independent_lattice_frame_bound

end w_arith.V.number_field_polynomial_2
