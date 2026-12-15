module
public import P.MemWeightFiltrationMono_M01690
public import P.DisjointAverageNormDistBounds_M58801
import P.LieRepresentationOfAdjointGeneration_M87969

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def exists_map_of_aeval_eq_zero_iff : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K (seven_component_weight (m + 1)) :=
  ev K _ ![exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 0, exists_universal_support_polynomial p (seven_component_weight (m + 1)) K 1]

def component_weight_submodule (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (Pol_101 K (seven_component_weight (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, weight_filtration_submodule _ K (integer_witt_lift p K (sig v e z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero tendsto_of_flat_valuation_transfer) θ

def weighted_component_submodule (v : Fin 3) (θ : ℝ) : Submodule K (Pol_101 K (seven_component_weight (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, weight_filtration_submodule _ K (integer_witt_lift p K (pair_coordinate_lift v z)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem embeddings_eq_of_discriminant : exists_map_of_aeval_eq_zero_iff p K m = ev K _ fun k => exists_universal_support_polynomial p (seven_component_weight (m + 1)) K (MultivariatePolynomials_1.norm_bound_operator_action k) := by
  rw [exists_map_of_aeval_eq_zero_iff]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem initial_term_mem_weight_filtration {ω : Fin 7 → ℝ} {γ : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (h : P ∈ weight_filtration_1 p _ K ![ω 0, ω 1] γ) :
    exists_map_of_aeval_eq_zero_iff p K m P ∈ weight_filtration_1 p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (MultivariatePolynomials_1.norm_bound_operator_action k) := by funext k; fin_cases k <;> rfl
  rw [embeddings_eq_of_discriminant, MultivariatePolynomials_1.eval_universal_eq_rename (MultivariatePolynomials_1.exponent_eq_block_weight (m + 1))]
  exact MultivariatePolynomials_1.rename_mem_weight_filtration _ (hω ▸ h)

theorem weight_filtration_estimate [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    {R : Pol_101 K (seven_component_weight (m + 1))} (hP : P ∈ weighted_exponent_subspace p K m v e g₀) (hδ : P ∈ weight_filtration_1 p _ K 1 δ) (hR : R ∈ weight_filtration_1 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    exists_map_of_aeval_eq_zero_iff p K m P * R ∈ (component_weight_submodule p K m v e θ ⊓ uniform_projective_property p _ K N) ⊔ (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  rw [embeddings_eq_of_discriminant, MultivariatePolynomials_1.eval_universal_support v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have exists_weighted_homogeneous_monic_relation := MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (MultivariatePolynomials_1.weighted_substitution_bound v e hδ I) hR) hN
  by_cases hI : θ < finrank_adjoin_le_card_of_galois_labels p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, exists_weighted_homogeneous_monic_relation⟩
    rw [mul_comm (MultivariatePolynomials_1.transform_germ_unique K m v _), mul_assoc]
    exact mul_mem_weight_filtration_of_left_mem (MultivariatePolynomials_1.coefficient_bound_nonneg _) (MultivariatePolynomials_1.eval_zero_of_weight_gap v e z hI) _
  ·
    obtain ⟨B, hB⟩ := MultivariatePolynomials_1.successor_variable_pow_dvd_transform v (mem_iff_derivative_eval_bounds.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at exists_weighted_homogeneous_monic_relation ⊢
    exact MultivariatePolynomials_1.split v e hk exists_weighted_homogeneous_monic_relation

end Ari_102.Pri_101.PolynomialElimination_2
