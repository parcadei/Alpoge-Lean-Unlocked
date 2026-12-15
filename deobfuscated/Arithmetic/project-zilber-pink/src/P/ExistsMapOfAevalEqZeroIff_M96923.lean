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
  unfold exists_map_of_aeval_eq_zero_iff
  congr 1
  funext k
  fin_cases k <;> rfl

theorem initial_term_mem_weight_filtration {ω : Fin 7 → ℝ} {γ : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))} (h : P ∈ weight_filtration_1 p _ K ![ω 0, ω 1] γ) :
    exists_map_of_aeval_eq_zero_iff p K m P ∈ weight_filtration_1 p _ K ω γ := by
  have hω : (fun k => ω (MultivariatePolynomials_1.norm_bound_operator_action k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [embeddings_eq_of_discriminant, MultivariatePolynomials_1.eval_universal_eq_rename (MultivariatePolynomials_1.exponent_eq_block_weight (m + 1))]
  exact MultivariatePolynomials_1.rename_mem_weight_filtration _ (hω ▸ h)

theorem weight_filtration_estimate [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : Pol_101 K (exponent_vector 2 (m + 1))}
    {R : Pol_101 K (seven_component_weight (m + 1))} (hP : P ∈ weighted_exponent_subspace p K m v e g₀) (hδ : P ∈ weight_filtration_1 p _ K 1 δ) (hR : R ∈ weight_filtration_1 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    exists_map_of_aeval_eq_zero_iff p K m P * R ∈ (component_weight_submodule p K m v e θ ⊓ uniform_projective_property p _ K N) ⊔ (weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) g ⊓ uniform_projective_property p _ K N) := by
  open MultivariatePolynomials_1 in
  rw [embeddings_eq_of_discriminant, eval_universal_support v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have h_loc_22810 : transform_germ_unique K m v (ev K _ (joint_or_coordinate_function p K m v e) (D p K I P)) *
      ev K _ (weight_pairing_of_twisted_conjugacy p K m v e) (monomial I 1) * R ∈ uniform_projective_property p _ K N := mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (weighted_substitution_bound v e hδ I) hR) hN
  by_cases hI : θ < finrank_adjoin_le_card_of_galois_labels p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, h_loc_22810⟩
    rw [mul_comm (transform_germ_unique K m v _), mul_assoc]
    exact mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg tendsto_of_flat_valuation_transfer) (eval_zero_of_weight_gap v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := successor_variable_pow_dvd_transform v ((mem_iff_derivative_eval_bounds.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at h_loc_22810 ⊢
    exact split v e hk h_loc_22810

end Ari_102.Pri_101.PolynomialElimination_2
