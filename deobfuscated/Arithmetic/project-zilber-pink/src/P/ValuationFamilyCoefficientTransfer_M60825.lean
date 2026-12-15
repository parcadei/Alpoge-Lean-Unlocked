import P.SignedLevelActionGrowthBounds_M80857

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PolynomialMatrixBounds

theorem valuation_family_coefficient_transfer {g : ℕ} {c c' : ℝ} {τ : WittCoordinateLift g} (h : Med_100 c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    Med_100 c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem restrict_representation_le_weighted_submodule {g : ℕ} {c : ℝ} {τ : WittCoordinateLift g} (h : Med_100 c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ witt_lift_scale τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ witt_lift_scale τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem abs_block_entry_le {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |aeval_zero_of_universal_vanishing S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [aeval_zero_of_universal_vanishing, hB, h]

end PolynomialMatrixBounds

open PolynomialMatrixBounds in
theorem polynomial_family_of_binary_relations (h_arg_8545 : nondegenerate_matrix_conditions) (integral_polynomial_data_1 : binary_relation_polynomials) (h_arg_9812 : binary_lie_comparison_property) : signed_level_action_growth_bounds := by
  intro g M 𝒯 hlv
  obtain ⟨first_period_eq, -, c, c', η, h_ne_zero_1184, h_lt_795, -, h_loc_10644, -, hbase⟩ := hlv
  have hc0 : 0 < c := h_ne_zero_1184.trans_le h_lt_795
  obtain ⟨C, δ, hδ, h_mem_1416⟩ := hbase.decay
  obtain ⟨c'', h_arg_13305, hS⟩ := integral_polynomial_data_1 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have h_lt_1119 : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hτ
  set σ := arithmeticAction_1 γ.1 τ with hσ
  have hσ' : Med_100 c' σ := valuation_family_coefficient_transfer hγ h_lt_795 h_ne_zero_1184.le
  obtain ⟨⟨i₀, hi₀⟩, h_loc_3918, h_loc_24193⟩ := h_mem_1416 σ hσ'
  obtain ⟨π, ζ, hζ, h_loc_16457, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, h_loc_21932⟩ := hmono τ hτ
  have h_loc_20814 : ∀ i, number_field_evaluation_estimate M σ (π i) = s * ζ i * number_field_evaluation_estimate M τ i := h_loc_21932
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖number_field_evaluation_estimate M σ‖ ≤ ‖s‖ * ‖number_field_evaluation_estimate M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : number_field_evaluation_estimate M σ j = s * ζ (π.symm j) * number_field_evaluation_estimate M τ (π.symm j) := by
      rw [← h_loc_21932, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (number_field_evaluation_estimate M τ) _) (norm_nonneg _)
  have h_loc_15538 : ‖exists_bounded_eliminant_of_invariant_family M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖exists_bounded_eliminant_of_invariant_family M T τ‖ := by
    simp only [exists_bounded_eliminant_of_invariant_family, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [h_loc_20814, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := h_loc_24193 _ (h_loc_16457 T hT)
  have h_le_508 : δ ≤ ‖number_field_evaluation_estimate M σ‖ := hi₀.trans (norm_le_pi_norm (number_field_evaluation_estimate M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (h_loc_3918 i₀))
  set t := witt_lift_scale σ with ht
  have polynomial_criterion_of_level_bounds : (∑ i, (σ i i).im) = t := rfl
  rw [polynomial_criterion_of_level_bounds] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have shifted_commutator_sandwich_eq_zero : δ ^ N ≤ (‖s‖ * ‖number_field_evaluation_estimate M τ‖) ^ N := pow_le_pow_left₀ hδ.le (h_le_508.trans hn) N
    have mul_106 : Real.exp (-Y) * (‖s‖ * ‖number_field_evaluation_estimate M τ‖) ^ N ≤ ‖exists_bounded_eliminant_of_invariant_family M (T.map π.toEmbedding) σ‖ := by
      rw [h_loc_15538]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖number_field_evaluation_estimate M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖number_field_evaluation_estimate M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖exists_bounded_eliminant_of_invariant_family M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖number_field_evaluation_estimate M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (Real.exp_pos _).le
      _ ≤ _ := mul_106
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have deformed_anticommutator : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := deformed_anticommutator
  have spe_100 : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have finite_prime_condition_of_max_valuation_diff : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) spe_100
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have shifted_commutator_sandwich_eq_zero : |(complex_of_rooted_direction_system σ + aeval_zero_of_universal_vanishing (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ h_arg_13305, mul_comm]
      exact hS2 i j
    have mul_106 : |aeval_zero_of_universal_vanishing (σ.map im) i j| ≤ t / c :=
      abs_block_entry_le _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact restrict_representation_le_weighted_submodule hγ hc0 a b) i j
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : |complex_of_rooted_direction_system σ i j| ≤ |(complex_of_rooted_direction_system σ + aeval_zero_of_universal_vanishing (σ.map im)) i j| + |aeval_zero_of_universal_vanishing (σ.map im) i j| := by
      have := abs_sub (complex_of_rooted_direction_system σ i j + aeval_zero_of_universal_vanishing (σ.map im) i j) (aeval_zero_of_universal_vanishing (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have scaled_product_le_scaled_sq : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have connected_invariant_open_comparison : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have card_orthogonal_set_le : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end SiegelGeometry
