import P.ExistsCountableCompatibleExtension_M08416

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

theorem dedekind_number_field_condition_30 : prime_set_enlargement_condition := by
  intro hFE h_le_13 h_ne_zero_828 F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, h_ne_zero_829, h_loc_8740, h_arg_1498, hlo_139⟩ := hFE F n hn
  have h_le_7638 : 40 ≤ c.θ := hlo_139.trans c.size.1
  have h_le_5931 : 4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ c.θ := h_arg_1498.trans c.size.1
  obtain ⟨y, hy, h_loc_5629, h_loc_21451, h_le_3767, h_le_7948, h_loc_9911⟩ := h_le_13 F ι κ Φ Ψ n k c Δ hΦ h_ne_zero_829 h_le_5931 h_le_7638
  have height_ratio_le : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, h_loc_10578, first_period_eq, h_loc_15638, h_loc_19723, hM, h_arg_12694, h_arg_13891, h_le_4829, h_loc_10605⟩ :=
    h_ne_zero_828 F ι κ Φ Ψ n k c Δ _ h_ne_zero_829 h_le_3767 h_le_5931 height_ratio_le
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact h_le_3767 (by simp)
    · exact h0
  have prime_measure_eq_4 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have weight_difference_bound := c.field_tower_derivation_property_of_uniformity
  refine ⟨⟨Δ, y, U, M, ⟨h_ne_zero_829, h_loc_10578, first_period_eq, h_le_3767⟩, ⟨h_loc_8740, h_loc_15638, h_loc_19723, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨h_arg_1498, h_le_7638, hM, ?_, h_le_7948⟩, h_loc_5629, h_loc_21451, ⟨h_arg_12694, ?_⟩, h_loc_10605⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) prime_measure_eq_4
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * log_residue_norm U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end w_arith.Flat
