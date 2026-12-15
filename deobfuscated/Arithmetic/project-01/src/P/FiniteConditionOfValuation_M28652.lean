import P.InseparableResidueComparison_M45289
import P.IsIntegralOfPrimeLocalTests_M68066

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1.E

theorem finite_condition_of_valuation_2 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_absolute_value_condition_63 → number_field_absolute_value_condition_38 → finite_ball_dedekind_ideal_condition → finite_ball_dedekind_field_condition := by
  rintro o option_elim_comp_1 exists_extension_matrix_data qs ⟨G, cG, hc⟩
  refine ⟨fun σ => G σ + (σ + 1) * (σ + 1) + 2, ((option_elim_comp_1.primitive_recursive _ _).2 ((option_elim_comp_1.primitive_recursive _ _).2 cG ((option_elim_comp_1.primitive_recursive _ _).2 Computable.succ Computable.succ).2.1).1 (Computable.const 2)).1, ?_⟩
  intro σ s N n d a b K _ _ F hσ a0 hF exi_122 M g H H1 fa hH
  obtain ⟨hF', e⟩ := ((o.finite_field_condition_2 s N n d a b K F).1 hF).1 g
  obtain ⟨D, padic_field_derivation, hD, galois_valuation_estimate⟩ := hc σ s N n d a b K _ hσ a0 hF' H H1 hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NumberFieldValuationRings.isi_100 hα (hH α).1 H1 (hH α).2 le_rfl
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, ?_, fun O hO => ?_⟩
  · have B := fun c c' k => option_elim_comp_1.log_exp_condition c c' _ (Module.finrank ℚ K) k H H (Module.finrank_pos (R := ℚ) (M := K)) H1
    have H0 := zero_le_one.trans H1
    have l1 := (pow_le_pow_left₀ D.cast_nonneg hD (a * (n + 1) + b + 1)).trans (B _ 0 _).2.2.2.2.1
    have exists_square_decomposition_of_quartic := hm.trans ((pow_le_pow_left₀ H0 (B 0 0 0).1 _).trans (B 0 0 0).2.2.2.2.2.1)
    have n1 : a * (n + 1) ≤ σ * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have power_growth_estimate_of_le_pow : (σ + 1) * (σ + 1) = σ * (σ + 1) + (σ + 1) := Nat.succ_mul _ _
    have polynomial_bound_by_sixth_power : G σ + (a * (n + 1) + b + 1) + (0 + 1) + 1 ≤ G σ + (σ + 1) * (σ + 1) + 2 := by omega
    rw [Nat.cast_mul, Nat.cast_pow]
    exact ((mul_le_mul l1 exists_square_decomposition_of_quartic m.cast_nonneg (H0.trans (B _ 0 0).1)).trans (B _ _ 0).2.2.2.1).trans ((B _ _ 0).2.2.1 polynomial_bound_by_sixth_power le_rfl le_rfl)
  replace fa := fa O hO
  have dyadic_quadratic_valuation_bound := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, eval_eq_zero_of_mapped_theta_vanishing, (o.sat N K _).2.1] at dyadic_quadratic_valuation_bound
  obtain ⟨t, ht⟩ := qs N n d a b K O D (eval_eq_zero_of_mapped_theta_vanishing d F) g exi_122 (natCast_mem O D) dyadic_quadratic_valuation_bound (exists_extension_matrix_data s N n d a b K O F fa) (e ▸ galois_valuation_estimate O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.matrix_action_on_polynomial s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.matrix_action_on_polynomial s N K F).2.2.2.1 d hF.multiadditive_extension).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := NumberFieldValuationRings.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (NumberFieldValuationRings.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.matrix_action_on_polynomial s N K (matrix_action_on_polynomial g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => NumberFieldValuationRings.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.matrix_action_on_polynomial s N K _).2.2.2.1 d hF'.multiadditive_extension).2.1, (o.matrix_action_on_polynomial s N K F).2.1, g.mul_inv, (o.matrix_action_on_polynomial s N K F).1, coeff_C_mul] at h3
  have h4 := NumberFieldValuationRings.coordinate_derivative_of_simple_root O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end ProjectiveVarieties_1.E
