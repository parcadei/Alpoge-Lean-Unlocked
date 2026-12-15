import P.ReductionAndAtlasHypotheses_M18148
import P.IsIntegralOfPrimeLocalTests_M68066

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1

theorem absolute_value_of_ideal_and_valuation : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_63 → number_field_absolute_value_condition_38 → infinite_absolute_value_condition → square_corner_absolute_value_condition := by
  intro o exists_extension_matrix_data qs exists_uniform_fixed_space_bounds s N n d a b r exi_122
  obtain ⟨c, hc⟩ := exists_uniform_fixed_space_bounds s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.finite_field_condition_2 s N n d a b K F).1 hF).1 g
  obtain ⟨D, padic_field_derivation, hD, galois_valuation_estimate⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NumberFieldValuationRings.isi_100 hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, NumberFieldValuationRings.size H1 hD hm, fun O hO => ?_⟩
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

end ProjectiveVarieties_1
