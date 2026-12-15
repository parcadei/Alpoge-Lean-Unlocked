import Mathlib

set_option autoImplicit false
namespace UniformBounds_1.AlgebraicSubextensions
open Submodule
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem exists_bounded_conjugate_fields {t₁ t₂ t₃ d sz ope_100 subgroup_image_eq_orbit finite_family_1 xl xA xM definable_bounded_exists eB weighted_idempotent_presentation P G H v o ω : R} (d0 : d ≠ 0) (s0 : subgroup_image_eq_orbit ≠ 0) (symmetric_shear_conjugation : G ≠ 0) (zero_dependent_over_transport : o ≠ 0) (wei_121 : ω ≠ 0) (e : subgroup_image_eq_orbit * (H * G) = eB * weighted_idempotent_presentation * o) :
    t₁ * t₂ * t₃ * (sz * ope_100) * (finite_family_1 * xl * xA * xM * definable_bounded_exists) * v / (o * ω) * (P * H * ω) = t₁ * (sz * (t₂ * (finite_family_1 * ope_100 / subgroup_image_eq_orbit * (xl * weighted_idempotent_presentation) * (xA * eB * (xM * P / (d * G))) * v * definable_bounded_exists))) * (t₃ * d) := by
  have a : (o * ω)⁻¹ * (H * ω) = subgroup_image_eq_orbit⁻¹ * (eB * weighted_idempotent_presentation) * ((d * G)⁻¹ * d) := by
    field_simp
    linear_combination e
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  generalize (o * ω)⁻¹ = i₁, subgroup_image_eq_orbit⁻¹ = i₂, (d * G)⁻¹ = i₃ at a ⊢
  linear_combination (t₁ * t₂ * t₃ * sz * ope_100 * finite_family_1 * xl * xA * xM * definable_bounded_exists * v * P) * a

theorem filtered_span_power_bound {S V : Submodule Ω R} {θ d s subgroup_image_eq_orbit X E v P G H Y ω : R} {l N m c a q j J A B Q : ℕ} (tr : span Ω {θ} * V ≤ S ^ c) (d0 : d ≠ 0) (m0 : 0 < m) (ha : a = l + 2 + N)
    (hQ : Q = m * (c * a + 1) * j) (blo_104 : J + m * c * q = (m * (c * a + 1) - 1) * j + 1) (hq : m * q ≤ a * j) (hB : B ≤ j) (hA : A + m * (c * a + 1) * q ≤ Q + 1)
    (ms : s ∈ S) (mem_span_variables_of_constant_coeff_zero : X ∈ V) (analytic_condition_on_extension : X ^ l * E ∈ V ^ l) (local_congruence_of_intertwining : X * s / subgroup_image_eq_orbit ∈ V) (mv : v ∈ V ^ N) (s0 : subgroup_image_eq_orbit ≠ 0) (sum_range_double_even_odd : subgroup_image_eq_orbit = E * (ω / Y) ^ m) (scaled_pairing_coeff_square_bound : H * G = Y ^ Q)
    (ad_commutes_with_local_operators : X ^ A * E ^ B * (X ^ (m * (c * a + 1) * q) * P / (d * G)) ∈ V ^ A) :
    (θ ^ a * s * X ^ (l + 2) * v / ω) ^ (Q + 1) * (P * H * ω) ∈ (span Ω {θ ^ a} * S * V ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d} := by
  obtain ⟨wei_121, frame_residual⟩ := div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (sum_range_double_even_odd.symm.trans_ne s0)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w', hw⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.le_mul_of_pos_left j (c * a).succ_pos))
  rw [show (m + 1) * (c * a + 1) - 1 = m * (c * a + 1) + c * a from Nat.sub_eq_of_eq_add (by ring)] at blo_104
  rw [Nat.succ_eq_add_one] at hw
  generalize hM : (m + 1) * (c * a + 1) * q = M at *
  have complex_auxiliary_function_1 : Q = (m + 1) * (B + w') := by rw [hQ, mul_assoc, hw]
  have h_loc_17283 : J = m * (B + w') + 1 + c * r := by
    zify at blo_104 hr hw ⊢
    linear_combination blo_104 + m * hw + c * hr
  have f670928 : Q + 1 = m * (B + w') + 1 + (B + w') := by rw [complex_auxiliary_function_1]; ring
  have index_equiv_3 : a * (Q + 1) = a * J + r + M := by
    zify at h_loc_17283 f670928 hr hw hM ⊢
    linear_combination a * f670928 - a * h_loc_17283 - a * hw + (c * a + 1) * hr + hM
  obtain ⟨n, hn⟩ : ∃ n, (l + 2) * (Q + 1) = B + w' + l * w' + A + M + n := Nat.exists_eq_add_of_le (by
    have : w' ≤ Q + 1 := by omega
    nlinarith [Nat.mul_le_mul_left l this, Nat.zero_le (m * (B + w'))])
  have polynomial_eval_at_point : r + a * J = B + w' + l * w' + A + N * (Q + 1) + n := by
    zify at index_equiv_3 hn ha ⊢
    linear_combination hn - index_equiv_3 + (Q + 1) * ha
  have e₁ : (θ ^ a) ^ (Q + 1) = (θ ^ a) ^ J * θ ^ r * θ ^ M := by rw [← pow_mul, index_equiv_3, pow_add, pow_add, pow_mul]
  have e₃ : (X ^ (l + 2)) ^ (Q + 1) = X ^ (B + w') * (X ^ l) ^ w' * X ^ A * X ^ M * X ^ n := by rw [← pow_mul, hn, pow_add, pow_add, pow_add, pow_add _ (B + w'), pow_mul]
  have e₅ : subgroup_image_eq_orbit ^ (B + w') * (H * G) = E ^ B * E ^ w' * ω ^ Q := by
    rw [scaled_pairing_coeff_square_bound, sum_range_double_even_odd, mul_pow, ← pow_mul, ← complex_auxiliary_function_1, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero Q frame_residual), pow_add]
  have h_mem_717 : (X * s / subgroup_image_eq_orbit) ^ (B + w') * (X ^ l * E) ^ w' * (X ^ A * E ^ B * (X ^ M * P / (d * G))) * v ^ (Q + 1) * X ^ n ∈ V ^ (r + a * J) := by
    rw [polynomial_eval_at_point, pow_add V, pow_add V, pow_add V, pow_add V (B + w'), pow_mul V, pow_mul V]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (pow_mem_pow _ local_congruence_of_intertwining _) (pow_mem_pow _ analytic_condition_on_extension _)) ad_commutes_with_local_operators) (pow_mem_pow _ mv _)) (pow_mem_pow _ mem_span_variables_of_constant_coeff_zero _)
  have le : span Ω {θ} ^ r * V ^ (r + a * J) ≤ (S ^ c) ^ r * V ^ (a * J) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' tr r) le_rfl
  have eT : (span Ω {θ ^ a} * S * V ^ a) ^ J = span Ω {θ ^ a} ^ J * (S ^ (m * (B + w') + 1) * ((S ^ c) ^ r * V ^ (a * J))) := by
    rw [mul_pow, mul_pow, ← pow_mul V, ← pow_mul S, ← mul_assoc (S ^ _), ← pow_add, ← h_loc_17283, mul_assoc]
  rw [div_pow, mul_pow, mul_pow] at h_mem_717
  rw [eT, div_pow, mul_pow, mul_pow, mul_pow, e₁, e₃, pow_succ ω, show s ^ (Q + 1) = s ^ (m * (B + w') + 1) * s ^ (B + w') by rw [f670928, pow_add],
    exists_bounded_conjugate_fields d0 (pow_ne_zero _ s0) (right_ne_zero_of_mul (scaled_pairing_coeff_square_bound.trans_ne (pow_ne_zero Q frame_residual))) (pow_ne_zero Q wei_121) wei_121 e₅]
  exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul (pow_mem_pow _ ms _)
    (le (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) h_mem_717)))) (mem_span_singleton_self _)
theorem norm_map_det_le_factorial_mul_pow {κ : Type} {P : MvPolynomial κ Ω} {q : ℕ} (l : P.totalDegree < q + 1) {γ : κ →₀ ℕ} (m : γ ∈ P.support) (i : κ) : γ i ≤ q :=
  Nat.lt_succ_iff.1 (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans_lt l)
theorem smul_aeval_mul_prod_eq_sum {κ : Type} [Fintype κ] (P : MvPolynomial κ Ω) (u : κ → R) (n : κ → ℕ) (c : Ω) :
    c • (MvPolynomial.aeval u P * ∏ b, u b ^ n b) = ∑ γ ∈ P.support, (c * P.coeff γ) • ∏ b, u b ^ (γ b + n b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring
theorem mod_shift_ne_of_ne {a b q : ℕ} (ha : a ≤ q) (hb : b ≤ q) (n : a ≠ b) : (a + (q - b)) % (q + 1) ≠ q := by
  rcases lt_or_gt_of_ne n with r | r
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
end UniformBounds_1.AlgebraicSubextensions
