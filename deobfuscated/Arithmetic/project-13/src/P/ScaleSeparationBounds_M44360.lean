import P.LogResidueNormNonneg_M89280
import P.EnergyGapLePerturbedNormSq_M96186
import P.PairingSingletonEqIntegral_M11882
import P.PrimeIdealExtensionStep_M55885

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace local_factor_prime_norm_bound
variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}
structure ScaleSeparationBounds (L : ArithmeticScaleData A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.ThetaAdditionLaw ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  analytic_component_size : 2 * L.N * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * prime_measure_bound L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + prime_counting_scale L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  prime_density_constant : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  polynomial_and_ideal_conditions : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  local_exponent_sum_sub_correction : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end local_factor_prime_norm_bound

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace local_factor_prime_norm_bound
variable {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n} {P : A.IntegralFieldRealization} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.Pol_101} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.Pol_101} {E : prime_power_residue_family_condition A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.exists_residue_specialization P).M.F} {x : (A.exists_residue_specialization P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω) (frame : projective_direction_relation P (energy_gap_le_perturbed_norm_sq w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1)))
  (hd : ∀ v, dist (y v) (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2)
  (hx : dist x (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point (P.2 s))) ≤ 1)
include hP eventually_norm_sub_fderiv_le_second_variable frame inj unit hd hu hx

theorem signed_weight_error_bound : dist x ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s)
    (signed_coordinate_weight_1 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N equivariant_prime_family_bound (P.2 s) eventually_norm_sub_fderiv_le_second_variable frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold equivariant_prime_family_bound; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← masked_coefficient_matrix_identity] at exact
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 (N := fun v => residue_point_over_closure (N v : ZMod P.1))
      (PrimeResidues_4.injective_of_injective_mod.comp inj) u
    (fun v => equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) (witt_to_projective_point (P.2 s))).1
  have sum : ∑ v, dist (u v) (equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v)
          (equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E)
      rw [MetricCone.dist_smul_smul] at exi_200
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (equivariant_prime_family_bound v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (exists_eval_growth_lipschitz.trans sum)) exact).trans_eq
      (by ring))

theorem metric_radius_bound (mat_110 : dist_half_smul_le_of_dist_le) {r ρ : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, isi_100 (y v) = ρ)
    (hr : ∀ t, isi_100 (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w t) (signed_coordinate_weight_1 j) P E) = r ∧
        (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w t) (signed_coordinate_weight_1 j) P E).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ isi_100 x.exists_maximal_ideal_of_valuation * r := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have has_100 := (S.cont P hP).has_100 E _ (signed_coordinate_weight_1 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) eventually_norm_sub_fderiv_le_second_variable frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => successive_measure_bounds j) inj unit
  simp only [← map_intCast P.2, ← masked_coefficient_matrix_identity, paired_diagonal_sub_eq, Finset.univ_unique,
      Finset.sum_singleton] at has_100
  have h_le_7467 : ∑ v, r * (r - dist (u v) (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E)) - S.κ ≤
      matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point (P.2 s)))
               (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s) (signed_coordinate_weight_1 j) P E) :=
    (hr 0).1 ▸ has_100
  have filtration_pair_component := hadamard_cone_matrix_estimate mat_110 tendsto_inv_pow_at_top_zero he (fun v => (hr (N v)).1) hy hd hu
  have mab_100 := pairing_sub_le_dist_mul_norm (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s) (signed_coordinate_weight_1 j) P E)
    (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point (P.2 s))) x
  have cs := (abs_le.1 (abs_bilinear_form_le_1 x.exists_maximal_ideal_of_valuation (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s) (signed_coordinate_weight_1 j) P E).exists_maximal_ideal_of_valuation)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Mri_100.size_le_of_bounded_filtration hm _).trans_eq (hr s).1) (matrix_norm_nonneg x.exists_maximal_ideal_of_valuation)
  rw [Mri_100.bilinear_form_centered hm, (hr s).2, mul_zero, sub_zero, matrix_family_pairing_comm] at cs
  rw [(hr s).1, dist_comm, matrix_family_pairing_comm] at mab_100
  linarith [mul_le_mul_of_nonneg_left hx tendsto_inv_pow_at_top_zero.le]
end local_factor_prime_norm_bound
open local_factor_prime_norm_bound

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
