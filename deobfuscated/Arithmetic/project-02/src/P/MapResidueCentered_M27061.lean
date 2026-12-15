import P.ModelLiftingPrinciples_M89658
import P.EnergyGapLePerturbedNormSq_M43902
import P.PairingSingletonEqIntegral_M11882
import P.PrimeIdealExtensionStep_M55885

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open w_arith.AllDegreesForm_1.NumberFieldPrimeSets.local_factor_prime_norm_bound NumberField translated_modular_norm

namespace local_factor_prime_condition
section Pair
variable {A : MaskedCoefficientBounds} {P : A.IntegralFieldRealization} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : witt_vector_ring P.1} {u y z : Fin (K + 2) → (A.exists_residue_specialization P).M.F}
  {x z' : (A.exists_residue_specialization P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2)
  (hx : dist x (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) ≤ 1)
include hd hu hx

theorem dist_weighted_sum_le_of_interpolation {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => equivariant_prime_family_bound v • z v) (witt_to_projective_point t))
      ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 (N := fun v => residue_point_over_closure (N v : ZMod P.1)) (PrimeResidues_4.injective_of_injective_mod.comp inj) u
    (fun v => equivariant_prime_family_bound v • z v) (witt_to_projective_point t)).1
  have sum : ∑ v, dist (u v) (equivariant_prime_family_bound v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v) (equivariant_prime_family_bound v • z v)
      rw [MetricCone.dist_smul_smul] at exi_200
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (equivariant_prime_family_bound v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (exists_eval_growth_lipschitz.trans sum)) exact).trans_eq (by ring))

theorem sum_distance_defect_estimate (mat_110 : dist_half_smul_le_of_dist_le) {r ρ μ : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, isi_100 (y v) = ρ)
    (hz : ∀ v, isi_100 (z v) = r) (hr : isi_100 z' = r) (mean : z'.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (has_100 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ isi_100 x.exists_maximal_ideal_of_valuation * r := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have filtration_pair_component := hadamard_cone_matrix_estimate mat_110 tendsto_inv_pow_at_top_zero he hz hy hd hu
  have mab_100 := pairing_sub_le_dist_mul_norm z' (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t)) x
  have cs := (abs_le.1 (abs_bilinear_form_le_1 x.exists_maximal_ideal_of_valuation z'.exists_maximal_ideal_of_valuation)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Mri_100.size_le_of_bounded_filtration hm _).trans_eq hr) (matrix_norm_nonneg x.exists_maximal_ideal_of_valuation)
  rw [Mri_100.bilinear_form_centered hm, mean, mul_zero, sub_zero, matrix_family_pairing_comm] at cs
  rw [hr, dist_comm, matrix_family_pairing_comm] at mab_100
  linarith [mul_le_mul_of_nonneg_left hx tendsto_inv_pow_at_top_zero.le]
end Pair

variable {A : MaskedCoefficientBounds}
theorem map_residue_centered (P : A.IntegralFieldRealization) (y : A.M.F) : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, MaskedCoefficientBounds.residue_map_preserves_invariants, MaskedCoefficientBounds.residue_map_commutes_with_scaling]

theorem residue_specialization_pairing_bound (P : A.IntegralFieldRealization) {y y' : A.M.F} {z z' : (A.exists_residue_specialization P).M.F} {e : ℝ} (h : dist (A.map_105 P y) z ≤ e)
    (h' : dist (A.map_105 P y') z' ≤ e) (mean : z.mul_volume_ball_le_lintegral_of_circle_average = 0) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation ≤ matrix_family_bilinear_form z' z + (isi_100 y.exists_maximal_ideal_of_valuation + isi_100 z') * e := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have red := MaskedCoefficientBounds.pairing_le_residue_pairing P y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation
  have a := pairing_sub_le_dist_mul_norm (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y'.exists_maximal_ideal_of_valuation) z'.exists_maximal_ideal_of_valuation
  have b := pairing_sub_le_dist_mul_norm z'.exists_maximal_ideal_of_valuation (A.map_105 P y.exists_maximal_ideal_of_valuation) z.exists_maximal_ideal_of_valuation
  rw [MaskedCoefficientBounds.integrality_test_map_residue, matrix_family_pairing_comm _ z'.exists_maximal_ideal_of_valuation] at a
  rw [Mri_100.bilinear_form_centered hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((Mri_100.dist_normalize_le_of_zero hm _ _).trans h') (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation)
  have b' := mul_le_mul (Mri_100.size_le_of_bounded_filtration hm z') ((Mri_100.dist_normalize_le_of_zero hm _ _).trans h) dist_nonneg (matrix_norm_nonneg z')
  rw [← map_residue_centered] at a' b'
  linarith

theorem exists_irreducible_decomposition {y : A.M.F} {ρ : ℕ} (fin : A.type_a_weight_parity_condition y) (scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.ProbabilityAction ρ (equivariant_prime_family_bound v * A.D y) y' ∧ dist y' (equivariant_prime_family_bound v • y) ≤ 2 := by
  unfold equivariant_prime_family_bound
  split_ifs
  · exact ⟨y, ⟨fin, scaled_pair_sum, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, mab_100⟩ := A.exists_scaled_filtration_approximation_1 fin scaled_pair_sum.exists_computable_growth_exponent 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, mab_100⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_between_bounds {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem eventually_injective_mod_prime {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem ne_integer_multiple_of_house_bound {s : A.Pol_101} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.Pol_101) * (Q : A.Pol_101) : A.Pol_101) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end local_factor_prime_condition

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
