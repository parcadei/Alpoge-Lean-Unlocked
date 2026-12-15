import P.EnergyGapLePerturbedNormSq_M43902
import P.ScaleSeparationBounds_M62629
import P.PairingSingletonEqIntegral_M11882
import P.PrimeIdealExtensionStep_M55885

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace local_factor_prime_norm_bound
variable {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n} {P : A.IntegralFieldRealization} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.Pol_101} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.Pol_101} {E : prime_power_residue_family_condition A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.exists_residue_specialization P).M.F} {x : (A.exists_residue_specialization P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω) (frame : projective_direction_relation P (energy_gap_le_perturbed_norm_sq w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1)))
  (hd : ∀ v, dist (y v) (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤ e) (hu : ∀ v, dist (u v) (equivariant_prime_family_bound v • y v) ≤ 2)
  (hx : dist x (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point (P.2 s))) ≤ 1)
include hP eventually_norm_sub_fderiv_le_second_variable frame inj unit hd hu hx

theorem signed_weight_error_bound : dist x ((∑ v : Fin (K + 2), equivariant_prime_family_bound v) • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s) (signed_coordinate_weight_1 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N equivariant_prime_family_bound (P.2 s) eventually_norm_sub_fderiv_le_second_variable frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold equivariant_prime_family_bound; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← masked_coefficient_matrix_identity] at exact
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 (N := fun v => residue_point_over_closure (N v : ZMod P.1)) (PrimeResidues_4.injective_of_injective_mod.comp inj) u
    (fun v => equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) (witt_to_projective_point (P.2 s))).1
  have sum : ∑ v, dist (u v) (equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have exi_200 := dist_triangle (u v) (equivariant_prime_family_bound v • y v) (equivariant_prime_family_bound v • S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E)
      rw [MetricCone.dist_smul_smul] at exi_200
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (equivariant_prime_family_bound v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (exists_eval_growth_lipschitz.trans sum)) exact).trans_eq (by ring))

theorem metric_radius_bound (mat_110 : dist_half_smul_le_of_dist_le) {r ρ : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, isi_100 (y v) = ρ)
    (hr : ∀ t, isi_100 (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w t) (signed_coordinate_weight_1 j) P E) = r ∧ (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w t) (signed_coordinate_weight_1 j) P E).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ isi_100 x.exists_maximal_ideal_of_valuation * r := by
  have hm : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have has_100 := (S.cont P hP).has_100 E _ (signed_coordinate_weight_1 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) eventually_norm_sub_fderiv_le_second_variable frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => successive_measure_bounds j) inj unit
  simp only [← map_intCast P.2, ← masked_coefficient_matrix_identity, paired_diagonal_sub_eq, Finset.univ_unique, Finset.sum_singleton] at has_100
  have h_le_7467 : ∑ v, r * (r - dist (u v) (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E)) - S.κ ≤
      matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point (P.2 s))) (S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w s) (signed_coordinate_weight_1 j) P E) :=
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

theorem core_hypothesis_holds_7 : prime_norm_bound_of_decomposition := by
  intro field_condition_of_adjoint_spectrum house point move homogeneous_elimination_bound normalization_condition_3 mat_110 finish A n L hN 𝒜 _ _ z z' w j u D c ok field_tower_derivation_property_of_uniformity u0 hu lift Z finite_index_condition_3
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.Pol_101) = energy_gap_le_perturbed_norm_sq w 0 := by
    funext b l
    cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, scaled_pair_sum, hD⟩, rep⟩ := lift Z finite_index_condition_3
  obtain ⟨K, un⟩ : ∃ K, ScaleSeparationBounds L K := ⟨_, valuation_comparison_of_transcendental hN⟩
  have M := field_condition_of_adjoint_spectrum L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have h_loc_11205 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.lie_102
  have h_loc_21154 := hN.analytic_component_size.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have pro_100 : L.S.Inv_100 Z L.π := fun P hP => ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).1 L.S ok.exi_138 P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.analytic_component_size.1)⟩
  obtain ⟨N, h_loc_15339⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [h_loc_15339]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), h_loc_15339]
    omega
  have mat_109 : ∀ v, ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((homogeneous_elimination_bound Z _ L.x finite_index_condition_3).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.analytic_component_size.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [field_tower_derivation_property_of_uniformity α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using mat_109
  have compact_product_measure_estimate : ∀ v : Fin (K + 2), ∃ y', A.ProbabilityAction L.ρ (equivariant_prime_family_bound v * A.D y) y' ∧ dist y' (equivariant_prime_family_bound v • y) ≤ 2 := fun v => by
    unfold equivariant_prime_family_bound
    split_ifs
    · exact ⟨y, ⟨fin, scaled_pair_sum, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, mab_100⟩ := A.exists_scaled_filtration_approximation_1 fin scaled_pair_sum.exists_computable_growth_exponent 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, mab_100⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj mab_100 using compact_product_measure_estimate
  obtain ⟨C⟩ := L.S.exists_bihomogeneous_coordinates.has_100.exists_of_small_exception (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [h_loc_15339, h_loc_15339] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.aeval_preserves_congruence _, RealScaleEstimates.bounded_filtration_permute (obj v).2.1 _⟩
  have h_le_7400 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.degree_invariant_of_weight_parity (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_min_shift_div_pow]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.Pol_101) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have h_loc_20073 : translated_modular_norm.lie_hom_of_commutator (u : A.Pol_101) ≤ L.J := by
    have := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right h_loc_11205 un.height.1
  have red := normalization_condition_3 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (h_le_7400.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.prime_density_constant.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.prime_density_constant.1]) fun _ _ h => h
  have filtration_pair_component : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z (energy_gap_le_perturbed_norm_sq w 0) (signed_coordinate_weight_1 j) y (c * L.ε) (100 * L.π) → ∀ E,
      modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.map_105 P (g v • y)) (L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w (N v)) (signed_coordinate_weight_1 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.map_105 P (g v • p v)) (equivariant_prime_family_bound v • A.map_105 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ finite_index_condition_3.1 (off v) (augmented_weight_shift w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← MaskedCoefficientBounds.map_to_residue_field_smul_2, show (equivariant_prime_family_bound v • g v • y : A.M.F) = g v • equivariant_prime_family_bound v • y from (A.toNormalizedMeasureAction.permutation_smul _ _ _).symm]
      refine ((MaskedCoefficientBounds.dist_map_to_residue_field_le P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact mab_100 v⟩
  have frames : ∀ P ∈ L.S.W, projective_direction_relation P (energy_gap_le_perturbed_norm_sq w 0) → ∀ t, projective_direction_relation P (energy_gap_le_perturbed_norm_sq w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := pro_100 P hP
    have := ((point L.S P _ E hP f hE.1).finite_polynomial_system_estimate (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show weighted_incidence_operator (fun _ : Unit => false) (fun _ => true) (fun _ => t) (energy_gap_le_perturbed_norm_sq w 0) = energy_gap_le_perturbed_norm_sq w t by
      funext b l; cases b <;> cases l <;> simp [energy_gap_le_perturbed_norm_sq, weighted_incidence_operator]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), equivariant_prime_family_bound v := ⟨_, rfl⟩
  have prime_bound_of_valuation_reduction : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_min_shift_div_pow]
  have polynomial_and_ideal_conditions : ∀ P ∈ L.S.W, L.S.weighted_realization_estimate P Z (energy_gap_le_perturbed_norm_sq w 0) (signed_coordinate_weight_1 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : witt_vector_ring P.1))) ∧ dist (A.map_105 P (C.exi_113 u))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (g v • p v)) (witt_to_projective_point (P.2 u))) ≤ 1 → ∀ E, modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.map_105 P (C.exi_113 u)) (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := signed_weight_error_bound (x := A.map_105 P (C.exi_113 u)) (s := (u : A.Pol_101)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (filtration_pair_component P hP h.1 E hE).1 (filtration_pair_component P hP h.1 E hE).2 h.2.2.2
      rw [prime_bound_of_valuation_reduction, hk]
      linarith [un.polynomial_and_ideal_conditions.2.2]
  have height : A.D (C.exi_113 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exists_of_small_exception good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.prime_density_constant.2.2.2) un.prime_density_constant.2.2.1)
    obtain ⟨E, h_loc_16118⟩ := pro_100 P hP
    have hE : modular_observable_condition ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨h_loc_16118.1, h_loc_16118.2.trans (by linarith)⟩
    have hx := hx.trans un.polynomial_and_ideal_conditions.2.1
    have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.polynomial_and_ideal_conditions.1.le
    have absolute_value_extension_estimate := signed_weight_sq_le j L.S
    obtain ⟨exists_add_hom_ne_zero_on_family, lo, small, G₁, G₂⟩ := un.local_exponent_sum_sub_correction (g_of_lefschetz_and_symmetric_operators L.S (signed_coordinate_weight_1 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right h_loc_11205 un.polynomial_and_ideal_conditions.1.le)
      absolute_value_extension_estimate.1 (absolute_value_extension_estimate.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.parameter_nonneg_4)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (signed_coordinate_weight_1 j) (signed_coordinate_weight_1 j)).2
    have exists_full_root_presentation : ∀ (a : configuration_permutation_subgroup) (x : A.M.F), isi_100 (a • x) = isi_100 x := fun a x =>
      (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (by rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]; exact A.toNormalizedMeasureAction.pairing_permutation_invariant a x x)
    have tendsto_inv_pow_at_top_zero := (half_pos exists_add_hom_ne_zero_on_family).trans_le lo
    have low := metric_radius_bound hP hE.1 h.1 inj unit (filtration_pair_component P hP h E hE).1 (filtration_pair_component P hP h E hE).2 hx mat_110 tendsto_inv_pow_at_top_zero small
      (fun v => (MaskedCoefficientBounds.integrality_test_map_residue P _).trans (exists_full_root_presentation _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have sta_101 : isi_100 (A.map_105 P (C.exi_113 u)).exists_maximal_ideal_of_valuation = isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation := by
      rw [Mri_100.exists_maximal_ideal_of_valuation, MaskedCoefficientBounds.residue_map_preserves_invariants, ← MaskedCoefficientBounds.residue_map_commutes_with_scaling, MaskedCoefficientBounds.integrality_test_map_residue, Mri_100.exists_maximal_ideal_of_valuation]
    have up : isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation ≤ k * (g_of_lefschetz_and_symmetric_operators L.S (signed_coordinate_weight_1 j) 0 + (c * L.ε + L.ε / 2)) := by
      have exi_200 : isi_100 (A.map_105 P (C.exi_113 u)) ≤ _ + MetricCone.isi_100 (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) :=
        dist_triangle (A.map_105 P (C.exi_113 u)) (k • L.S.field_range_le_of_ratios_generate (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) P E) 0
      rw [MaskedCoefficientBounds.integrality_test_map_residue, gauss_valuation_smul, (hr u).1] at exi_200
      linarith [Mri_100.size_le_of_bounded_filtration hm (C.exi_113 u), polynomial_and_ideal_conditions P hP ⟨h, inj, unit, hx⟩ E hE]
    have norm_weighted_power_sum_le : ∑ v, isi_100 (g v • p v).exists_maximal_ideal_of_valuation ≤ (2 + K / 2) * isi_100 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (equivariant_prime_family_bound v : ℝ) * isi_100 y + 2) fun v _ => ?_).trans_eq ?_
      · have exi_200 : isi_100 (p v) ≤ _ + MetricCone.isi_100 (equivariant_prime_family_bound v • y) := dist_triangle (p v) (equivariant_prime_family_bound v • y) 0
        rw [gauss_valuation_smul] at exi_200
        linarith [Mri_100.size_le_of_bounded_filtration hm (g v • p v), exists_full_root_presentation (g v) (p v), mab_100 v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_min_shift_div_pow]
        simp
        ring
    rw [sta_101] at low
    have com_109 := L.S.parameter_nonneg_4
    have local_exponent_sum_sub_correction := quadratic_estimate_of_gap (S := ∑ v, isi_100 (g v • p v).exists_maximal_ideal_of_valuation) (matrix_norm_nonneg _) k.coe_nonneg (by linarith [un.polynomial_and_ideal_conditions.1]) exists_add_hom_ne_zero_on_family lo up
      (by linarith [mul_le_mul_of_nonneg_right norm_weighted_power_sum_le tendsto_inv_pow_at_top_zero.le]) (by positivity) G₁ G₂
    have law := L.S.exists_bihomogeneous_coordinates.has_100.local_exponent_sum_sub_correction C u u0 neg
    have := mul_le_mul_of_nonneg_left local_exponent_sum_sub_correction (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [prime_bound_of_valuation_reduction] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', sum_coeff_smul_monomial_eq_aeval⟩ := finish L hN Z Z id (energy_gap_le_perturbed_norm_sq w u) (energy_gap_le_perturbed_norm_sq w u) (signed_coordinate_weight_1 j) (C.exi_113 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, prime_bound_of_valuation_reduction]; positivity) (L.S.exists_bihomogeneous_coordinates.has_100.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, (L.S.cont P hP).exists_nonsingular_derivative_matrix.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact polynomial_and_ideal_conditions P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.polynomial_and_ideal_conditions.2.1⟩ E hE⟩) pro_100 finite_index_condition_3.1
    (le_trans (show thi_100 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeLocalAnalysis.thi_100]) h_loc_21154.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at sum_coeff_smul_monomial_eq_aeval

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
