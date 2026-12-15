import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.DistNormalizeLeOfZero_M88122
import P.PairingSingletonEqIntegral_M11882
import P.MatrixFamilyPairingComm_M10674

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace base_condition
variable {A : MaskedCoefficientBounds} {q : Nat.Primes}
theorem residue_invariant_midpoint_bound (midpoint : place_midpoint_bound) {c : ℝ} (exists_ring_maps_with_nilpotent_images : ResidueActionInvariance A c) {U T : A.M.F} {h : configuration_permutation_subgroup} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.type_a_weight_parity_condition U) (scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * isi_100 U.exists_maximal_ideal_of_valuation ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • U)) - ε * B - 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation ≤
      (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have is_compatible_lie_extension : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * isi_100 U.exists_maximal_ideal_of_valuation := mul_nonneg μ.2 (matrix_norm_nonneg _)
  have constantZero_1 : 0 ≤ B := s0.trans hB
  have exists_full_root_presentation : ∀ y z : A.M.F, (A.exi_101 q).exists_fixed_tripotent_of_idempotent (h • y) = h • (A.exi_101 q).exists_fixed_tripotent_of_idempotent y ∧
      (A.exi_101 q).b (h • z) (h • (A.exi_101 q).exists_fixed_tripotent_of_idempotent y) = (A.exi_101 q).b z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y) := fun y z => A.action_equivariant_and_weight_invariant q h y z _
  have norm : isi_100 (h • U).exists_maximal_ideal_of_valuation = isi_100 U.exists_maximal_ideal_of_valuation := by
    rw [← (A.exi_101 q).dist_basepoint_eq_filtration_value, ← (A.exi_101 q).dist_basepoint_eq_filtration_value, (exists_full_root_presentation U U).1, ← _root_.dist_smul h ((A.exi_101 q).exists_fixed_tripotent_of_idempotent U),
      (A.density_smul q h ProjectiveKobayashiChain.o).2]
  have cross : ∀ w Θ : A.M.F, A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ → weighted_atlas_transform.is_bounded_integral_filtration w R → weighted_atlas_transform.is_bounded_integral_filtration Θ R → isi_100 Θ.exists_maximal_ideal_of_valuation = isi_100 U.exists_maximal_ideal_of_valuation →
      A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ ≤ η → A.B.prime_place_weight q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (exists_ring_maps_with_nilpotent_images.cross q w Θ R N μ f f' l l' is_compatible_lie_extension).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.exi_101 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.aeval_preserves_congruence h) scaled_pair_sum (RealScaleEstimates.bounded_filtration_permute scaled_pair_sum h) norm c₁)
    (cross (h • U) U (fin.aeval_preserves_congruence h) fin (RealScaleEstimates.bounded_filtration_permute scaled_pair_sum h) scaled_pair_sum rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + isi_100 (μ • U).exists_maximal_ideal_of_valuation * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Mri_100.filtration_value_smul, gauss_valuation_smul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toNormalizedMeasureAction.permutation_smul h μ U).symm
  have exists_eval_growth_lipschitz := (abs_le.1 (((A.exi_101 q).filtration_projection_properties T (h • T)).2.2.2.2 ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • h • U)) ProjectiveKobayashiChain.o
    ((A.exi_101 q).filtration_projection_properties _ T).2.1 (A.exi_101 q).map_origin_eq_zero)).1
  rw [(A.exi_101 q).base_value_eq_zero, (A.exi_101 q).base_value_eq_zero, (A.exi_101 q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, norm] at exists_eval_growth_lipschitz
  have sta_101 : (A.exi_101 q).b (h • T) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • h • U)) = (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (μ • U)) := by
    rw [swap, (exists_full_root_presentation (μ • U) T).1, (exists_full_root_presentation (μ • U) T).2]
  have prod := mul_le_mul ((Mri_100.dist_normalize_le_of_zero (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZero_1
  have := mul_le_mul_of_nonneg_left err (matrix_norm_nonneg T.exists_maximal_ideal_of_valuation)
  rw [mul_smul, smul_metric_cone_box μ]
  linarith
end base_condition

theorem prime_norm_estimate : base_condition_of_place_midpoint_bound := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, eventually_distance_bound_of_rationality⟩ := R.weighted_product_bound_2
  have all := (gram K dep τ hN hS).all
  have symmetric_shear_conjugation : 0 ≤ g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 := Real.sqrt_nonneg _
  generalize g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 = g at eventually_distance_bound_of_rationality all symmetric_shear_conjugation
  have entry_condition := hN.re_quadratic_form_pos
  have exists_add_hom_ne_zero_on_family := hN.eventually_lambda_pos
  have h_loc_5054 := hN.scale_function_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.length_pos_1
    rw [← hN.pow_mul_length_eq_scale]
    ring
  have torsion_points_modular_matrix_property : 100 * K.eval_append_rename_right 60 ≤ K.lam := (hN.hundred_mul_later_le_earlier (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_le_5181 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left exists_add_hom_ne_zero_on_family.le (hN.one_le_relation_prime_pow 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * isi_100 (R.U l).exists_maximal_ideal_of_valuation ≤ m * (g / √2 ^ l + 2 * K.eval_append_rename_right 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (eventually_distance_bound_of_rationality l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have exists_theta_ne_zero : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.eval_append_rename_right 29) ^ 2 := by
      rw [hB, hθ, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
      field_simp
    have h₃ : 100 ≤ K.eval_append_rename_right 29 := le_trans (by linarith [hN.one_le_eval_append_rename_right_of_le_sixty (i := 30) (by norm_num)])
      (hN.hundred_mul_later_le_earlier (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.inv_sq_pos.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.exi_101 q).b T (R.field_range_le_of_ratios_generate q m) - l * (ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation) ≤
      (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, finite_matrix_family_condition.field_range_le_of_ratios_generate]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * isi_100 (R.U l).exists_maximal_ideal_of_valuation ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self symmetric_shear_conjugation (root l).1]
      have step := base_condition.residue_invariant_midpoint_bound midpoint K.S.exists_bihomogeneous_coordinates.twist (eventually_distance_bound_of_rationality l lt.le).1.1 (eventually_distance_bound_of_rationality l lt.le).1.2.1 exists_theta_ne_zero
        (hθ ▸ (div_le_one (hN.prime_pow_pos 25)).2 (hN.one_le_relation_prime_pow 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.exi_101 q).abs_coordinate_le_mul_dist T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.exi_101 q).dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.eval_append_rename_right 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have adjoint_relation_of_local_coordinates := matrix_norm_nonneg T.exists_maximal_ideal_of_valuation
  have eventually_eq_of_equal_invariants : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZero_1 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.exi_101 q).b T (R.field_range_le_of_ratios_generate q m) ≤ m * ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) adjoint_relation_of_local_coordinates
    have h₂ := mul_le_mul_of_nonneg_right eventually_eq_of_equal_invariants (show 0 ≤ ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * isi_100 T.exists_maximal_ideal_of_valuation) =
        m * (2 * K.eval_append_rename_right 2 * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have scaled_det_eq_of_mem_span : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.bounded_complexity_polynomial_locus.1]
  have h_loc_2400 := hN.scale_function_pos 2
  have fst : K.L * (K.lam + 2 * K.eval_append_rename_right 2) ≤ K.eval_append_rename_right 11 * K.J := by
    have h₁ : K.L * K.lam = K.eval_append_rename_right 13 * K.J := by rw [← BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1, BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation]
    have h₂ : K.L * K.eval_append_rename_right 2 = K.eval_append_rename_right 15 * K.J := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 11) (j := 13) (by norm_num)) hN.scale_j_pos.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 11) (j := 15) (by norm_num)) hN.scale_j_pos.le
    have h₅ := mul_pos (hN.scale_function_pos 11) hN.scale_j_pos
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right scaled_det_eq_of_mem_span (by positivity)
    _ = K.L * (K.lam + 2 * K.eval_append_rename_right 2) * isi_100 T.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.pow_mul_length_eq_scale]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst adjoint_relation_of_local_coordinates) le_rfl

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
