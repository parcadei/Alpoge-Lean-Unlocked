import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (weighted_monomial_index)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace prime_cardinality_condition

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prime_parameter_add_residue_le {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) : K.prime_parameter_2 + K.S.residue_polynomial_1 ≤ K.L := by
  have h1 := hK.bounded_complexity_polynomial_locus.2.2.1
  have h2 := hK.scaled_div_pow_le hK.scale_j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.scale_j_pos.le (hK.prime_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem twice_prime_parameter_le {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) : 2 * K.prime_parameter_2 ≤ K.L := by
  have h1 := hK.bounded_complexity_polynomial_locus.2.2.1
  have h2 := hK.scaled_div_pow_le hK.scale_j_pos.le (show 13 < 60 by norm_num)
  have h3 := hK.bounded_complexity_polynomial_locus.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.scale_j_pos.le (hK.prime_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem scale_length_le_major_scale {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) : K.L ≤ K.J :=
  div_le_self hK.scale_j_pos.le (hK.one_le_relation_prime_pow 13)

theorem polynomial_subspace_smul_pow {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (scaled_det_eq_of_mem_span : SmallHeightProjectorCriteria K) {c : ℕ} (y : A.M.F)
    (hy : K.sequence_level_condition (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.wit_100 (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine scaled_det_eq_of_mem_span.low _ _ (scaled_det_eq_of_mem_span.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hundred_le_Q; omega) (by omega)

theorem eventually_prime_place_bound (prime_weight_estimate_2 : finite_type_prime_condition) {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.ScaleSeparationBounds_1) (scaled_det_eq_of_mem_span : SmallExceptionLaws K.S) (partial_derivative_relations : ScaledRoundingBounds K dep τ) (R : finite_matrix_family_condition K dep τ) (x : prime_place_data K dep) :
    K.S.hol_101 K.μ fun P => (x.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 x.2) + K.prime_parameter_2 ≤
        hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      orbit_approximation (X := A.X P.1) R.Z ((A.exi_101 P.1).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
        (theta_addition_condition_of_plane_curve (transfer_exponent (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) (scaled_filtration_equivariant_le K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (partial_derivative_relations.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1)).2.1
    have mul_vec_mem_kernel : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have eva_108 : scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1) ≠ scaled_filtration_equivariant_le K dep x.1 x.2 := by
      intro h
      have := (partial_derivative_relations.generator_index_injective _ _ _ _ hi1 mul_vec_mem_kernel h).2
      omega
    have h_loc_20196 : exponent_vector_bound.int (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) = exponent_vector_bound.int (scaled_filtration_equivariant_le K dep x.1 x.2) :=
      (partial_derivative_relations.kind.1 _ _).trans (partial_derivative_relations.kind.1 _ _).symm
    have weight_difference_bound : hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 x.2) + 2 * K.prime_parameter_2 ≤
        hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [partial_derivative_relations.vanishing_order_eq_affine _ _ mul_vec_mem_kernel, partial_derivative_relations.vanishing_order_eq_affine _ _ hi1]
      have := twice_prime_parameter_le hK
      push_cast
      linarith
    have e1 : (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1), j)) =
        weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => partial_derivative_relations.index_eq_weighted_monomial _ _ j hx
    have e0 : (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep x.1 x.2, j)) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension x.1) x.2 :=
      funext fun j => partial_derivative_relations.index_eq_weighted_monomial _ _ j (Nat.le_of_succ_le hx)
    have hint : weight_vector_condition (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact partial_derivative_relations.successive_measure_bounds x.1 x.2
    exact scaled_det_eq_of_mem_span.mono (prime_weight_estimate_2 K hK R.Z (hom_100 K dep) _ _ (relation_witness_weight K dep τ) R.yp R.finite_index_condition_3
      (fun δ => (partial_derivative_relations.size δ).2) partial_derivative_relations.card.1 eva_108 h_loc_20196 weight_difference_bound R.local_section_value_2.1 R.local_section_value_2.2 hint) le_rfl
      fun P _ h _ => h
  · exact scaled_det_eq_of_mem_span.mono (scaled_det_eq_of_mem_span.of_forall (q := fun _ => True) fun _ _ => trivial) hK.first_scale_nonneg
      fun _ _ _ h => absurd h hx

end prime_cardinality_condition

open prime_cardinality_condition in
theorem finite_system_estimate : core_integrality := by
  intro arithmetic_bound_condition_2 transfer finite_family_eq nnreal_estimate prime_weight_estimate_2 A n ι _ _ K dep τ hN hS R nonneg_of_nonneg_on_cuts M h_arg_14387 hM hMb
  have scaled_det_eq_of_mem_span := arithmetic_bound_condition_2 K.S
  have partial_derivative_relations := finite_family_eq K dep τ hN hS
  have mk := nnreal_estimate K hN
  have hμ := hN.first_scale_nonneg
  have hlo_200 := hN.prime_density_constant.1
  have h_loc_14564 := hN.prime_density_constant_le
  have h_loc_22189 := scaled_det_eq_of_mem_span.all (Finset.univ : Finset (prime_place_data K dep)) K.μ _
    fun x _ => eventually_prime_place_bound prime_weight_estimate_2 hN scaled_det_eq_of_mem_span partial_derivative_relations R x
  have h_loc_18606 := scaled_det_eq_of_mem_span.all (Finset.range K.j₀) (K.S.prime_density_constant + K.S.prime_density_constant)
    (fun l P => A.B.homogeneous_gradient_estimate P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.homogeneous_gradient_estimate P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.weighted_product_bound_2.2.2 l (Finset.mem_range.1 hl).le).1
      have h_loc_16597 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hundred_le_Q; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have h_loc_8585 := mk.low _ _ h_loc_16597 (Nat.pow_le_pow_right hQ (by norm_num))
      exact scaled_det_eq_of_mem_span.and
        (scaled_det_eq_of_mem_span.mono (transfer K.S _ _ (polynomial_subspace_smul_pow hN mk _ hU le_rfl) h_loc_8585).2.2 le_rfl
          fun _ _ h => h.1)
        (scaled_det_eq_of_mem_span.mono (transfer K.S _ _ (polynomial_subspace_smul_pow hN mk _ h_loc_16597 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.wit_100 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.weighted_product_bound_2.2.2 0 (Nat.zero_le _)).1
    rw [R.weighted_product_bound_2.1] at h0
    exact polynomial_subspace_smul_pow hN mk _ h0 (by norm_num)
  have h_loc_2340 := scaled_det_eq_of_mem_span.all nonneg_of_nonneg_on_cuts.toFinset K.S.prime_density_constant
    (fun ω P => A.B.homogeneous_gradient_estimate P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => scaled_det_eq_of_mem_span.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.lie_representation ω).1 (hN.one_le_q_pow 200))).2.2 le_rfl fun _ _ h => h.1
  have h_loc_21147 := scaled_det_eq_of_mem_span.depth M (K.Q * K.J) hM hMb
  have projective_residue_value_3 := scaled_det_eq_of_mem_span.and (scaled_det_eq_of_mem_span.and (scaled_det_eq_of_mem_span.and h_loc_22189 h_loc_18606) h_loc_2340) h_loc_21147
  have h_loc_1906 := hN.prime_pow_pos 15
  have hU : ((Finset.univ : Finset (prime_place_data K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast partial_derivative_relations.card.2.1
  have h_loc_3705 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.base_pow_mono (show 1 ≤ 15 by norm_num)
  have h_le_3344 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.prime_pow_pos 2]) (hN.mul_pow_le_of_mul_le (show 2 < 15 by norm_num))
  have hC : (nonneg_of_nonneg_on_cuts.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le nonneg_of_nonneg_on_cuts).trans h_arg_14387) h_loc_3705
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have h_le_6143 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.base_pow_mono (show 1 ≤ 20 by norm_num))
      hN.scale_j_pos.le).trans hN.pow_mul_scale_le
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC h_loc_14564 hlo_200 h_loc_1906.le
  have matrix_submodule_bound_combined : ((Finset.range K.j₀).card : ℝ) * (K.S.prime_density_constant + K.S.prime_density_constant) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.prime_density_constant + K.S.prime_density_constant)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.prime_pow_pos 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right h_le_3344 hμ
  have integral_base_of_positive_level : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.hundred_le_scale_1]) h_loc_3705) hμ
  have h_loc_18083 := mul_le_mul_of_nonneg_right (hN.mul_pow_le_of_mul_le (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, h_loc_542⟩, hPc⟩, h_loc_13041⟩ := scaled_det_eq_of_mem_span.exists_of_small_exception projective_residue_value_3 (hN.lt_card_of_cons_linear_independent (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.residue_polynomial_1 := (K.S.hP P hP).2
  have h_lt_1202 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have h_mem_2075 := prime_parameter_add_residue_le hN
  have h_loc_1625 := scale_length_le_major_scale hN
  have hzJ := hN.bounded_complexity_polynomial_locus.2.2.1
  have hzs := hN.bounded_complexity_polynomial_locus.1
  have hpos : 0 ≤ (K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_lt_1202.le
  have hhi : (⌊(K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.prime_parameter_2 :=
    (le_div_iff₀ h_lt_1202).1 (Nat.floor_le hpos)
  have hlo : K.L - K.prime_parameter_2 <
      ((⌊(K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_lt_1202).1 (Nat.lt_floor_add_one _)
  have h_lt_203 : 0 < ⌊(K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_lt_1202).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.exists_group_factorization P hP).2, h_lt_203, by linarith, hhi, fun β i hi => ?_,
      fun l hl => h_loc_542 l (Finset.mem_range.2 hl)⟩, h_loc_13041,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (partial_derivative_relations.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1)
  have weight_difference_bound : (⌊(K.L - K.prime_parameter_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      hom_100 K dep (scaled_filtration_equivariant_le K dep β i) + K.prime_parameter_2 ≤ hom_100 K dep (scaled_filtration_equivariant_le K dep β (i + 1)) := by
    rw [partial_derivative_relations.vanishing_order_eq_affine β i hi1.le, partial_derivative_relations.vanishing_order_eq_affine β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ weight_difference_bound (by linarith)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
