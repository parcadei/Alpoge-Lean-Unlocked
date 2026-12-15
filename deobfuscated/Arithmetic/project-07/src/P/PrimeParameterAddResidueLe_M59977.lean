import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prime_parameter_add_residue_le {K : BlockMatrixModel d n} (hK : K.ScaleSeparationBounds_1) : K.prime_parameter_2 + K.S.residue_polynomial_1 ≤ K.L := by
  have h1 := hK.bounded_complexity_polynomial_locus.2.2.1
  have h2 := hK.scaled_div_pow_le hK.scale_j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.scale_j_pos.le (hK.prime_pow_pos 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem scale_length_le_major_scale {K : BlockMatrixModel d n} (hK : K.ScaleSeparationBounds_1) : K.L ≤ K.J :=
  div_le_self hK.scale_j_pos.le (hK.one_le_relation_prime_pow 13)

theorem weighted_coordinate_minor_bounds {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.ScaleSeparationBounds_1) (partial_derivative_relations : ScaledRoundingBounds K dep τ)
    (R : finite_matrix_family_condition K dep τ) (β : FilteredNilpotentGenerators dep) (i : ℕ) (hi : i + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    K.WeightedCoordinateMinorBounds R.Z (hom_100 K dep) (scaled_filtration_equivariant_le K dep β (i + 1)) (scaled_filtration_equivariant_le K dep β i) (relation_witness_weight K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (partial_derivative_relations.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
  have mul_vec_mem_kernel : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.finite_index_condition_3, fun δ => (partial_derivative_relations.size δ).2, partial_derivative_relations.card.1, ?_, ?_, R.local_section_value_2.1, R.local_section_value_2.2, ?_, partial_derivative_relations.sum.2.1⟩
  · intro h
    have := (partial_derivative_relations.generator_index_injective β β (i + 1) i hi1 mul_vec_mem_kernel h).2
    omega
  · rw [partial_derivative_relations.vanishing_order_eq_affine β i mul_vec_mem_kernel, partial_derivative_relations.vanishing_order_eq_affine β (i + 1) hi1]
    have h1 := prime_parameter_add_residue_le hK
    have h2 := hK.bounded_complexity_polynomial_locus.2.1
    push_cast
    linarith
  · have e1 : (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep β (i + 1), j)) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1) :=
      funext fun j => partial_derivative_relations.index_eq_weighted_monomial β (i + 1) j hi
    have e0 : (fun j => relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep β i, j)) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i :=
      funext fun j => partial_derivative_relations.index_eq_weighted_monomial β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact partial_derivative_relations.successive_measure_bounds β i
end

theorem finite_system_estimate : core_integrality := by
  intro logarithmic_bound_data finite_family_eq nnreal_estimate prime_weight_estimate_2 A d n ι _ _ K dep τ hK hS R nonneg_of_nonneg_on_cuts M h_arg_14387 hM hMb
  obtain ⟨-, -, -, -, -, -, -, prime_natural_bound, prime_arithmetic_bound, prime_finset_condition_holds_1, prime_modular_criterion_1, prime_residue_condition_holds_14, -, modular_exponential_criterion, -⟩ := logarithmic_bound_data.exists_uniform_growth_constants
  obtain ⟨-, -, -, transfer, -⟩ := logarithmic_bound_data.rep
  have hN := hK.num
  have partial_derivative_relations := finite_family_eq K dep τ hN hS
  have scaled_det_eq_of_mem_span := nnreal_estimate K hN
  have hμ := hN.first_scale_nonneg
  have h_loc_22189 := prime_finset_condition_holds_1 K.S (Finset.univ : Finset (prime_place_data K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 x.2) + K.prime_parameter_2 ≤ hom_100 K dep (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → orbit_approximation (A := A) (q := P) R.Z ((A.pl P).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1))
          (v (scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (scaled_filtration_equivariant_le K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1)
      · exact prime_natural_bound K.S _ _ _ _ (prime_weight_estimate_2 K hK R.Z (hom_100 K dep) _ _ (relation_witness_weight K dep τ) R.yp
          (weighted_coordinate_minor_bounds hN partial_derivative_relations R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact prime_natural_bound K.S 0 _ _ _ (prime_residue_condition_holds_14 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.wit_100 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine scaled_det_eq_of_mem_span.low _ _ (scaled_det_eq_of_mem_span.smul (K.Q ^ 24) 1 R.y₀ R.representation_data.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num)
  have h_loc_2340 := prime_finset_condition_holds_1 K.S nonneg_of_nonneg_on_cuts.toFinset K.S.prime_density_constant
    (fun ω P => A.homogeneous_gradient_estimate P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => prime_natural_bound K.S _ _ _ _
      (transfer K.S _ _ hy₀ (scaled_det_eq_of_mem_span.low 1 _ (R.lie_representation_data ω).1 (hN.one_le_q_pow 60))) le_rfl fun P _ h => h.1
  have h_loc_21147 := modular_exponential_criterion K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have projective_residue_value_3 := prime_arithmetic_bound K.S _ _ _ _ (prime_arithmetic_bound K.S _ _ _ _ h_loc_22189 h_loc_2340) h_loc_21147
  have hU : ((Finset.univ : Finset (prime_place_data K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast partial_derivative_relations.card.2.1
  have h_loc_1906 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.base_pow_mono (show 1 ≤ 15 by norm_num)
  have hC : (nonneg_of_nonneg_on_cuts.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le nonneg_of_nonneg_on_cuts).trans h_arg_14387) h_loc_1906
  have h_loc_20573 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.base_pow_mono (show 1 ≤ 20 by norm_num)
  have h_le_6143 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right h_loc_20573 hN.scale_j_pos.le).trans hN.pow_mul_scale_le
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_scale_1]) hμ
  have h_loc_14416 := mul_le_mul_of_nonneg_right hU hμ
  have h_le_1259 := mul_le_mul hC hN.prime_density_constant.2.1 hN.prime_density_constant.1 (hN.prime_pow_pos 15).le
  have h_loc_18083 := mul_le_mul_of_nonneg_right (hN.mul_pow_le_of_mul_le (show 15 < 60 by norm_num)) hμ
  have h_loc_5460 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.prime_pow_pos 15).le hμ
  obtain ⟨q, hq, ⟨h_mem_1460, h_loc_1915⟩, h_loc_19743, -⟩ := prime_modular_criterion_1 K.S _ _ projective_residue_value_3 (hN.lt_card_of_cons_linear_independent (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.residue_polynomial_1 := (K.S.hP q hq).2
  have h_lt_1202 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_mem_2075 := prime_parameter_add_residue_le hN
  have h_loc_9480 := hN.bounded_complexity_polynomial_locus.2.1
  have hzJ := hN.bounded_complexity_polynomial_locus.2.2.1
  have h_loc_1625 := scale_length_le_major_scale hN
  have hpos : 0 ≤ (K.L - K.prime_parameter_2) / Real.log (q : ℕ) := div_nonneg (by linarith) h_lt_1202.le
  have hhi : (⌊(K.L - K.prime_parameter_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.prime_parameter_2 :=
    (le_div_iff₀ h_lt_1202).1 (Nat.floor_le hpos)
  have hlo : K.L - K.prime_parameter_2 < ((⌊(K.L - K.prime_parameter_2) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_lt_1202).1 (Nat.lt_floor_add_one _)
  have h_lt_203 : 0 < ⌊(K.L - K.prime_parameter_2) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_lt_1202).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.prime_parameter_2) / Real.log (q : ℕ)⌋₊, ⟨hq, h_lt_203, by linarith, hhi, fun β i hi => ?_⟩, h_loc_19743,
    fun ω hω => h_loc_1915 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (partial_derivative_relations.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1)
  have weight_difference_bound : (⌊(K.L - K.prime_parameter_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + hom_100 K dep (scaled_filtration_equivariant_le K dep β i) + K.prime_parameter_2 ≤
      hom_100 K dep (scaled_filtration_equivariant_le K dep β (i + 1)) := by
    rw [partial_derivative_relations.vanishing_order_eq_affine β i hi1.le, partial_derivative_relations.vanishing_order_eq_affine β (i + 1) hi1]
    push_cast
    linarith
  exact h_mem_1460 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ weight_difference_bound (by linarith [hN.bounded_complexity_polynomial_locus.1])

end w_arith.E.RationalUltrascale
