import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace finite_prime_bound

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type}

theorem theta_condition_comp {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    theta_addition_condition_of_plane_curve (C := C) (ψ ∘ φ) = theta_addition_condition_of_plane_curve ψ ∘ theta_addition_condition_of_plane_curve φ := rfl

theorem theta_condition_id {σ C : Type} : theta_addition_condition_of_plane_curve (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : BlockMatrixModel A n) (dep : ι → ℕ)

def truncated_power_transform (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ) : FiniteRelationWitnesses K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (scaled_filtration_equivariant_le K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem truncated_power_transform_zero (u : ℤ) : truncated_power_transform K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [truncated_power_transform]
  | inr x => rfl

theorem truncated_power_transform_eq_coeffs (τ : ι → ℝ≥0) (u : ℤ) :
    truncated_power_transform K dep u (fun β => commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = transform_relation_coeffs K dep τ u := by
  funext v x
  cases x <;> rfl

theorem successor_index_left (β : FilteredNilpotentGenerators dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    scaled_filtration_equivariant_le K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem scaled_filtration_binomial_sum (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (v : FiniteRelationWitnesses K dep → ℤ)
    (β : FilteredNilpotentGenerators dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    truncated_power_transform K dep u c v (scaled_filtration_equivariant_le K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (scaled_filtration_equivariant_le K dep β k) := by
  cases i with
  | zero => simp [truncated_power_transform, scaled_filtration_equivariant_le]
  | succ j =>
    rw [successor_index_left β (by omega)]
    simp only [truncated_power_transform]
    simp only [hi, ↓reduceIte]

theorem scaled_filtration_exponent_comp [DecidableEq ι] (u : ℤ) (c : FilteredNilpotentGenerators dep → ℕ) (β : FilteredNilpotentGenerators dep)
    (hc : c β < K.Q ^ 13 + 1) :
    truncated_power_transform K dep u (c + Pi.single β 1) =
      transfer_exponent (scaled_filtration_equivariant_le K dep β (c β + 1)) (scaled_filtration_equivariant_le K dep β (c β)) u ∘ truncated_power_transform K dep u c := by
  funext v x
  have hr := successor_index_left (K := K) β hc
  simp only [Function.comp_apply, transfer_exponent]
  by_cases hx : x = scaled_filtration_equivariant_le K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, scaled_filtration_binomial_sum u c v β le_rfl hc.le, hr]
    simp only [truncated_power_transform, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_exists_120 : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FilteredNilpotentGenerators dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have eva_108 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [truncated_power_transform]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_exists_120.mpr h1, ↓reduceIte]
      · have h2 := mt h_exists_120.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem local_model_of_finite_prime_condition [Fintype ι] [DecidableEq ι] (h_arg_10292 : finite_prime_projector_condition) {K : BlockMatrixModel A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (exists_bihomogeneous_coordinates : ScaledRoundingBounds K dep τ) {q : Nat.Primes}
    (Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (int_109 : ∀ α, Loc (Z α))
    (exists_square_parameter_configuration : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) →
      orbit_approximation Z pt (theta_addition_condition_of_plane_curve (transfer_exponent (scaled_filtration_equivariant_le K dep β (i + 1)) (scaled_filtration_equivariant_le K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : FilteredNilpotentGenerators dep → ℕ), (∀ β, c β ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) → ∑ β, c β = N →
      orbit_approximation Z pt (theta_addition_condition_of_plane_curve (truncated_power_transform K dep u c)) (N * p) (N * δ) := by
  obtain ⟨local_valuation_transfer_of_variable_family, -, hcomp, -⟩ := h_arg_10292 Z pt int_109
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [truncated_power_transform_zero, theta_condition_id] using local_valuation_transfer_of_variable_family
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra szp_100
      push Not at szp_100
      simp [szp_100] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_loc_11045 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_le_71 : ∀ β', c₀ β' ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_loc_18630 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) := h_loc_18630 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (exists_bihomogeneous_coordinates.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
      omega
    have h_cont_63 := hcomp _ _ _ _ _ _ (ih c₀ h_le_71 h_loc_11045) (exists_square_parameter_configuration β (c₀ β) htop)
    rw [← theta_condition_comp, ← scaled_filtration_exponent_comp u c₀ β hQ, ← hsplit] at h_cont_63
    convert h_cont_63 using 1 <;> push_cast <;> ring

end finite_prime_bound

open finite_prime_bound in
theorem core_descent_holds : core_descent_1 := by
  intro h_arg_3960 h_arg_10292 A n ι _ _ K dep τ h_loc_17708 h_loc_8965 q Z pt u p δ int_109 hp hδ exists_square_parameter_configuration
  have exists_bihomogeneous_coordinates := h_arg_3960 K dep τ h_loc_17708 h_loc_8965
  obtain ⟨-, hmono, -, -⟩ := h_arg_10292 Z pt int_109
  have hN : ∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ K.Q ^ 15 :=
    calc ∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ ∑ _β : FilteredNilpotentGenerators dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (exists_bihomogeneous_coordinates.generators_mem_ker_of_span_eq _).2.1
      _ = Fintype.card (prime_place_data K dep) := by simp [prime_place_data, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := exists_bihomogeneous_coordinates.card.2.1
  have hN' : ((∑ β : FilteredNilpotentGenerators dep, commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_63 := local_model_of_finite_prime_condition h_arg_10292 exists_bihomogeneous_coordinates Z pt u int_109 (fun β i hi => exists_square_parameter_configuration β i hi) _
    (fun β => commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (fun _ => le_rfl) rfl
  rw [truncated_power_transform_eq_coeffs] at h_cont_63
  exact hmono _ _ _ _ _ h_cont_63 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace prime_family_finiteness_condition

variable {A : MaskedCoefficientBounds} {q : Nat.Primes}

theorem dist_scaled_local_images_le (m : ℕ) (y y' : A.M.F) :
    dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.exi_101 q).pairing_singleton_eq_integral y y') (Nat.cast_nonneg m)

theorem dist_scaled_action_le (g : configuration_permutation_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g • y)) :=
    (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • y) y ((A.exi_101 q).exists_fixed_tripotent_of_idempotent y)).1.symm.trans
      (congrArg (A.exi_101 q).exists_fixed_tripotent_of_idempotent (A.toNormalizedMeasureAction.permutation_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_scaled_local_images_le m (g • y) y

end prime_family_finiteness_condition

open prime_family_finiteness_condition in
theorem prime_field_core_property : core_reduction_condition_3 := by
  intro finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity finite_norm_bound_7 finset_spec_1 A n ι _ _ K dep τ hK hS R q m hG
  have h_loc_20273 := finite_family_eq K dep τ hK hS
  have h_loc_12706 := finset_card_eq K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have h_loc_15676 : ∀ α, K.prime_parameter_2 ≤ hom_100 K dep α := fun α => (h_loc_20273.size α).2
  have extended_function_family : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.Z (hom_100 K dep) R.finite_index_condition_3 h_loc_20273.card.1).1 h_loc_15676 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.mul_pow_le_geometric_moment (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_le_1898 : 1 ≤ K.eval_append_rename_right 60 := hK.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := finset_spec_1 K dep τ hK hS q R.Z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59) hloc (div_nonneg hK.analytic_component_size.1.le (hK.prime_pow_pos 20).le)
      (mul_nonneg hm (hK.scale_function_pos 59).le) hG.step
    have hB := (finite_norm_bound_7 R.Z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.field_range_le_of_ratios_generate q m) hL
    have h5 := real_identity K hK R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) (relation_witness_weight K dep τ) R.y₀ R.yp (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
      100 100 1 1 extended_function_family R.representation_data R.local_section_value_2.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_loc_12706.level_seven_fiber_relations]
    have hd : dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp)) (R.field_range_le_of_ratios_generate q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1)) :=
      (dist_scaled_local_images_le m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.eval_append_rename_right 59) = m * K.eval_append_rename_right 44 := by
      rw [mul_left_comm, hK.scale_pow_mul_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_le_3344 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.mul_pow_le_of_mul_le (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.eval_append_rename_right 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_le_3210 : K.eval_append_rename_right 44 ≤ K.lam :=
        (hK.weighted_valuation_bound (i := 0) (j := 44) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
      have h_le_2297 : K.eval_append_rename_right 60 ≤ K.lam :=
        (hK.weighted_valuation_bound (i := 0) (j := 60) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_le_3344 hK.eventually_lambda_pos.le
      linarith [hK.eventually_one_le_scale_1]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.pow_mul_div_pow K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.mul_pow_le_of_mul_le (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.analytic_component_size.1.le (by norm_num) (by linarith)
    refine (finite_norm_bound_7 R.Z (R.field_range_le_of_ratios_generate q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_loc_24055 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_loc_24055]
  ·
    intro g hoff
    have h_loc_23306 : CharZeroCoordinateData (R.Z ∘ Prod.map Sum.inl id) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl)) 0 :=
      w_arith.E.residue_measure_theorem.1 R.Z _ 0 R.finite_index_condition_3
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_loc_8715 : K.S.Inv_100 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((finite_type_eq K hK).2 _ (hom_100 K dep ∘ Sum.inl) h_loc_23306 h_loc_20273.card.2.1).1 (fun α => h_loc_15676 _) 10
        (by norm_num)
    have positive_matrix_family_data : weight_map_compatible id (K.exists_complementary_rank_minor (prime_place_data K dep)) (K.exists_complementary_rank_minor (prime_place_data K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g (R.Z ∘ Prod.map Sum.inl id)) (cont_diff_at_complex_linear_apply id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (measure_independence_eq K hK (R.Z ∘ Prod.map Sum.inl id) (K.exists_complementary_rank_minor (prime_place_data K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.exists_complementary_rank_minor (prime_place_data K dep)) g (coordinate_local_weight K dep τ) R.y₀ (K.eval_append_rename_right 60) 99 1 1
      (fun α => hloc _) h_loc_8203 positive_matrix_family_data R.left_representation
    have h3 := real_identity K hK (R.Z ∘ Prod.map Sum.inl id) (K.exists_complementary_rank_minor (prime_place_data K dep)) (coordinate_local_weight K dep τ) (coordinate_local_weight K dep τ)
      (g • R.y₀) R.y₀ (K.eval_append_rename_right 60) (K.eval_append_rename_right 60) 99 100 1 1 h_loc_8715 h2 R.left_representation (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.eval_append_rename_right 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_scaled_action_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := real_identity K hK R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) (exists_polynomial_circuit_coefficients K dep τ) R.y₀ R.y₀ (K.eval_append_rename_right 60) (K.eval_append_rename_right 60)
      100 100 1 1 extended_function_family R.representation_data R.representation_data (by norm_num) (by norm_num) hc
    have hN : 0 ≤ isi_100 R.y₀.exists_maximal_ideal_of_valuation := by
      have h := dist_nonneg (x := (A.exi_101 q).exists_fixed_tripotent_of_idempotent R.y₀) (y := ProjectiveKobayashiChain.o)
      rwa [Place_1.dist_basepoint_eq_filtration_value] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.bounded_complexity_polynomial_locus.1]
    unfold prime_place_condition_1 finite_matrix_family_condition.field_range_le_of_ratios_generate
    rw [Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * isi_100 R.y₀.exists_maximal_ideal_of_valuation) = (m * Real.log (q : ℕ)) * isi_100 R.y₀.exists_maximal_ideal_of_valuation := by ring
      _ ≤ K.L * isi_100 R.y₀.exists_maximal_ideal_of_valuation := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 + K.eval_append_rename_right 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.length_pos_1.le
      _ = K.L * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 + K.eval_append_rename_right 73 * K.J := by rw [mul_add, BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_le_1325 : K.eval_append_rename_right 73 ≤ K.lam :=
            (hK.weighted_valuation_bound (i := 0) (j := 73) (by norm_num)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
          have h_loc_9582 := hK.mul_pow_le_of_mul_le (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_loc_9582
          have h_le_2706 : K.eval_append_rename_right 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.eventually_lambda_pos]) hK.scale_j_pos.le
          linarith [h_loc_12706.all]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
