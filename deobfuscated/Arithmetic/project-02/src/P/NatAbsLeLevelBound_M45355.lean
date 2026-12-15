import P.IsTermBinaryApply_M75401

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 FiniteMatrix_1
open ValuedFieldExtensions_5.RingExpr (valuation_constant valuation_scale exists_finite_valuation_neighborhood)

namespace FiniteMatrices_2

section

variable {g J : ℕ} (κ : exponent_vector_bound g J)

theorem coordinate_degree_card_pos (j : ℕ) : 0 < κ.m j := by
  unfold exponent_vector_bound.m
  split_ifs <;> omega

theorem nat_abs_le_level_bound (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold exponent_vector_bound.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem alpha_mem_unit_interval : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold exponent_vector_bound.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem mul_alpha_eq_cast : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold exponent_vector_bound.α
  push_cast
  field_simp

theorem valuation_bound_of_transcendental_ratio : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := alpha_mem_unit_interval κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast coordinate_degree_card_pos κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, exponent_vector_bound.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem scaled_z_is_integer : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (coordinate_degree_card_pos κ i) (nat_abs_le_level_bound κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (coordinate_degree_card_pos κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := mul_alpha_eq_cast κ
  push_cast at h' ⊢
  rw [← h, ← h', exponent_vector_bound.z]
  ring

end

variable {P : Type} [Pol_100 P] {V : P → Type} (al : PolynomialPullbackAxioms) (local_congruence_of_intertwining : RationalSpanRules) (tr : PolynomialBoundPullback) (mm : projective_image_intermediate_field_condition) (transport_cartan_weight : rational_adjoint_span_of_weights)
  {S : P → ValuativeRankOneBounds}

include al mm transport_cartan_weight in
theorem rational_adjoint_span_bound {r s M w : P → ℕ} (hr : SublatticeShiftAndTailConditions r) (hs : SublatticeShiftAndTailConditions s) (hM : SublatticeShiftAndTailConditions M) (hw : SublatticeShiftAndTailConditions w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (Mat_100 V fun π τ => valuation_constant τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      Mat_100 V fun π τ => valuation_scale τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (subgroup_growth_condition.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      transport_cartan_weight _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem even_four_point_integer_mul {f} {c : P → ℝ} (hf : EvenFourPointInequality V f) (hc : SublatticeShiftAndTailConditions c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    EvenFourPointInequality V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem even_four_point_genus_mul {f} (hS : SublatticeShiftAndTailConditions S) (hf : EvenFourPointInequality V f) : EvenFourPointInequality V fun π τ => (2 * (S π).g - 2) * f π τ :=
  even_four_point_integer_mul tr hf (((SublatticeShiftAndTailConditions.const 2).bounded_sum_absolute_value_mul (exists_product_coeff_of_bounded_degree hS).derivation_valuation_bound_mono).bounded_sum_absolute_value_sub (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, FiniteScaleParameters (V π) (S π)) (hS : SublatticeShiftAndTailConditions S)

include al local_congruence_of_intertwining tr hS

theorem mapped_coordinate_power_bound {n : P → ℕ} (hn : SublatticeShiftAndTailConditions n) :
    EvenFourPointInequality V fun π τ => coordinate_pow_mem_of_homogeneous_system τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (local_congruence_of_intertwining.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => arithmetic_function_family_of_intertwining ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (subgroup_growth_condition.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : SublatticeShiftAndTailConditions fun π => (q π : ℕ) := (hn.comp hρ).hei_100 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := subgroup_growth_condition.fin ((residue_approximation_of_discrete_norm hS).comp hρ)
  refine (local_congruence_of_intertwining.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => arithmetic_function_family_of_intertwining ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((subgroup_growth_condition.fin hq).subgroup_growth_imp (subgroup_growth_condition.fin ((exists_transformed_matrix_data hS).comp hρ))).witt_filtration_finset_prod ((subgroup_growth_condition.fin hq).subgroup_growth_imp (fs.witt_filtration_finset_prod fs)))
    fun _ _ ρ' h_loc_17569 σ => local_congruence_of_intertwining.atom (al.det (hq.comp h_loc_17569) fun _ _ h_arg_1510 _ j => ?_)).1
  simp only [Matrix.of_apply, arithmetic_function_family_of_intertwining, FiniteScaleParameters.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm transport_cartan_weight

theorem even_four_point_indexed_evaluation {J : P → ℕ} (blo_104 : SublatticeShiftAndTailConditions J) (x : ∀ π, Fin (S π).g × exponent_vector_bound (S π).g (J π)) :
    EvenFourPointInequality V fun π τ => ((z π).map τ.φ).exponent_coordinate_weight (J π) τ.v (x π) := by
  have h1 := mapped_coordinate_power_bound al local_congruence_of_intertwining tr z hS (SublatticeShiftAndTailConditions.const 1)
  have h2 := mapped_coordinate_power_bound al local_congruence_of_intertwining tr z hS (exists_transformed_matrix_data hS)
  have complex_sequence_estimate := blo_104.add (SublatticeShiftAndTailConditions.const 1)
  have d {w : P → ℕ} (hw : SublatticeShiftAndTailConditions w) (A) :=
    (rational_adjoint_span_bound al mm transport_cartan_weight (bounded_sum_absolute_value_dim hS hw) (residue_approximation_of_discrete_norm hS) (matrix_family_bounded_sum hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := even_four_point_specialization al local_congruence_of_intertwining tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : EvenFourPointInequality V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (local_congruence_of_intertwining.mul (local_congruence_of_intertwining.mul (local_congruence_of_intertwining.mul (local_congruence_of_intertwining.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (bounded_sum_initial_index hS) fun π => ((z π).c (x π).1).B)) (d (bounded_sum_first_dimension hS) fun π => ((z π).c (x π).1).C))
      (d (bounded_sum_combined_index hS) fun π => ((z π).c (x π).1).D)) (d (bounded_sum_affine_indices hS) fun π => ((z π).c (x π).1).E))
  have curve_point_vanishing_of_fiber_hypotheses : EvenFourPointInequality V fun π τ => local_component_lifting τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (local_congruence_of_intertwining.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have integer_ring_criterion_of_saturation := tr.smul (c := fun π => (x π).2.α) _ curve_point_vanishing_of_fiber_hypotheses ((SublatticeShiftAndTailConditions.const 1).bounded_absolute_sum_of_le fun π =>
    abs_le.2 ⟨by linarith [(alpha_mem_unit_interval (x π).2).1], (alpha_mem_unit_interval _).2⟩) complex_sequence_estimate fun π => ⟨by omega, _, mul_alpha_eq_cast _⟩
  have curve_point_bound_of_auxiliary_bounds := tr.smul (c := fun π => 3 * (x π).2.z) _ curve_point_vanishing_of_fiber_hypotheses
    (((SublatticeShiftAndTailConditions.const 3).mul (bounded_sum_absolute_value_dim hS (.const 2))).derivation_valuation_bound_mono.bounded_absolute_sum_of_le fun π => valuation_bound_of_transcendental_ratio _)
    ((complex_sequence_estimate.pow (.const 2)).mul complex_sequence_estimate.counting_profile_condition_factorial) fun π => ⟨by positivity, scaled_z_is_integer _⟩
  have valuation_extension_of_approximation := even_four_point_wronskian al local_congruence_of_intertwining tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) complex_sequence_estimate
    fun π => nat_abs_le_level_bound _
  exact tr.add (tr.add (even_four_point_genus_mul tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 integer_ring_criterion_of_saturation)) h2) h1)) curve_point_bound_of_auxiliary_bounds)
    (even_four_point_integer_mul tr (tr.add c2 valuation_extension_of_approximation) (is_term_binary_apply hS).derivation_valuation_bound_mono fun π => ⟨(S π).A, by simp⟩)

theorem even_four_point_absolute_value {J : P → ℕ} (blo_104 : SublatticeShiftAndTailConditions J) : EvenFourPointInequality V fun π τ => ((z π).map τ.φ).height_constant (J π) τ.v :=
  have d := bounded_sum_absolute_value_dim hS (SublatticeShiftAndTailConditions.const 2)
  tr.min (even_four_point_genus_mul tr hS (mapped_coordinate_power_bound al local_congruence_of_intertwining tr z hS (exists_transformed_matrix_data hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).exponent_coordinate_weight (J π) τ.v x)
      ((subgroup_growth_condition.fin (exists_product_coeff_of_bounded_degree hS)).witt_filtration_finset_prod ((subgroup_growth_condition.fin (d.add (.const 1))).witt_filtration_finset_prod
        (((subgroup_growth_condition.fin d).subgroup_growth_imp (subgroup_growth_condition.fin (blo_104.add (.const 1)))).witt_filtration_finset_prod (subgroup_growth_condition.fin (blo_104.add (.const 2))))))
      fun _ _ ρ hρ x => even_four_point_indexed_evaluation al local_congruence_of_intertwining tr mm transport_cartan_weight (fun π => z (ρ π)) (hS.comp hρ) (blo_104.comp hρ) x)

end FiniteMatrices_2

open FiniteMatrices_2 in
theorem intermediate_polynomial_bound_holds_1 : intermediate_polynomial_bound_4 := fun al local_congruence_of_intertwining tr mm transport_cartan_weight _ _ _ S z _ hS blo_104 =>
  tr.sub (tr.add
    (even_four_point_integer_mul tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (even_four_point_absolute_value al local_congruence_of_intertwining tr mm transport_cartan_weight z hS blo_104)
      (((coordinate_field_condition_matrix hS).derivation_valuation_bound_mono.bounded_sum_absolute_value_mul ((coordinate_field_condition_matrix hS).derivation_valuation_bound_mono.bounded_sum_absolute_value_sub (.const 1))).bounded_sum_absolute_value_div_const 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (rational_adjoint_span_bound al mm transport_cartan_weight (bounded_sum_absolute_value_dim hS (coordinate_field_condition_matrix hS)) (residue_approximation_of_discrete_norm hS) (bounded_sum_auxiliary_parameter hS) (coordinate_field_condition_matrix hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).coordinate_values).1))
    (tr.log (rational_adjoint_span_bound al mm transport_cartan_weight (exists_product_coeff_of_bounded_degree hS) (residue_approximation_of_discrete_norm hS) (bounded_sum_first_parameter hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end w_arith.EffectiveForm_1
