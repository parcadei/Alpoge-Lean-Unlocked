import P.IntegralFieldRealization_M12698
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem exists_uniform_scale_step_constants {E q h h₁ A W n : ℝ} (decode_assignment : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (eventually_zero_of_wronskian_eq_zero : 0 ≤ W) (n0 : 0 ≤ n)
    (prime_power_coordinate_2 : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (gc : conjugate_lift_and_filtered_expansion) {M c2 : ℕ} (M0 : 0 < M) (h_loc_9582 : 8 ∣ M)
    (ih : ∀ a < g, valuation_pair_condition_2 a r M (fun _ _ _ => True) ∧ level_action_with_cyclotomic_multiplier a M)
    (d2 : ∀ (X : ℝ) (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, 2 ≤ X →
      TorusCoordinateRealization M T k y → witt_coordinate_bound_3 X T → ∃ g₀ < g, ∃ (T₀ : WittCoordinateLift (g₀ + r)) (admissible_subobject : Sub r) (k₀ : Equ_100) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ TorusCoordinateRealization M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      OrthogonalMatrixSplitting admissible_subobject ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_loc_7208 𝔲 (Y : ℝ), OrthogonalMatrixSplitting 𝔲 → σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' →
      F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g₀ r) (is_admissible_matrix.co M) σ T₀ h_loc_7208 → bounded_lift_relation (𝔲 ⊔ admissible_subobject) Y h_loc_7208 T₀ → bounded_lift_relation 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y y', OrthogonalMatrixSplitting 𝔲 → TorusCoordinateRealization M T k y →
      TorusCoordinateRealization M T' k y' → witt_coordinate_bound_3 A T' →
      DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T'))) (ht y / A + A ^ c) ∨ bounded_lift_relation 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := norm_exp_partial_sum_le c0 g
  obtain ⟨q, hq⟩ := norm_exp_partial_sum_le (fun a => Fintype.card (is_admissible_complex_matrix a r M) ^ 2) g
  have pE := IntegralFieldRealization.analytic_at_matrix_of.pow c2
  have ad_mul_vec_decomposition := (((((IntegralFieldRealization.const q).add IntegralFieldRealization.tendsto_of_flat_valuation_transfer).pow 2).mul (pE.pow 4)).mul IntegralFieldRealization.analytic_at_matrix_of).pow c1
  obtain ⟨c, hc⟩ := ((IntegralFieldRealization.tendsto_of_flat_valuation_transfer.add ((pE.pow 3).mul ad_mul_vec_decomposition)).add (IntegralFieldRealization.const M)).add ((IntegralFieldRealization.analytic_at_matrix_of.add ad_mul_vec_decomposition).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' bounded_complexity_of_uniform_implication => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have decode_assignment : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have root_pairing_trichotomy_2 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ decode_assignment)))
  have hn := fun h₁ n => exists_uniform_scale_step_constants (h₁ := h₁) (n := n) decode_assignment q0 (ht_nonneg_of_number_field y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans root_pairing_trichotomy_2) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc root_pairing_trichotomy_2 hn
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ A' ^ c1 := by positivity
  have singleton_height_bound_iff : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have polynomial_differentiation_condition_1 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have frame_residual := div_nonneg (ht_nonneg_of_number_field y) (zero_le_two.trans A2)
  refine differential_height_data_mono (differential_height_add wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (differential_height_of_local (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := find_le_of_exists_le le
  have := exists_extension_matrix_data (IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))))
  obtain ⟨a, integral_projection_criterion, T₀, admissible_subobject, k₀, _, y₀, h_le_7118, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({galois_equivariant_correspondence_growth.dou_100 M} ∪ Set.range (definable_coordinate_bounds (is_admissible_matrix.co M T'))))
    (fun i => ⟨definable_coordinate_bounds (is_admissible_matrix.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ bounded_complexity_of_uniform_implication
  obtain ⟨S, hS, power_series_ideal_1⟩ := lie_102 h_le_7118 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (conjugate_coordinate_estimate h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans decode_assignment))
  have pro_100 : ∀ {O σ}, preserves_tagged_data O σ → O.valuation (M : ℂ) = 1 → (definable_coordinate_bounds (is_admissible_matrix.co M T') = fun i => σ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) →
      σ.symm (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M ∧ ∀ i, σ.symm (definable_coordinate_bounds (is_admissible_matrix.co M T') i) = definable_coordinate_bounds (is_admissible_matrix.co M T) i := fun i v e =>
    ⟨double_pair_locus_eq (preserves_tagged_data_symm i) M0 h_loc_9582 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine differential_height_data_mono (differential_height_of_finite_cover wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, preserves_tagged_data O σ ∧
      (definable_coordinate_bounds (is_admissible_matrix.co M T') = fun i => σ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => differential_height_of_local ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg_of_number_field y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := pro_100 i₂ v₂ e₂
    obtain ⟨h_loc_7208, -, -, exists_alg_equiv_of_fixed_values⟩ := gc a r M M0 (ih a integral_projection_criterion).2 σ₂.symm (automorphism_fixes_double_pair_locus M0 z₂) T₀ h₀.1
    have aeval_tower_eq_eval_map : ∀ i, definable_coordinate_bounds (is_admissible_matrix.co M h_loc_7208) i = σ₂.symm (y₀ i) := fun i => by rw [coordinate_estimate_eq exists_alg_equiv_of_fixed_values.2.2, commutator_expansion_quotient, h₀.2.2]
    obtain ⟨K, complex_function_space, h_loc_24946, transform_generated_degree, map_affine_points⟩ := coordinate_reduction_hom k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨power_series_ideal_1 σ fun a ha => hσ a (le ha), power_series_ideal_1 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := mul_vec_mem_of_mem_adjoin σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := exists_extension_matrix_data K
    obtain ⟨B, hB⟩ := hc0 a integral_projection_criterion A' root_pairing_trichotomy_2
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a integral_projection_criterion.le)
    rcases (hB (𝔲 ⊔ admissible_subobject) h_loc_7208 T₀ K (fun i => ⟨_, map_affine_points (.inr i)⟩) (fun i => ⟨_, map_affine_points (.inl i)⟩) (orthogonal_splitting_sup hu hu₁)
      ⟨exists_alg_equiv_of_fixed_values.2.1, h_loc_24946 hT.2.1, fun i => (aeval_tower_eq_eval_map i).symm⟩ ⟨h₀.1, h_loc_24946 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine differential_height_data_mono (((wt k).2.2.2 K _ _ (S.card * S.card) h_loc_24946).2 (transform_generated_degree.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [aeval_tower_eq_eval_map, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact conjugate_coordinate_estimate h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a integral_projection_criterion.le)
    · refine absurd (bounded_lift_relation_mono (tr σ₂.symm T h_loc_7208 𝔲 _ hu z₂ ⟨hT'.1, hT.1, homogeneous_of_coordinate_eq ?_⟩ exists_alg_equiv_of_fixed_values (bounded_lift_relation_mono n up)) ?_) nb
      · rw [commutator_expansion_quotient]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, power_series_ideal_1 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := agree_on_adjoin σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(pro_100 i v e).1.trans (pro_100 i₁ v₁ e₁).1.symm, ((pro_100 i v e).2 j).trans ((pro_100 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem valuation_bound_of_eight_le (h0 : integral_differential_tensor_lattice) : galois_equivariant_correspondence_growth.number_field_valuation_bound_6 := by
  intro lw wt gc good d1 d2 norm_leading_coeff_mul_le pow_100 g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine supported_mono_of_le (polynomial_backward_orbit_and (polynomial_backward_orbit_and (lw g) (polynomial_backward_orbit_and (d2 g) (norm_leading_coeff_mul_le g))) (backward_orbit_bounded_forall _ g fun a ha => polynomial_backward_orbit_and (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, norm_leading_coeff_mul_le⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.exists_independent_descent⟩) d2
  obtain ⟨valuation_det_le_of_span, norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le r
  obtain ⟨cd, pow_100⟩ := pow_100 g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((IntegralFieldRealization.const q).add IntegralFieldRealization.tendsto_of_flat_valuation_transfer).mul IntegralFieldRealization.analytic_at_matrix_of
  obtain ⟨c, hc⟩ := ((p1.pow valuation_det_le_of_span).add (p1.pow cd)).add (((p1.pow cd).add IntegralFieldRealization.analytic_at_matrix_of).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have root_pairing_trichotomy_2 : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, norm_leading_coeff_mul_le⟩ := norm_leading_coeff_mul_le _ root_pairing_trichotomy_2
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have singleton_height_bound_iff : 0 ≤ (((q : ℝ) + 1) * A) ^ valuation_det_le_of_span := by positivity
  have polynomial_differentiation_condition_1 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have is_adjoint_weight_basis : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have frame_residual := ht_nonneg_of_number_field y
  rcases pow_100 _ root_pairing_trichotomy_2 T' k y' hT' with w | bounded_complexity_of_uniform_implication
  · have key : ∀ Q : ValuationSubring ℂ → Prop, DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧
        witt_lift_valuation_level_condition M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ valuation_det_le_of_span) →
        DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      differential_height_of_local (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => differential_height_data_mono (differential_height_of_cover wt h w fun O _ x =>
        (em (witt_lift_valuation_level_condition M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (conjugate_coordinate_estimate h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans root_pairing_trichotomy_2)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := norm_leading_coeff_mul_le 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => differential_height_data_mono (key (fun _ => True) (differential_height_data_mono h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => bounded_lift_relation_mono h (by linarith),
      r2.imp (key _) fun h => bounded_period_mono h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (witt_coordinate_bound_mono bounded_complexity_of_uniform_implication (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => differential_height_data_mono h (fun _ x => x.1) ?_) fun h => bounded_lift_relation_mono h (by linarith),
      .inr (bounded_period_mono (d1 _ 𝔲 hu T' hT'.1 bounded_complexity_of_uniform_implication) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left frame_residual (by linarith : 0 < A) (le_add_of_nonneg_left polynomial_differentiation_condition_1)
    linarith
end is_admissible_matrix.PointedDifferentialAlgebra
