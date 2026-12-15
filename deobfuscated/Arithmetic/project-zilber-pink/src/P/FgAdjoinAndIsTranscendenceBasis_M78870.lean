import P.PeriodMapEqOfNormalized_M55184
import P.NaturalScalarFamilyCondition_M31695
import P.CentralizerCommuteImage_M18030
import P.ExistsSymplecticActionWithShift_M15912
import P.ExistsUniformValuationConstant_M11620
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_embedding_preserving_parameters (g r M : ℕ) : ∃ (m : ℕ) (I : ExtendedLieSubalgebraData g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : is_admissible_complex_matrix g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (is_admissible_complex_matrix g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem exists_nat_power_majorant {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem div_height_le_half_add_one {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have nhds_within_eq_of_generation_bounds : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : Equ_100} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem differential_height_data_mono (h : DifferentialHeightData k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : DifferentialHeightData k Q t' := fun S hS =>
  (h S fun v wed_100 => let ⟨O, a, b⟩ := hS v wed_100; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem differential_height_of_empty (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : DifferentialHeightData k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v wed_100 => let ⟨O, a, _⟩ := hS v wed_100; h O a, Finset.sum_empty]; positivity
theorem ht_nonneg_of_number_field {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def finite_feature_condition (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem finite_feature_condition.mono (h : finite_feature_condition H x w) (e : w ≤ w') : finite_feature_condition H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem finite_feature_condition.weight_pairing_pos (h : finite_feature_condition H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : finite_feature_condition H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem finite_feature_condition.mul (h : finite_feature_condition H x w) (h' : finite_feature_condition H y w') : finite_feature_condition H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem finite_feature_condition.exi_104 (h : finite_feature_condition H x w) : finite_feature_condition H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem finite_feature_condition.hol_100 (h : finite_feature_condition H x w) (h' : finite_feature_condition H y w') : finite_feature_condition H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.exi_104
theorem finite_feature_condition.pow (h : finite_feature_condition H x w) (n : ℕ) : finite_feature_condition H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem finite_feature_condition.fg_adjoin_and_is_transcendence_basis (h : finite_feature_condition H x w) (h' : finite_feature_condition H y w') : finite_feature_condition H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) exists_square_decomposition_of_quartic
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem finite_feature_condition.witt_filtration_finset_prod {ι : Type} (h : finite_feature_condition H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, finite_feature_condition H (f i) 1) : finite_feature_condition H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem height_tuple_le {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, finite_feature_condition H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, finite_feature_condition H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem conjugate_coordinate_estimate (h0 : integral_differential_tensor_lattice) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have normalized_coordinate_ratio : ∀ x : k, complex_vector_height ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], normalized_coordinate_ratio, normalized_coordinate_ratio] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem sta_101 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  comap_valuation_equiv _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem valuation_one_of_restriction {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (sta_101 e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem exists_uniformizer_and_valuation_decomposition {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, ord⟩ := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.eventually_norm_sub_fderiv_le_second_variable _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_comap_lt_one_iff_map_lt_one (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.residue_finrank_bound_of_degree _ O _ _).1 e.le) ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.residue_finrank_bound_of_degree _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, h_loc_21154, (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_comap_lt_one_iff_map_lt_one _ O _).1 h_loc_14093, fun x h => (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.residue_finrank_bound_of_degree _ O x π).1
    (homogeneous_relation_matrix _ ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_comap_lt_one_iff_map_lt_one _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem valuation_subspace_splitting : OrthogonalMatrixSplitting (valuation_subspace_2 r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem evaluation_transfer_of_complex_tuple (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (𝔲 : Sub r) {T T₁ : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (e : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) : arithmeticAction_1 γ.1 T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (arithmeticAction_1 γ.1 T) :=
  ((transfer_lie_bounds local_section_compatible l h ((l.analytic_matrix_condition_3 g r _ ((l.group_field_condition g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem witt_lie_lift_eq (l : ComplexMatrixIdentities) {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {p T : WittCoordinateLift (g + r)} (hp : p ∈ theta_coordinate_value_pow_four_transform g r) (h : T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p) :
    witt_lie_lift 𝔲 T = witt_lie_lift 𝔲 p := by
  have a := (((l.module_condition_1 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.module_condition_1 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_right p h)
  have b' := b.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.transform_subobject_le_lie l) le_sup_right) (sup_le (b'.transform_subobject_le_lie l) le_sup_right)
theorem witt_coordinate_bound_mono_1 (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {X X' : ℝ} {T T₁ : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (e : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (valuation_subspace_2 r)) T) (h : witt_coordinate_bound_3 X T₁) (hX : X ≤ X') : witt_coordinate_bound_3 X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := evaluation_transfer_of_complex_tuple local_section_compatible l h1 _ hT e
  have m := matrix_action_mem_of_maps_le local_section_compatible l h1 hT
  generalize arithmeticAction_1 γ.1 T = p at e' m
  generalize arithmeticAction_1 γ.1 T₁ = p₁ at e' h3
  have spe_100 := witt_lie_lift_eq l valuation_subspace_splitting m e'
  rw [(((l.module_condition_1 g r).2.2 p m).2.2.2.2.2 _ valuation_subspace_splitting).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have auxiliary_polynomial_substitution_1 : S.IsSymm := by
    clear h3 spe_100
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (valuation_subspace_splitting A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.continuous_group_condition g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.continuous_group_condition g r).2.1 (local_component_lifting p) m.2 (elliptic_quotient_parameter p) _ (s.add auxiliary_polynomial_substitution_1)
  rw [← e S] at e1 e2
  unfold CutOutInWeight_1 at h3 ⊢
  rwa [e1, e2, spe_100] at h3
theorem bounded_lift_of_arithmetic_action (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : GermExpressionBound (g + r)) (X : ℝ), laurent_series_compatible γ → N ≤ X →
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, bounded_lift_relation 𝔲 X T (arithmeticAction_1 γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.module_condition_1 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.analytic_continuity_1 g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.coordinate_polynomial_5 (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.analytic_continuity_1 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [one_matrix_action] at d2
  obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := exists_rational_local_matrix_data (g := g + g) (r := r + r) local_section_compatible δ 𝔥
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero⟩ := transfer_lie_bounds local_section_compatible l d1 exists_alg_equiv_of_fixed_values
  have a0 : is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, mem_analytic_sequence_of_transform _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := mul_vec_eq_zero_of_det_ne_zero _ a0.1
  refine ⟨h_arg_9587, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := a2.ge ((a1 a0).mem_auxiliary_sequence_of_small_range.2 h)
  obtain ⟨S, S', rfl, evr_100, blm_100, def_100⟩ := (hh _).1 (a0.mem_auxiliary_sequence_of_small_range.1 mixed_anticommutator_eq_scaled_delta)
  rw [d2 S evr_100.1 S' blm_100.1] at y2
  have c := fun j => (diagonal_block_eq_cond j S (arithmeticAction_1 γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (reindex_sigma_of_admissible j) (reindex_sigma_of_admissible j)) y2).trans
    (diagonal_block_eq_cond j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : arithmeticAction_1 γ.1 S' = T'' := c true
  refine ((transfer_lie_bounds local_section_compatible l hγ (witt_lift_action_compatible local_section_compatible l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨blm_100.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (transfer_invariant_valuation_predicate S)]
  exact add_mem (mem_complexification_mono bot_le def_100.2) (mem_complexification_mono le_sup_right h₀.2)
theorem optional_coordinate_norm_bounds (r : ℕ) : ∃ integral_field_realization_norm_of_coords : analytic_index_space r → ℕ, integral_field_realization_norm_of_coords none = 0 ∧ ∀ o, (integral_field_realization_norm_of_coords o : ℚ) = exi_110 o ⬝ᵥ exi_110 o ∧ integral_field_realization_norm_of_coords o ≤ r ∧ (o ≠ none → 0 < integral_field_realization_norm_of_coords o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [exi_110, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, exi_110, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
