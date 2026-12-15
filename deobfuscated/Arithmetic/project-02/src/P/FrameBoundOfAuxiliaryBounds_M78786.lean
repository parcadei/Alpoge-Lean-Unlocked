import P.ExistsIndexOfDistinctCoordinates_M24859
import P.MatrixPlaceEstimate_M26172
import P.SubmoduleAbsoluteValueBound_M57118
import P.ValuationRestrictionConditionHolds_M18817
import P.PolynomialEliminationConditionHolds_M56704

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

namespace polynomial_descent_condition_5

theorem exists_small_nat_not_mem {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

theorem choose (cl : Bou_101) (has_deriv_at_linear_exp_action : TranscendentalPlaceData.valuation_extension_compatibility_1) (pd : RelativeHeightLaws k K) (fd : FrameHeightBounds k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : frobenius_filtration_independence_bound k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * n ∧ l' ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * n ∧ s ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * n + 2 ∧ frobenius_filtration_independence_bound k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ PolynomialIdentityWitness X b ∧ frame_coordinate_bound 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := IsCurveFunctionField.field_identity_eq (k := k) K
  have exists_integral_tuple_nonvanishing (X : Frame k K) (h : frobenius_filtration_independence_bound k X.x ≤ n) : X.K.support.card ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * n := by
    have := fd.exists_integral_tuple_nonvanishing X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.continuous_polynomial_eq k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, block_diagonal_adjoint, hl⟩ := exists_small_nat_not_mem (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.continuous_polynomial_eq k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have lift_radius : frobenius_filtration_independence_bound k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using pole_degree_sub_constant_le pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := exists_small_nat_not_mem (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : frobenius_filtration_independence_bound k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.finrank_le_sum_local_contributions 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, block_diagonal_adjoint.trans (Finset.card_image_le.trans (exists_integral_tuple_nonvanishing Z hn)),
    bl'.trans (Finset.card_image_le.trans (exists_integral_tuple_nonvanishing Y lift_radius)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (exists_integral_tuple_nonvanishing X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.to_add_valuation_1 k K y _ _ _ (y.place_order_antitone (m := 0) (by omega) (by simpa using y.constant_regular_at_place cl.field_algebra_condition l')) (.inr ?_)
    rw [y.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h1]
    by_contra h
    have h2 := (has_deriv_at_linear_exp_action k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.valuation_pow_degree_le_of_total_degree_le (u - l) ≠ 0 → Z.K y = y.valuation_pow_degree_le_of_total_degree_le (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (BaseChangeCompatibility.base_change_of_local_bound cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (BaseChangeCompatibility.fg_adjoin_and_is_transcendence_basis cl ⟨mixed_anticommutator_eq_scaled_delta, h_le_4472.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem frame_bound_of_auxiliary_bounds (scaled_det_eq_of_mem_span : global_height_bound_1) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : PolynomialIdentityWitness X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : Dua_100 X w f) (matrix_transform_bound_mono_1 : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → exists_eq_of_mixed_moments X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => exists_eq_of_mixed_moments X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (blo_104 : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      exists_eq_of_mixed_moments X z J (∑ i, a i • f i) = ∑ i, a i * exists_eq_of_mixed_moments X z J (f i) := by
    obtain ⟨μ, hμ⟩ := scaled_det_eq_of_mem_span k K X s b hb z J w blo_104
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => exists_eq_of_mixed_moments X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, analytic_at_of_local_condition, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (matrix_transform_bound_mono_1 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le hf i))
        fun J hN blo_104 => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, blo_104⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J blo_104]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact analytic_at_of_local_condition (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J blo_104 hg using g1
  refine ⟨J, blo_104, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end polynomial_descent_condition_5

theorem intermediate_field_coefficient_condition : intermediate_field_polynomial_condition_67 := by
  intro o nhds_within_eq_of_generation_bounds _ _
  have cl := o.exists_map_of_projective_relations.has_100
  have re := polynomial_elimination_condition_holds cl o.val.relation_of_nonmembership
  have scaled_det_eq_of_mem_span := submodule_absolute_value_bound cl o.val.relation_of_nonmembership re
  have local_congruence_of_intertwining := matrix_place_estimate o.term.exists_complementary_rank_minor scaled_det_eq_of_mem_span (valuation_restriction_condition_holds_6 cl o.val o.val.absolute_value_compatibility_18 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, period_function_space, extend_with_witnesses, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := nhds_within_eq_of_generation_bounds.frobenius_filtration_independence_bound base_field K
  have fd := nhds_within_eq_of_generation_bounds.form base_field K
  obtain ⟨hn, adjoin_image_eq_top_of_base_change, j, hj⟩ := nhds_within_eq_of_generation_bounds.energy_gap_le_perturbed_norm_sq base_field K z G n hz period_function_space G2 extend_with_witnesses
  obtain ⟨l, l', X, s, b, block_diagonal_adjoint, bl', bs, dX, hx, hb, hex, eva_108⟩ := polynomial_descent_condition_5.choose cl o.exists_map_of_projective_relations.place_algebra_condition pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ homogeneous_elimination_estimate n₀ n₁ → Dua_100 X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : base_field) ∉ Set.range b) ∧
        ∀ i j, exists_eq_of_mixed_moments X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ homogeneous_elimination_estimate n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨tez_100, twm_100⟩ := elimination_weight_bounds h₀ h₁ hw
    obtain ⟨f, hf⟩ := (exists_filtered_section_pair o.eventually_transfer_to_alg_closed_fields X hg h2).2 w tez_100
    obtain ⟨J, h3, h4⟩ := polynomial_descent_condition_5.frame_bound_of_auxiliary_bounds (N := N) scaled_det_eq_of_mem_span hb hf fun φ hφ =>
      polynomial_descent_condition_5.exists_index_of_distinct_coordinates pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, abv_100⟩, -⟩ := (local_congruence_of_intertwining base_field K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, abv_100⟩⟩
  choose e he using key
  have rk : finrank_adjoin_le_card_of_galois_labels X ≤ n := (pd.rank _ (frame_ne_constant X)).1.symm.trans_le dX
  have group_action_of_lie_data : s * (2 * n₀ + n₁ + 1) * finrank_adjoin_le_card_of_galois_labels X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, eva_108, ⟨by unfold InvariantPairApproximation; omega, le_rfl⟩, he⟩

end w_arith.EffectiveForm_1
