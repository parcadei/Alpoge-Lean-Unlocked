import P.CentralizerCommuteImage_M18030
import P.ScaledBallMeanLeIntegral_M45783
import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma DifferentialHeightData.mono {k : Equ_100} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : DifferentialHeightData k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : DifferentialHeightData k Q t' := fun S hS =>
  (h S fun v wed_100 => (hS v wed_100).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma height_eq_of_complex_coordinates_eq (h0 : integral_differential_tensor_lattice) {κ : Type} [Fintype κ] {k k' : Equ_100} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : Equ_100) [NumberField k] (x : k), complex_vector_height ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma ht_nonneg_of_number_field {κ : Type} [Fintype κ] {k : Equ_100} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma double_pair_locus_is_algebraic {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (galois_equivariant_correspondence_growth.dou_100 M) := by
  have := (SiegelGeometry.ArithmeticMatrixTheory.ex_one_div_is_primitive_root (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma adjoin_range_compositum_bound (A : SiegelGeometry.ArithmeticMatrixTheory.ProductFieldAutomorphism) (wt : FiniteVariableFamily) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : Equ_100) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (is_compatible_lie_extension : 0 < N)
    (exists_level_fixing_number_field : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → preserves_tagged_data O σ → ∀ a ∈ K, σ a = a)
    (h_loc_23158 : ∀ a, IsAlgebraic ℚ (η a)) (eta_nat_add : (RationalAndLocalMatrixData k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (transfer_of_algebraic_independent_images : k ≤ k')
    (h_mem_1746 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : Equ_100) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → DifferentialHeightData k₃ (matrix_subspace_map_condition η fun a => σ (η a)) t) :
    DifferentialHeightData k' (matrix_subspace_map_condition ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have coordinate_bilinear_form : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ adjugate_entry_mem K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ fixes_sup_adjoin_of_fixes_generators a b
  have := number_field_sup_adjoin_range k h_loc_23158
  have h_loc_4281 := (finite_and_ncard_le_finrank k _ (adjugate_entry_mem k η)).1
  refine ((wt k').1 _ (Finset.insertNone h_loc_4281.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun h_loc_230 =>
    matrix_subspace_map_condition η (fun a => σ₀ (h_loc_230 a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | h_loc_230) h₀
    · exact (wt k').2.1 N is_compatible_lie_extension
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (coordinate_bilinear_form ha), s0 a ha]
    have h_loc_8742 : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => SiegelGeometry.ArithmeticMatrixTheory.equivariant_orbit_linear_map (ρ.trans σ₀ : ℂ →+* ℂ) (h_loc_23158 a)
    have := number_field_sup_adjoin_range k' h_loc_23158
    have sub : RationalAndLocalMatrixData k' η ⊆ RationalAndLocalMatrixData k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (transfer_of_algebraic_independent_images ha), e⟩
    have d2 := valuation_comparison_iff A k' h_loc_23158 ((Set.ncard_le_ncard sub h_loc_4281).trans eta_nat_add)
    have dot_product_singleton_words := adjugate_entry_mem k' η
    have exists_square_decomposition_of_quartic : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 dot_product_singleton_words exists_square_decomposition_of_quartic
    have := number_field_sup_adjoin_range k₂ h_loc_8742
    have d3 := valuation_comparison_iff A k₂ h_loc_8742 (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' RationalAndLocalMatrixData k η) ?_ (h_loc_4281.image _)).trans
        ((Set.ncard_image_le h_loc_4281).trans eta_nat_add)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (exists_square_decomposition_of_quartic (transfer_of_algebraic_independent_images (coordinate_bilinear_form ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (exists_square_decomposition_of_quartic (h_mem_1746 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (exists_square_decomposition_of_quartic.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (transfer_of_algebraic_independent_images.trans (exists_square_decomposition_of_quartic.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (dot_product_singleton_words a)) (adjugate_entry_mem k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, exists_level_fixing_number_field O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ h_loc_4281]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 eta_nat_add) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma exists_exponential_counting_parameters {h L s σ δ n B C analytic_matrix_condition_17 continuous_dbar_norm_sq_sum height_one_prime_weight W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (h_loc_19327 : 0 ≤ L) (n0 : 0 ≤ n) (constantZero_1 : 0 < B) (h_le_8259 : 1 ≤ δ) (h_arg_4916 : 0 ≤ height_one_prime_weight)
    (eventually_zero_of_wronskian_eq_zero : 0 ≤ W) (h_arg_2203 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |analytic_matrix_condition_17| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ continuous_dbar_norm_sq_sum * δ ^ 2 + (s * height_one_prime_weight + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (spe_100 : h ≤ analytic_matrix_condition_17 * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |analytic_matrix_condition_17| * (|continuous_dbar_norm_sq_sum| + height_one_prime_weight + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have polynomial_identity_property_1 : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ h_le_8259 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_8259 (by omega)) eventually_zero_of_wronskian_eq_zero
  have pol_105 : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have rational_matrix_subspace_power_bounds : δ ≤ Z := by nlinarith
  have finite_prime_condition_of_max_valuation_diff : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|continuous_dbar_norm_sq_sum| + height_one_prime_weight + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : continuous_dbar_norm_sq_sum * δ ^ 2 ≤ |continuous_dbar_norm_sq_sum| * Z := mul_le_mul (le_abs_self _) polynomial_identity_property_1 (by positivity) (abs_nonneg _)
    have a2 : s * height_one_prime_weight ≤ Z * height_one_prime_weight := mul_le_mul_of_nonneg_right (h_arg_2203.trans rational_matrix_subspace_power_bounds) h_arg_4916
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h_arg_2203 pol_105).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have iterate_two_pow_le_ack := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left pol_105 h_le_8259).trans ZY) n0
    have iterate_ack_le_higher_ack : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := spe_100.trans (mul_le_mul (le_abs_self analytic_matrix_condition_17) finite_prime_condition_of_max_valuation_diff (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 constantZero_1.le)
  rw [mul_div_cancel₀ _ constantZero_1.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left rational_matrix_subspace_power_bounds n0
  linarith

lemma orthogonal_splitting_bot : OrthogonalMatrixSplitting (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma analytic_graph_vanishing (l : ComplexMatrixIdentities) {M N : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {p T : WittCoordinateLift (g + r)} (pm : p ∈ theta_coordinate_value_pow_four_transform g r)
    (CompatibleLevelOperators : T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p) (s : PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ arithmetic_lie_lift ⊥ T) N) : D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p) N := by
  obtain ⟨a1, a2⟩ := witt_lift_le_arithmetic_lift l orthogonal_splitting_bot CompatibleLevelOperators.1
  have le : bounded_doubled_coordinates g ⊥ ≤ bounded_doubled_coordinates g 𝔲 := by
    unfold bounded_doubled_coordinates
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, -⟩ := analytic_sequence_of_orthogonal_splitting l D.symm (a1.exists_spanning_field_generators l) ((analytic_sequence_witt_lift l orthogonal_splitting_bot CompatibleLevelOperators.1).trans (auxiliary_set_mono (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [dist_le_of_observable_family_close.map_aeval_eq_zero_of_ker_le, ← analytic_sequence_witt_lift_prime l D.symm pm CompatibleLevelOperators]
  exact congrArg _ (Set.Subset.antisymm (auxiliary_set_mono (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) mem_subfield_of_algebraic_sequence)
lemma lie_102 {M c : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {V : Set (WittCoordinateLift (g + r))} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {X C : ℝ}
    (log_product_ratio_le_matrix_bound : 2 ≤ X) (finite_set_condition_of_polynomial : ∀ s ∈ theta_coordinate_value_pow_four_transform g r, ∀ (k N : ℕ) (S : Finset (WittCoordinateLift (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.map_aeval_eq_zero_of_ker_le p) = k ∧ ∃ 𝔥, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound s p) ∧ PolynomialExpressionBound 𝔥 N ∧
        ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → T ∈ D.map_aeval_eq_zero_of_ker_le p) → (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.theta_locus_at V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T') = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T) ∧ ¬ D.theta_locus_at V T' ∧ definable_coordinate_bounds (D.θ T') = a ∧ bounded_lift_relation 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f pair_eq_code_of_equality f1 lie_bracket_matrix_intertwine f2 map_ring_bifiltration_exp_mul_exp using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (finite_set_condition_of_polynomial T hT (D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := map_ring_bifiltration_exp_mul_exp a ha
    exact ⟨pair_eq_code_of_equality a ha, f1 a ha, 𝔮, definable_formula_exists_arrays, homogeneous_bound_prod_pow eva_104 (Nat.le_floor bracket_quadratic_form_le), fun T'' h1 h2 => mem_orbit_closure_of_mem _ (definable_exists_finite_coefficient_data T (mem_analytic_sequence_of_transform _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', coordinate_estimate_eq e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact lie_bracket_matrix_intertwine a ha jp
lemma finite_conjugates_of_integral_tuple (A : SiegelGeometry.ArithmeticMatrixTheory.ProductFieldAutomorphism) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : Equ_100) [NumberField K] (transpose_mul_transfer : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.complex_polynomial_ideal_degree_condition E d x) {ξ : κ × κ → ℂ} (hξ : ξ = definable_coordinate_bounds x) : 1 ≤ d ∧
      ∃ (k : Equ_100) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, inst_normalized_inverse_data_linear, hL⟩ := dl
  have h_mem_2366 : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have h_loc_11921 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h_mem_2366 i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le inst_normalized_inverse_data_linear, _, number_field_sup_adjoin_range K h_loc_11921, rfl, valuation_comparison_iff A K h_loc_11921 ?_⟩
  have s : RationalAndLocalMatrixData K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, h_mem_2366 i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (transpose_mul_transfer a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem app_100 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (h_arg_13268 : matrix_submodule_compatibility) (h_arg_4900 : valuation_transfer_matrix_submodule_condition) (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (hb : height_bound_of_differential_height_data) (inv_product_pos_and_le_inv_mul_pow : infinite_place_bound_1) (lc : uniform_height_bound_condition_2) :
    is_admissible_matrix.polynomial_list_admissible box_parametrization_principle := by
  classical
  intro g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (ThresholdIndexedPath.eve_100 (b.module_compatibility g) (ThresholdIndexedPath.eve_100 (h_arg_4900 g) (ThresholdIndexedPath.eve_100 (h_arg_13268 g)
    (ThresholdIndexedPath.eve_100 (hb g) (ThresholdIndexedPath.eve_100 (inv_product_pos_and_le_inv_mul_pow g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, h_arg_13969, finite_set_condition_of_polynomial, hb, inv_product_pos_and_le_inv_mul_pow, lc⟩ r 𝔲 D E V even_coordinate_form h_le_963 hV -
  have A := SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem G.f.siegel_algebra_condition
  have hu : OrthogonalMatrixSplitting 𝔲 := D.symm
  have finite_place_chordal_distance_properties := (G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : Equ_100 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have prime_power_coordinate_2 : NumberField E := ⟨⟩
  have : NumberField E₀ := prime_power_coordinate_2
  have := number_field_sup_adjoin_range E₀ (η := fun _ : Unit => galois_equivariant_correspondence_growth.dou_100 M) fun _ => double_pair_locus_is_algebraic M0
  obtain ⟨K, _, transpose_mul_transfer, h_le_8508⟩ : ∃ (K : Equ_100) (_ : NumberField K), E₀ ≤ K ∧ galois_equivariant_correspondence_growth.dou_100 M ∈ K := ⟨_, this, le_sup_left, adjugate_entry_mem E₀ _ ()⟩
  have hV' : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V := closed_mono_coefficients (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := valuation_growth_sequence_bound G l b hg D
  obtain ⟨c, inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow r
  obtain ⟨extension_set_of_finset, lc⟩ := lc r
  obtain ⟨C, finite_set_condition_of_polynomial⟩ := finite_set_condition_of_polynomial r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨analytic_matrix_condition_17, hb⟩ := hb r 𝔲 D K V (closed_mono_coefficients transpose_mul_transfer hV)
  obtain ⟨continuous_dbar_norm_sq_sum, van_200⟩ := PowerSeriesFrobeniusLift.scaled_ball_mean_le_integral G.f.siegel_algebra_condition K
  obtain ⟨N, is_compatible_lie_extension, exists_level_fixing_number_field⟩ := PowerSeriesFrobeniusLift.exists_level_fixing_number_field K
  obtain ⟨eventually_one_le_weighted_norm_sq, submodule_condition_of_graded_generators⟩ := polynomial_expression_sup_bound (g := g) l 𝔲
  obtain ⟨B, differential_field_condition_11, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |analytic_matrix_condition_17| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |analytic_matrix_condition_17| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨IsRationalIsomorphismWithDenominators, h_loc_15412⟩ := inv_product_pos_and_le_inv_mul_pow _ (A2 0).2
  obtain ⟨H, h_arg_10847, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |analytic_matrix_condition_17| * (|continuous_dbar_norm_sq_sum| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ extension_set_of_finset⌉₊ + (IsRationalIsomorphismWithDenominators + eventually_one_le_weighted_norm_sq), (2 * c + 2) * extension_set_of_finset, fun d p hp dl off_diagonal_entry_eq_zero => ?_⟩
  refine or_iff_not_imp_right.2 fun h_arg_3936 => ?_
  have pm : p ∈ theta_coordinate_value_pow_four_transform g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, CompatibleLevelOperators, nm, hn⟩ := hn p pm
  have hT := CompatibleLevelOperators.1
  have matrix_tuple_value : HomogeneousEliminationData (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (mem_orbit_closure_of_mem _ CompatibleLevelOperators)
  obtain ⟨-, eq_zero_of_forall_lie_eq_zero⟩ := (finite_place_chordal_distance_properties (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, matrix_tuple_value⟩
  obtain ⟨valuation_extension_of_weighted_sequences, complex_coordinate_transform_1⟩ := (eq_zero_of_forall_lie_eq_zero E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = definable_coordinate_bounds (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, scaled_product_le⟩ := finite_conjugates_of_integral_tuple A E K transpose_mul_transfer dl (hξ.trans (coordinate_estimate_eq matrix_tuple_value))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjugate_entry_mem K ξ i
  subst hξ
  have coordinate_bilinear_form : K ≤ k := hk ▸ le_sup_left
  obtain ⟨h_loc_23158, eta_nat_add⟩ := hn k (coordinate_bilinear_form h_le_8508) mk
  let ξ := definable_coordinate_bounds (D.θ T)
  let η := definable_coordinate_bounds (is_admissible_matrix.co M T)
  obtain ⟨k₁, _, h_arg_14589, h_mem_878, h_arg_1429⟩ : ∃ (k₁ : Equ_100) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, number_field_sup_adjoin_range k h_loc_23158, le_sup_left, adjugate_entry_mem k η, valuation_comparison_iff A k h_loc_23158 eta_nat_add⟩
  obtain ⟨y, homogeneous_system_of_integral_extension⟩ : ∃ y, TorusCoordinateRealization M T k₁ y := ⟨fun i => ⟨η i, h_mem_878 i⟩, hT, h_arg_14589 (coordinate_bilinear_form h_le_8508), fun _ => rfl⟩
  have h_loc_159 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (transpose_mul_transfer h_le_963)
  have h_loc_6610 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' → ¬ bounded_period_condition 𝔲 IsRationalIsomorphismWithDenominators T' := by
    rintro σ T' hσ exists_alg_equiv_of_fixed_values ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := analytic_sequence_of_orthogonal_splitting l hu n1 power_growth_estimate_of_le_pow
    refine h_arg_3936 ⟨σ, T', _, fun a ha => hσ a (transpose_mul_transfer ha), ⟨pm, exists_alg_equiv_of_fixed_values.2.1, homogeneous_of_coordinate_eq (fun z => D.eval_ne_zero_iff_eventually pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, mul_vec_eq_zero_of_det_ne_zero polynomial_bound_by_sixth_power, homogeneous_bound_prod_pow (submodule_condition_of_graded_generators 𝔫 IsRationalIsomorphismWithDenominators n1.2.1 eight_mul_sq_le_add_three_cube) (Nat.le_add_left _ _)⟩
    rw [coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values), coordinate_estimate_eq matrix_tuple_value]; ext i; simp [definable_coordinate_bounds]
  obtain ⟨h_loc_21711, h_arg_6406⟩ := finite_and_ncard_le_finrank K k mk
  let δ := Module.finrank ℚ k
  have h_le_8259 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (h_loc_21711.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_loc_21711.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset h_loc_21711).trans h_arg_6406
  let I := Nat.log 2 δ + 1
  have sublattice_degree_inequalities : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have two_mul_I_ne_zero : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := exists_level_assignment 𝒮 (fun i coordinate_values => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T') ∧
      definable_coordinate_bounds (D.θ T') = coordinate_values ∧ bounded_lift_relation 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => lie_102 D hT (A2 i).1 finite_set_condition_of_polynomial S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, exists_alg_equiv_of_fixed_values⟩, e, nb⟩ := hS a ha
    obtain ⟨e', eq_zero_of_forall_lie_eq_zero⟩ := (finite_place_chordal_distance_properties σ (h_loc_159 σ hσ)).2 T _ (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values)
    obtain ⟨v, j⟩ := (eq_zero_of_forall_lie_eq_zero E fun a ha => hσ a (transpose_mul_transfer ha)).2 V hV
    exact ⟨T', v.1 (valuation_extension_of_weighted_sequences.1 hp), e', fun x => off_diagonal_entry_eq_zero (complex_coordinate_transform_1 (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (sublattice_degree_inequalities.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_loc_23187 := ht_nonneg_of_number_field y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have pol_105 : 0 ≤ Y := by rw [hY]; positivity
  have ArithmeticMatrixTheory : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := van_200 _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun coordinate_values h' k' _ transfer_of_algebraic_independent_images h_mem_1746 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hj fun a => σ₀ (ξ a)
      refine adjoin_range_compositum_bound A wt K k k' hk is_compatible_lie_extension exists_level_fixing_number_field h_loc_23158 eta_nat_add s0 transfer_of_algebraic_independent_images h_mem_1746 (by positivity) fun σ s1 s2 k₃ _ exi_119 dot_product_singleton_words ad_cube_apply_eq_ad_apply => ?_
      generalize j _ = i at derivation_coordinate_eq_sum deriv_eq_sub_base_value ⊢
      obtain ⟨T', -, -, exists_alg_equiv_of_fixed_values⟩ := b.analytic_polynomial_condition_13 g r M M0 hg.exists_independent_descent _ (h_loc_159 _ s1) T hT
      have e' : definable_coordinate_bounds (D.θ T') = fun a => σ₀ (ξ a) := (coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values)).trans (funext s2)
      have e'' : definable_coordinate_bounds (is_admissible_matrix.co M T') = fun a => σ (η a) := coordinate_estimates_map exists_alg_equiv_of_fixed_values
      have p1 : TorusCoordinateRealization M T k₃ fun a => ⟨η a, dot_product_singleton_words a⟩ := ⟨hT, exi_119 (coordinate_bilinear_form h_le_8508), fun _ => rfl⟩
      have p2 : TorusCoordinateRealization M T' k₃ fun a => ⟨_, ad_cube_apply_eq_ad_apply a⟩ := ⟨exists_alg_equiv_of_fixed_values.2.1, exi_119 (coordinate_bilinear_form h_le_8508), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, dot_product_singleton_words a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (height_eq_of_complex_coordinates_eq h0 fun i => (homogeneous_system_of_integral_extension.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, dot_product_singleton_words a⟩) = ht y)]; exact add_le_add le_rfl (ArithmeticMatrixTheory i derivation_coordinate_eq_sum)
      rw [← e'']
      rcases deriv_eq_sub_base_value with rfl | quadratic_forms_eq_sum_embeddings
      · exact ((h_loc_15412 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_loc_6610 _ _ s1 exists_alg_equiv_of_fixed_values)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (coordinate_estimate_eq ((D.sep T hT T' exists_alg_equiv_of_fixed_values.2.1).2 o)))⟩) le
      · obtain ⟨_, real_imag_entry_realizations⟩ := inv_product_pos_and_le_inv_mul_pow _ (A2 i).2
        exact ((real_imag_entry_realizations 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => quadratic_forms_eq_sum_embeddings ⟨T', ⟨_, s1, exists_alg_equiv_of_fixed_values⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have constantZero_1 : 0 < B := by linarith
  have e2 : DifferentialHeightData k (Gal_100 M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n h_arg_14589).2 h_arg_1429
    (((h_loc_15412 𝔲 T T k₁ y y hu homogeneous_system_of_integral_extension homogeneous_system_of_integral_extension).2.resolve_right (h_loc_6610 (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_loc_23187 constantZero_1 (by rw [pow_zero, mul_one]; nlinarith)) (ArithmeticMatrixTheory 0 (Nat.zero_le _))))
  have spe_100 := hb T (valuation_extension_of_weighted_sequences.1 hp) k k₁ y _ coordinate_bilinear_form (coordinate_bilinear_form h_le_8508) mk homogeneous_system_of_integral_extension nm (fun Φ a1 a2 a3 le_one_sub_inv_mul => by
    by_contra! x
    have := h_arg_13969 r 𝔲 D V Φ hV' a1 a3 le_one_sub_inv_mul (by rwa [a2])
    exact off_diagonal_entry_eq_zero (complex_coordinate_transform_1 (by rwa [a2] at this))) e2
  have mul_mem_both : 0 ≤ field_height_constant k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 spe_100
  have integral_polynomial_hypothesis_of_aux_conditions := exists_exponential_counting_parameters h_loc_23187 mul_mem_both (Nat.cast_nonneg n) constantZero_1 (Nat.one_le_cast.2 h_le_8259) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 spe_100
  rw [← hH] at integral_polynomial_hypothesis_of_aux_conditions
  obtain ⟨N', s1, s2⟩ := lc T k₁ y homogeneous_system_of_integral_extension
  refine analytic_graph_vanishing l D pm CompatibleLevelOperators (homogeneous_bound_prod_pow (submodule_condition_of_graded_generators _ _ (witt_lift_le_arithmetic_lift l orthogonal_splitting_bot hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ extension_set_of_finset * d ^ ((2 * c + 2) * extension_set_of_finset) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have map_zeta_ratio_inv_action : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast h_arg_1429
      have determinant_product_equations_of_fintype : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ scaled_product_le
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) integral_polynomial_hypothesis_of_aux_conditions).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) determinant_product_equations_of_fintype _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ extension_set_of_finset⌉₊ * d ^ ((2 * c + 2) * extension_set_of_finset) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end is_admissible_matrix.galois_equivariant_correspondence_growth
