import P.ExistsUniformFixedSpaceBounds_M59893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.PrimeFieldMatrix
open Matrix Finset ArithmeticRepresentations NumberFieldPrimes ModularMatrix_2 IntegralMatrix finite_scale_index.L
open polynomial_differentiation_condition_1 (com_124 quadratic_forms_eq_sum_embeddings)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)

theorem exists_independent_sequence_in_submodule {ι : Type} (S : Finset ι) (r : ι → ι → Prop) (auxiliary_polynomial_substitution_1 : ∀ a b, r a b → r b a) {Δ : ℕ}
    (h : ∀ b ∈ S, ∀ T ⊆ S, (∀ a ∈ T, r a b) → T.card ≤ Δ) :
    ∃ T ⊆ S, S.card ≤ T.card * (Δ + 1) ∧ ∀ a ∈ T, ∀ b ∈ T, r a b → a = b := by
  classical
  obtain ⟨T, m, k⟩ := exists_max_image (S.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, r a b → a = b) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at m k
  obtain ⟨m, i⟩ := m
  refine ⟨T, m, (card_le_card fun a ha => by_contra fun d => ?_).trans (card_biUnion_le_card_mul T
    (fun b => insert b (S.filter (r · b))) _ fun b hb => (card_insert_le _ _).trans (Nat.succ_le_succ
      (h b (m hb) _ (filter_subset _ _) fun a m => (mem_filter.1 m).2))), i⟩
  simp only [mem_biUnion, mem_insert, mem_filter, ha, true_and, not_exists, not_and, not_or] at d
  have := k (insert a T) ⟨insert_subset ha m, by
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun _ => trivial, fun b m p => ((d b m).2 p).elim⟩, fun b m => ⟨fun p => ((d b m).2 (auxiliary_polynomial_substitution_1 _ _ p)).elim, i b m⟩⟩⟩
  rw [card_insert_of_notMem fun m => (d a m).1 rfl] at this
  omega
theorem local_lifting_mul_add_kernel (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := Nat.divisors_mul a b ▸ card_mul_le
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : complex_coordinate_condition c ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 _ _)).trans (mulVec_mulVec _ _ _).symm
theorem coordinate_transform_inverse {n : ℕ} (g : growth_subalgebra n) (y : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation g.1 (aeval_eq_zero_iff_of_prime_relation g⁻¹.1 y) = y := by
  rw [← rational_action_mul, g.mul_inv]; exact (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem lift_action_eq_arithmetic_action {n : ℕ} (γ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation (exists_factorial_unit_threshold_of_std γ).1 y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (ext fun _ _ => Rat.cast_intCast _)
theorem quadratic_form_invariant {D : IsHypersurfacePresentation} {g : growth_subalgebra D.n} (h : g ∈ G D.L ℚ) (y v : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D (aeval_eq_zero_iff_of_prime_relation g.1 y) (aeval_eq_zero_iff_of_prime_relation g.1 v) = quadratic_forms_eq_sum_embeddings D y v := by
  have i : exists_positive_trace_ratio g.1 * exists_positive_trace_ratio g⁻¹.1 = 1 := by rw [← matrix_transform_mul_1, g.mul_inv, trace_ratio_one]
  have k : SurjectiveParabolicLieEndomorphism D.L (exists_positive_trace_ratio g.1) := fun a => (mul_vec_mem_of_generators (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (exists_positive_trace_ratio g.1) ∘ₗ matrix_to_derivation_polynomial D.L ℝ)
    (LinearMap.mulRight ℝ (exists_positive_trace_ratio g.1) ∘ₗ matrix_to_derivation_polynomial D.L ℝ ∘ₗ (exists_positive_trace_ratio g.1).mulVecLin))).2 (fun b _ => by
      change exists_positive_trace_ratio g.1 * ad D.L ℝ (cartier_operator_of_perfect_field b) = ad D.L ℝ (exists_positive_trace_ratio g.1 *ᵥ cartier_operator_of_perfect_field b) * exists_positive_trace_ratio g.1
      rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, show SurjectiveParabolicLieEndomorphism D.L g.1 from h.1.1]) mem_derivation_residue_set_top
  change (exists_positive_trace_ratio g.1 *ᵥ v) ⬝ᵥ -(_ * affine_map_intertwines D.L (exists_positive_trace_ratio g.1 *ᵥ y)) *ᵥ exists_positive_trace_ratio g.1 *ᵥ v = v ⬝ᵥ -(_ * affine_map_intertwines D.L y) *ᵥ v
  rw [k.affine_map_intertwines i, mulVec_mulVec, neg_mul, mul_assoc, mul_assoc, mul_eq_one_comm.1 i, mul_one, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, k.scaled_mul_mem_filtration i]
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
theorem estimate_fixes_basis_vector {d : growth_subalgebra κ.D₁.n} (h : com_124 d.1 * κ.b.J * i.e = κ.b.J * i.e) (l : IntegralFieldRealization) : (admissible_polynomial_family_estimate l d).1 * κ.g.e l = κ.g.e l := by
  by_cases m : l ∈ τ.𝓛
  swap
  · rw [(κ.off l m).2.2.1, mul_zero]
  obtain ⟨-, -, -, e, -, -, transcendence_basis_specialization_step⟩ := κ.on l m
  refine e ▸ Matrix.map_injective (τ.v l).κ.injective (Matrix.map_mul.trans ?_)
  rw [show (admissible_polynomial_family_estimate l d).1.map (τ.v l).κ = com_124 d.1 from ext fun _ _ => map_ratCast (τ.v l).κ _]
  change _ = (κ.d l m).e.map _
  rw [matrix_eq_sum_conjugate_components κ.b ((κ.d l m).e.map _), Matrix.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases o : ∃ ρ, (τ.v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain i.F σ ρ
  · obtain ⟨ρ, bounded_polynomial_projection, integral_projection_criterion⟩ := o
    rw [show κ.b.J'.map σ = κ.b.J'.map ρ from ext fun x y => integral_projection_criterion _ (κ.b.rat.2.1 x y), show κ.b.J.map σ = κ.b.J.map ρ from
      ext fun x y => integral_projection_criterion _ (κ.b.rat.1 x y), show (κ.d l m).e.map (τ.v l).κ = ((κ.d l m).e.map (τ.v l).κ).map ρ from
      ext fun _ _ => (bounded_polynomial_projection _).symm, ← complexify_map_aut d.1 ρ, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, transcendence_basis_specialization_step.on.2.1,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  · rw [← (κ.d l m).cut.2.2.1, Matrix.map_mul, ← Matrix.mul_assoc (κ.b.J'.map σ), (transcendence_basis_specialization_step.off σ o).1, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
theorem exists_congruent_factor (prime_matrix_integrality : integral_field_condition) (ex : intermediate_field_matrix_condition_4) {g : transform_compatible D.n ℚ} {P : ℕ} (h : D.Hom D g) (d : polynomial_ideal_point_set_condition P g) (e : multivariate_polynomial_analytic_hypothesis.Eqv (i.p * i.p') (κ.M ^ 3) g 1)
    (p : ∀ l : IntegralFieldRealization, l.1 ∣ P → l.1 ∣ i.p * i.p') : ∃ g₁ ∈ Q κ.D₁, g₁.1 * finite_type_countable_fibre_relations ℚ κ.b.ι = finite_type_countable_fibre_relations ℚ κ.b.ι * g ∧ ∀ l : IntegralFieldRealization,
      has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖(P : ℚ_[l])‖⁻¹ (admissible_polynomial_family_estimate l g₁) ∧ (¬ l.1 ∣ i.p * i.p' → admissible_polynomial_family_estimate l g₁ ∈ bounded_linear_family κ.D₁.L (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖) := by
  obtain ⟨j, A, e⟩ := e
  obtain ⟨k, hk⟩ := κ.g.pos.2.2.1.trans (dvd_pow_self κ.M three_ne_zero)
  obtain ⟨g, coordinate_valuation, rfl⟩ := (prime_matrix_integrality D).2.2 _ g h s.hy.2.2.2.2.2.1 ⟨j, (k : ℤ) • A, by
    rw [e, hk, Nat.cast_mul, mul_smul]; congr 1; ext; simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Matrix.smul_apply]; simp⟩
  obtain ⟨g₁, g1, g2, lift_compatibility_of_intertwining⟩ := admissible_polynomial_family_bounds κ.b prime_matrix_integrality ex s.mul_ad_eq_zero_of_weights.1.fa.2.2.1 coordinate_valuation
  refine ⟨g₁, g1, g2, fun l => ?_⟩
  have b := ((prime_matrix_integrality D).2.1 P g d.1).1.2 d l
  replace b : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) _ (admissible_polynomial_family_estimate l g₁) := ⟨(lift_compatibility_of_intertwining l).1 ▸ separating_level_coordinates_ext _ b.1 (by positivity), (lift_compatibility_of_intertwining l).2 ▸ separating_level_coordinates_ext _ b.2 (by positivity)⟩
  have n1 : ∀ N : ℕ, ¬ l.1 ∣ N → ‖(N : ℚ_[l])‖ = 1 := fun N h => by
    rw [isi_100 l (N := N) (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)), Nat.factorization_eq_zero_of_not_dvd h, pow_zero, inv_one]
  refine ⟨b, fun o => (mem_congruence_subgroup_iff_1 (norm_nonneg _)).2 ⟨((prime_matrix_integrality _).1 _ g1.1).1 l, by rwa [n1 P (mt (p l) o), inv_one] at b, ?_⟩⟩
  have : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ ((admissible_polynomial_family_estimate l g).1 - 1) := fun x y => by
    have := congrArg (fun a : ℚ => ‖(a : ℚ_[l])‖) (congrFun₂ e x y)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, n1 _ o, one_pow,
      one_mul, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, map_apply, Rat.cast_intCast] at this
    change ‖((admissible_polynomial_family_estimate l g).1 - 1) x y‖ ≤ _
    refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)))
    rw [Matrix.sub_apply, Matrix.sub_apply, Rat.cast_sub, one_apply, one_apply, apply_ite (Rat.cast : ℚ → ℚ_[l]), Rat.cast_one,
      Rat.cast_zero]
    rfl
  have def_101 : κ.b.ext ℚ_[l] 1 = 1 := by
    have := ext_map_witt_lift κ.b (Int.castRingHom ℚ_[l]) 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), show κ.b.ext ℤ 1 = 1 from (sum_congr rfl fun _ _ => by
      rw [Matrix.mul_one]; rfl).trans κ.b.one.1,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  rw [(lift_compatibility_of_intertwining l).1, ← def_101, Int_101.ext, Int_101.ext, ← sum_sub_distrib]
  simpa only [Int_101.ext, Matrix.mul_sub, Matrix.sub_mul] using separating_level_coordinates_ext κ.b this (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem eventually_mem_span_over_subring (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) (exists_subst_hom_preserving_constant : matrix_action_bound) (sc : scalar_extension_condition_1) (scaled_observable_preserves_invariant_tensors : polynomial_method_hypothesis_1) (prime_matrix_integrality : integral_field_condition) (ex : intermediate_field_matrix_condition_4) (matrix_specialization_of_nonzero_coord : scale_step_realization) : local_coordinate_bound_of_large_subset := by
  intro c c₁
  obtain ⟨a₁, uniform_bound_self_adjoint_integral_matrix⟩ := uniform_bound_self_adjoint_integral_matrix c c₁
  obtain ⟨a₂, exists_subst_hom_preserving_constant⟩ := exists_subst_hom_preserving_constant c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, scaled_observable_preserves_invariant_tensors⟩ := scaled_observable_preserves_invariant_tensors (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨mem_level_three_of_related, uniform_bound_self_adjoint_integral_matrix⟩ := uniform_bound_self_adjoint_integral_matrix C C' (by omega)
  obtain ⟨analytic_growth_bound_of_local_estimates, exists_subst_hom_preserving_constant⟩ := exists_subst_hom_preserving_constant C C' (by omega)
  obtain ⟨dot_product_ad_eq, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  refine ⟨(e₁ + cm + 1) * mem_level_three_of_related + (e₁ * dot_product_ad_eq + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * analytic_growth_bound_of_local_estimates + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, add_le_mul_add_div⟩ exi_138 int_109 hr g hg => ?_⟩
  replace uniform_bound_self_adjoint_integral_matrix := uniform_bound_self_adjoint_integral_matrix D D' i q s τ q₁ κ hf
  replace scaled_observable_preserves_invariant_tensors := scaled_observable_preserves_invariant_tensors κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_loc_7498, -, -, -, ⟨is_compatible_lie_extension, -⟩, -⟩ := s.hy
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have M0 := κ.g.pos.2.1
  have inverse_matrix_relations : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have paired_coordinate_map_2 : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_loc_7498.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ inverse_matrix_relations.ne').trans (by omega))
      ((Nat.pow_log_le_self _ inverse_matrix_relations.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ add_le_pow_add_succ_1 paired_coordinate_map_2 b₁ b₂
  choose g₁ g1 g2 lift_compatibility_of_intertwining using fun a : growth_subalgebra κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * finite_type_countable_fibre_relations ℚ κ.b.ι)
    exists_congruent_factor κ prime_matrix_integrality ex h (ideal_point_of_level_dvd d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_loc_7498.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : growth_subalgebra κ.D₁.n → matrix_transformation_group κ.D₁.n → growth_subalgebra κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * exists_factorial_unit_threshold_of_std γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((prime_matrix_integrality κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have divisor_section_space_1 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : IntegralFieldRealization, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (admissible_polynomial_family_estimate l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 ⟨(lift_compatibility_of_intertwining a l).1.2, (lift_compatibility_of_intertwining a l).1.1⟩ (((prime_matrix_integrality _).2.1 _ a M0).1.2 ((matrix_specialization_of_nonzero_coord _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((mem_congruence_subgroup_iff_1 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_loc_23109 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : IntegralFieldRealization, ¬ l.1 ∣ i.p * i.p' → (admissible_polynomial_family_estimate l a)⁻¹ * admissible_polynomial_family_estimate l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, deformed_anticommutator⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem deformed_anticommutator) (height_parameter_estimate_1 κ.g l x1 (inv_mem ((lift_compatibility_of_intertwining a l).2 o)))) deformed_anticommutator)
      (show admissible_polynomial_family_estimate l (exists_factorial_unit_threshold_of_std γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have h_le_4009 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.PeriodUniformization (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨divisor_section_space_1 a m γ k, by positivity, fun l => ⟨fun o =>
    normalized_inverse_mono (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, isi_100 l M0, Nat.cast_pow, norm_pow, isi_100 l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (exists_quartic_decomposition l).le (factorization_le_outside_bad_primes κ o)) (by positivity)), fun o =>
    let ⟨x, x1, deformed_anticommutator⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem deformed_anticommutator (h_loc_23109 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have def_101 := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, power_series_lift_of_generators κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.has_bounded_polynomial_representation (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => uniform_bound_self_adjoint_integral_matrix _ cm _ _ (h_le_4009 a m γ k) (h_le_4009 a' m' 1 def_101) h (((pow_le_span_bounded_monomials (add_le_pow_add_succ_1 paired_coordinate_map_2 b₃ (truncated_cubic_coefficient_le paired_coordinate_map_2 cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt exi_138)
  have index_weight : κ.x' ∈ κ.D₁.X := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ s.definable_coordinate_bounds.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((prime_matrix_integrality _).1 a m.1).2.1.1 m).2.2
  have cont_diff_at_smul_fderiv_apply : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * quadratic_forms_eq_sum_embeddings _ (aeval_eq_zero_iff_of_prime_relation (A a 1)⁻¹.1 κ.x') (arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation (A a' 1)⁻¹.1 κ.x') - aeval_eq_zero_iff_of_prime_relation (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, power_series_lift_of_generators κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (scaled_observable_preserves_invariant_tensors _ index_weight _ (hom _ (mul_mem (divisor_section_space_1 a m γ k) (inv_mem (divisor_section_space_1 a' m' 1 def_101))))).1 (by
      have := (cont_diff_at_smul_fderiv_apply 1 _ ((Nat.one_le_pow _ _ (by omega)).trans int_109) h).le
      rwa [← quadratic_form_invariant (divisor_section_space_1 a m 1 def_101).1, coordinate_transform_inverse, Nat.cast_one, one_mul, show aeval_eq_zero_iff_of_prime_relation _ (_ - _) = aeval_eq_zero_iff_of_prime_relation _ _ - aeval_eq_zero_iff_of_prime_relation _ _ from mulVec_sub _ _ _,
        coordinate_transform_inverse, ← lift_action_eq_arithmetic_action, ← rational_action_mul, ← rational_action_mul, ← Units.val_mul, ← Units.val_mul, show A a 1 * exists_factorial_unit_threshold_of_std γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := exists_independent_sequence_in_submodule R' (fun a a' => ∃ γ ∈ κ.g.Γ, power_series_lift_of_generators κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], power_series_lift_of_generators, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ analytic_growth_bound_of_local_estimates) fun a' m' T etale_solution_span_pow h => by
    choose! γ h_mem_1711 h_loc_19751 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((exists_subst_hom_preserving_constant D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => com_124 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (divisor_section_space_1 a (etale_solution_span_pow m) _ (h_mem_1711 a m))
        (inv_mem (divisor_section_space_1 a' m' 1 def_101)), ((prime_matrix_integrality _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (etale_solution_span_pow m) a' m' _ (h_mem_1711 a m) (h_loc_19751 a m), rfl⟩)
      fun a m b k e => add_le_mul_add_div a (etale_solution_span_pow m) b (etale_solution_span_pow k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact normalized_inverse_data_mul_2 (Ab a (etale_solution_span_pow m) _ (h_mem_1711 a m) l) ⟨(Ab a' m' 1 def_101 l).2, (Ab a' m' 1 def_101 l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨admissible_polynomial_family_estimate l (A b (γ b) * (A a (γ a))⁻¹), ((prime_matrix_integrality _).1 _ (mul_mem (divisor_section_space_1 b (etale_solution_span_pow k) _ (h_mem_1711 b k)) (inv_mem (divisor_section_space_1 a (etale_solution_span_pow m) _ (h_mem_1711 a m)))).1).1 l,
      estimate_fixes_basis_vector κ ?_ l, (κ.g.lo l).norm_kronecker_eq_mul.1 (by
        simpa [mul_assoc] using mul_mem (h_loc_23109 b (etale_solution_span_pow k) _ (h_mem_1711 b k) l o) (inv_mem (h_loc_23109 a (etale_solution_span_pow m) _ (h_mem_1711 a m) l o)))⟩
    have := congrArg (com_124 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← of_real_matrix_mul_1, ← Units.val_mul, mul_inv_cancel, Units.val_one, theta_lattice_compatibility, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    matrix_submodule_bound_combined a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => aeval_eq_zero_iff_of_prime_relation (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (divisor_section_space_1 a (t1 m) 1 def_101))).2 _ index_weight,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, rational_action_mul, ← Units.val_mul, hA]; simp [IntegralHypersurfaceExtension.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 def_101 (by
      rw [show aeval_eq_zero_iff_of_prime_relation (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [arithmeticAction_1, quadratic_forms_eq_sum_embeddings])]
    have adjoint_relation_of_local_coordinates : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 is_compatible_lie_extension.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) adjoint_relation_of_local_coordinates
    have mem_subfield_of_algebraic_sequence := paired_coordinate_map_2.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((add_le_pow_add_succ_1 mem_subfield_of_algebraic_sequence (pow_le_span_bounded_monomials (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have exists_monic_division_degree_bound := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (prod_prime_pow_dvd _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := local_lifting_mul_add_kernel i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul mem_subfield_of_algebraic_sequence ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul exists_monic_division_degree_bound exists_monic_division_degree_bound).trans (dvd_of_eq (by ring))))).trans ((local_lifting_mul_add_kernel _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (pow_le_span_bounded_monomials (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((local_lifting_mul_add_kernel _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := divisor_section_space_1 a (t1 m) 1 def_101
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := (scaled_observable_preserves_invariant_tensors (aeval_eq_zero_iff_of_prime_relation (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ index_weight) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ dot_product_ad_eq) ⟨γ, k.1, rfl⟩ (by
    rw [lift_action_eq_arithmetic_action]
    exact_mod_cast cont_diff_at_smul_fderiv_apply _ _ (((pow_le_span_bounded_monomials (add_le_pow_add_succ_1 paired_coordinate_map_2 (add_le_pow_add_succ_1 paired_coordinate_map_2 (pow_le_span_bounded_monomials b₃ dot_product_ad_eq) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1)).trans b₁)) (paired_coordinate_map_2.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans int_109) h)
  have ae := SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (show SurjectiveParabolicLieEndomorphism κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (le_mul_pow_succ_of_div_le (sc D D' i q s τ q₁ κ _ _ v _
    (h_le_4009 a (t1 m) 1 def_101) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← quadratic_form_invariant aQ.1, coordinate_transform_inverse] at v3
      rw [← lifted_matrix_mul_vec]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.has_bounded_polynomial_representation ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [com_124])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * exists_factorial_unit_threshold_of_std γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * exists_factorial_unit_threshold_of_std γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show com_124 (_ + _) = com_124 _ + com_124 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show com_124 (z • _) = (z : ℂ) • com_124 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]

end finite_scale_index.finitary_prime_condition.PrimeFieldMatrix
