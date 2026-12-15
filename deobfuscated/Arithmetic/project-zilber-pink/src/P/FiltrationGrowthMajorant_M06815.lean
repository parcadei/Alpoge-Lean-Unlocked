import P.ExistsUniformPolynomialExponent_M47665
import P.NormBoundOfValuationCondition_M99972
import P.AlgebraicIndependentOfAdjoinEqTop_M61863

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.RationalSymplecticTransport
open Matrix MvPolynomial finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15.K
open W (BoundedAlgebraicInteger bounded_complex_family BoundedArithmeticTheta compatible_level_coordinates coordinate_set_bound_1)
theorem filtration_growth_majorant {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {g a b : ℕ} (_ : g ≤ valuation_filtration_piece) (_ : a ≤ valuation_filtration_piece) (_ : b ≤ valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 12 valuation_filtration_piece) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have transpose_mul_form_eq_form_mul : ∀ j, PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A j valuation_filtration_piece) fun _ => 4 := fun j => PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination (a := 4) (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact transpose_mul_form_eq_form_mul _ | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
theorem uniform_bound_of_integral_expansion (exists_integral_commutator_expansion : unit_valuation_locus_realization) {n c₁ c₃ c : ℕ} (li : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_condition_1 => h n) c₁) {c₂ : ℕ → ℕ} (partial_derivative_relations : ∀ e, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.siegel_family_number_field_valuation_condition => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_map_differential_bound => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ exi_145 h_arg_13333 E k k' m m' r' a b u S B constantZero_1 com_109 h_loc_20332 h_loc_20909 matrix_transform_bound_mono_1 fa fb valuation_int_eq_one_of_not_dvd_1 sp it ⟨I, ib⟩ exi_122 hS => ?_
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, ch⟩ := ex exists_integral_commutator_expansion hβ
  have M0 := E.pos.2.1
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.differential_anticommutes_with_action D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans exi_145
  replace cl := cl _ en
  have int_109 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.differential_anticommutes_with_action D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left exi_145 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc int_109
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have complex_cross_ratio : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_mem_113 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 complex_cross_ratio h_mem_113 ⊢
  have adjoint_relation_of_local_coordinates : 0 ≤ T := constantZero_1.trans h_mem_113
  have complex_phase_1 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have transfer_of_algebraic_independent_images : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have transform_polynomial_pair : ∀ l, D.OrthogonalTripotentDecomposition M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_loc_7470 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1).trans (int_109 _ transfer_of_algebraic_independent_images))).trans complex_phase_1
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.OrthogonalTripotentDecomposition M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, bounded_complex_family B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, BoundedAlgebraicInteger ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ exi_145 h_arg_13333 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨matrix_transform_bound_mono_1.1, fun j v => matrix_transform_bound_mono_1.2 j (by omega)⟩ transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1 (fun j => ⟨e ▸ orthogonal_decomposition_pow (fa j) k₂, (sp _).1 (e ▸ orthogonal_decomposition_pow (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, frame_residual, n _ frame_residual⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.IntegralLinearIndependence.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.IntegralLinearIndependence.mono (mul_pow s _ _ ▸ W.IntegralLinearIndependence.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_mem_113 constantZero_1 adjoint_relation_of_local_coordinates)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le transfer_of_algebraic_independent_images)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.IntegralLinearIndependence.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, analytic_at_of_local_condition, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb exi_122 fun y v => (hS y v).2.1
  obtain ⟨l', α, h_ne_zero_1027, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => exi_122 y v (funext fun j => (pow_eq_zero_iff'.1
    (eq_zero_of_int_and_vanishing (integrality_of_scaled_linear_expression (fun i => (it i).1) analytic_at_of_local_condition fun y v => eγ y v j) h_loc_20332 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_loc_24581⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) h_loc_20332
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_loc_24581]; field_simp
  have ia := fun i => int_smul_of_ne_zero (it i).1 (ρ := ρ) fun z => div_ne_zero h_ne_zero_1027 analytic_at_of_local_condition (by rw [← h_loc_24581, z, zero_pow h_loc_20332.ne'])
  have fa : ∀ i, D.OrthogonalTripotentDecomposition M k fun y => (ρ • a y) i := fun i => tripotent_decomposition_const_mul_1 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have mat_110 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.OrthogonalTripotentDecomposition M (k' * k) f →
      (∀ j, D.OrthogonalTripotentDecomposition M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.differential_anticommutes_with_action D + 1) → _, compatible_level_coordinates D.X fun y => b y ∘ I) →
      (∀ i, BoundedAlgebraicInteger V (α i)) → (∀ j i, BoundedAlgebraicInteger V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ BoundedArithmeticTheta D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ com_109 h_loc_20332 h_loc_20909 admissible_weight_valuation_bound_1 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_loc_19278, h, h'⟩ := partial_derivative_relations _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.cont_diff_at_smul_fderiv_apply E M0 h_loc_20332 (by
      rintro (_ | o); exacts [admissible_weight_valuation_bound_1, (mul_one k').symm ▸ fb o]) matrix_transform_bound_mono_1 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, exists_unique_adic_variable_lift⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) com_109
      have q : ∀ x α, (∀ i, BoundedAlgebraicInteger V (α i)) → l * x = α ⬝ᵥ u y → BoundedAlgebraicInteger (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [exists_unique_adic_variable_lift, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact SeparatingLevelCoordinates.dot_singleton_coordinate h hs
      refine ⟨t, fun z => mul_ne_zero s0 analytic_at_of_local_condition (by rw [← exists_unique_adic_variable_lift, z, zero_pow com_109.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (matrix_transform_bound_mono_1.1 v)), SeparatingLevelCoordinates.coordinate_derivative_of_simple_root com_109 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (matrix_transform_bound_mono_1.1 v) o))])
      (int_109 _ (by nlinarith))) ib (integrality_of_scaled_linear_expression it analytic_at_of_local_condition eα)
    have h_loc_20909 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast h_loc_20909
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.differential_anticommutes_with_action D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_loc_19278, W.IntegralLinearIndependence.mono h le, bounded_arithmetic_theta_mono h' le⟩
  choose d n1 h2 h3 using fun i => mat_110 k k' m' _ b _ γ com_109 h_loc_20332 (by omega) (orthogonal_decomposition_pow (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have finite_of_separating_valuations : ∀ o, D.OrthogonalTripotentDecomposition M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, orthogonal_decomposition_pow (fb _) k]
  choose d' power_growth_estimate_of_le_pow h4 h5 using fun j => mat_110 k' k m _ (fun y => ρ • a y) _ α h_loc_20332 com_109 (by omega) (orthogonal_decomposition_pow (fb j) k) fa ia (algebraic_independent_of_adjoin_eq_top com_109 h_loc_20332 ⟨_, frame_residual⟩
    (fun j j' P P' p p' e => ch.det_pow_mul_prod_det_eq (homogeneous_eval_tripotent_decomposition finite_of_separating_valuations p).1.1 (homogeneous_eval_tripotent_decomposition finite_of_separating_valuations p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => integrality_of_scaled_linear_expression ia analytic_at_of_local_condition fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have threshold_subspace_1 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have h_loc_20909 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @eval_weighted_homogeneous_scale _ κ D.X k a f _ _ _ (Sum.elim d d') _ T threshold_subspace_1 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, power_growth_estimate_of_le_pow o]), W.IntegralLinearIndependence.mono (sc _ 0 b 0).1 (by linarith),
    fun i => bounded_arithmetic_theta_mono ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => bounded_arithmetic_theta_mono ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem analytic_differential_norm_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) {n : ℕ} (h : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 18 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_map_differential_bound => h n) c := by
  obtain ⟨c₁, a, li⟩ := analytic_continuation_norm_estimate definable_vector_combination exists_integral_commutator_expansion h
  have g : 1 + n ^ 2 + 2 * n ≤ PolynomialMethods.A 5 valuation_filtration_piece := by clear a li; repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
  exact (PolynomialMethods.polynomial_differential_condition_11.image_kernel_factorizations (j := 13) (k := 5) (PolynomialMethods.polynomial_differential_condition_11.exists_bounded_power_majorant (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (filtration_growth_majorant (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) g a le_rfl))).imp fun c p => ⟨p.1, uniform_bound_of_integral_expansion exists_integral_commutator_expansion li W.IntegralPolynomials_2.number_field_valuation_norm_estimate
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) p.2⟩
end finite_scale_index.polynomial_differential_condition_15.RationalSymplecticTransport
