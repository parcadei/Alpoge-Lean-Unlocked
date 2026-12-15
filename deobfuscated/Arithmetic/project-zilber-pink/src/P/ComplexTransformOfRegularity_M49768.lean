import P.ExistsBoundedIndexSpanningFamily_M48071
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.valuative_approximation
open Matrix NumberField Finset
open Module (finrank)
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines scaled_mul_mem_filtration_transpose ad_complexification ad_neg_2)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)
section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m} {ι κ μ : Type} {F : Equ_100}
end
section
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
end
theorem complex_transform_of_regularity [PolynomialMethods.T.Sc] (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (prime_bound_of_integrality : finite_scale_index.finitary_prime_condition.T.number_field_subextension_condition) (analytic_at_orbit_coordinates : polynomial_atlas_prime_condition) (intermediate_field_comparison_holds : intermediate_field_comparison_2) (quadratic_form_eq_neg_trace : differential_regularity) : finite_scale_index.finitary_prime_condition.T.complex_transform_relation := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := prime_bound_of_integrality c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta h_loc_5229 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta h_loc_5229
  have definable_coordinate_bounds := s.definable_coordinate_bounds.2.1
  have jp := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (eventually_transfer_to_alg_closed_fields quadratic_form_eq_neg_trace τ (matrix_condition_mul_3 (matrix_condition_mul_3 κ.b.rat.2.1 (complexify_rat_defined_over (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, complement_mul_vec s.R' hy, zero_mulVec] using this
  have ar := fun σ => embedding_norm_bound_of_galois_bounds κ analytic_at_orbit_coordinates (a * a'⁻¹) (mul_mem ta.1 (inv_mem h_loc_5229.1)).1.1.1 σ j
  by_contra ne
  have x0 : hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹) ≠ 0 := fun z => ne (matrix_ext_of_eval_eq fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * com_124 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, projector_mul_projector_eq s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, complement_mul_vec s.R' (mem_of_pairing_eq_zero s.R' jp.e (complement_projection_mem s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have p0 := ta.2.1
  have := s.definable_coordinate_bounds.1.pt.2.2.1
  have := definable_coordinate_bounds.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_loc_9459 : ∀ j, matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((definable_coordinate_bounds.pr j).2.2.1 p r))
  have h_mem_952 : matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have h_mem_1933 : matrix_defined_over_coordinates (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (matrix_condition_mul_3 (h_loc_9459 j) h_mem_1933) (complexify_rat_defined_over _)) h_mem_952) (defined_over_one_sub_sum h_loc_9459)) h_mem_1933) (complexify_rat_defined_over _)) h_mem_952 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have h_loc_2624 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have AnalyticPolynomials_1 : 1 ≤ q₁ + q₂ + H := by omega
  have := intermediate_field_comparison_holds _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right AnalyticPolynomials_1 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.definable_coordinate_bounds.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := algebraic_adjoin_of_dimension_gap _ φ
    have := (ar σ).1.trans hH
    simp only [← e, h_loc_2624, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : IntegralFieldRealization, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (valuation_condition_of_degree_bounds 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, padic_norm_level_eq]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, tendsto_inv_pow_at_top_zero, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (exists_quartic_decomposition l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.definable_coordinate_bounds.2.2
    refine lie_102 _ _ s.definable_coordinate_bounds.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (hermitian_pairing_eq_twice_norm_sq κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [h_loc_2624, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, finite_index_system_data⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (finite_index_system_data fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := algebraic_adjoin_of_dimension_gap _ φ
    have zero_free_polydisc_iff_ring_bifiltration : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := zero_free_polydisc_iff_ring_bifiltration _ q0
    have finite_index_system_data := zero_free_polydisc_iff_ring_bifiltration _ p0
    have h_loc_22478 := fun j => separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal (definable_coordinate_bounds.pr j).2.1 κ.num.1 q0
    have upper_half_plane_value_1 := separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have h_loc_19784 := separating_coordinates_map σ valuation_condition_of_degree_bounds (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have exi_122 := separating_one_sub_sum ((one_le_inv₀ u₁).2 (n1 _)) h_loc_22478
    have G : ∀ a a', κ.PeriodUniformization q₂ a → κ.PeriodUniformization q₂ a' → SeparatingLevelCoordinates (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (com_124 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← map_admissible_matrix (τ.v l), map_mul, map_inv, one_le_mul_frobenius_valuation]
        exact separating_coordinates_map_residue _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := compare_approximate_root_translations ((((((((h_loc_22478 j).mul h_loc_19784 (by positivity) (by positivity)).mul (G a a' ta h_loc_5229) (by positivity) (by positivity)).mul upper_half_plane_value_1
      (by positivity) (by positivity)).mul exi_122 (by positivity) (by positivity)).mul h_loc_19784 (by positivity) (by positivity)).mul
      (G a' a h_loc_5229 ta) (by positivity) (by positivity)).mul upper_half_plane_value_1 (by positivity) (by positivity)) (by positivity)
    rw [← e, h_loc_2624, mul_right_comm, map_mul, map_mul, hermitian_pairing_eq_twice_norm_sq, is_integral_trace, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [valuation_matrix_mul, complexify_map_aut, matrix_action_on_polynomial, matrix_map_one, sum_root_multiplicity_eq_degree, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end finite_scale_index.finitary_prime_condition.valuative_approximation
