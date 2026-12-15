import P.ExistsIntegralCommutatorExpansion_M92669
import P.ExistsIntermediateFieldDescent_M01846
import P.ExistsBoundedEliminantOfInvariantFamil_M35441

set_option autoImplicit false
noncomputable section
namespace Sym_100.U
open Matrix differential_continuity_condition Sym_100.B
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound power_series_order_ideal arithmeticAction_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions exponential_coordinate_list valuation_reduction_principle binary_relation_polynomials obs_100 real_matrix_of_int)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension real_matrix_condition)
open differential_continuity_condition.local_section_transform_1.N (normalized_inverse_data_of_eval projective_line_zero_count projective_count_inv_mul ad_apply_eq_sum normalized_inverse_data_ad_invariant place_specialization_ad valuation_action_eq_ad agree_on_adjoin trace_eq_normalized_inverse_data normalized_inverse_self_nonneg)
open differential_continuity_condition.local_section_transform_1.N renaming ad → exists_alg_equiv_of_fixed_values
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → upper_half_plane_relation g ℚ) :
    ∃ (D : ℤ) (C : κ → upper_half_plane_relation g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, projective_line_zero_count (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × power_series_order_ideal g × power_series_order_ideal g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [projective_line_zero_count, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem local_matrix_data_mul_1 (δ ε : GermExpressionBound g) (Y) : exists_alg_equiv_of_fixed_values (δ * ε) Y = exists_alg_equiv_of_fixed_values δ (exists_alg_equiv_of_fixed_values ε Y) := by
  rw [ad_apply_eq_sum, ad_apply_eq_sum, ad_apply_eq_sum]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem one_action_apply_1 (Y : upper_half_plane_relation g ℝ) : exists_alg_equiv_of_fixed_values 1 Y = Y := by
  rw [ad_apply_eq_sum, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem weighted_radius_le_iff {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : SeparatingFormFamily L J₀ g m}

theorem exists_rational_intertwiner_of_weight_vanishing (l1 : coefficientNorm_1) {τ x} (h : c.LocalAutomorphismCompatibility τ x) (u) :
    complex_of_rooted_direction_system τ * real_linear_combination ℝ c u * complex_of_rooted_direction_system τ = -real_linear_combination ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← real_adjoint_commutator,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (real_linear_combination ℝ c _),
    ← smul_mul_assoc 2 (real_linear_combination ℝ c _), ← real_adjoint_commutator, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * real_linear_combination ℝ c u + real_linear_combination ℝ c u * a

theorem tendsto_padic_of_pow_dvd_sub (l1 : coefficientNorm_1) {τ x} (h : c.LocalAutomorphismCompatibility τ x) (w) : complex_of_rooted_direction_system τ * residue_subspace_element ℝ c w * complex_of_rooted_direction_system τ = -residue_subspace_element ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show residue_subspace_element ℝ c w * c.mul_vec_mem_ideal x = c.mul_vec_mem_ideal x * _ from ((coordinate_operators_commute c w x).smul_right 2).add_right (residue_elements_commute c w _), mul_assoc, a,
    mul_neg_one]

theorem adjoint_quadratic_exp {γ} (h : real_matrix_condition L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x) ^ 2) * exists_congruent_lift_of_small_coordinates ℝ γ =
    exists_congruent_lift_of_small_coordinates ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← mul_ad_eq_ad_mul h, ← mul_assoc,
    ← mul_ad_eq_ad_mul h, mul_assoc]

theorem map_aeval_eq_zero_of_ker_le (exists_affine_fourth_power_repr : exponential_coordinate_list) (x w) : PlaceSpecialization (real_linear_combination ℝ c x + residue_subspace_element ℝ c w) := by
  obtain ⟨s, a, b⟩ := (exists_affine_fourth_power_repr g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (bounded_adjoin_generator_1 c exists_affine_fourth_power_repr A h)) ((mem_real_span_of_rational_duals c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (p : J₀ ∈ homogeneous_system_of_integral_extension L) : ∃ C : ℝ, ∀ γ, real_matrix_condition L J₀ γ → ∀ τ, c.LocalAutomorphismCompatibility τ (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ J₀) → ∀ i,
    normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ Pi.single i 1)) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := weighted_radius_le_iff p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (real_linear_combination ℝ c u * real_linear_combination ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [coordinate_map_eq_sum, coordinate_map_eq_sum, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have auxiliary_polynomial_substitution_1 := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((scaled_mul_mem_filtration L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ * ((scaled_mul_mem_filtration L ℝ)⁻¹ * T * exists_congruent_lift_of_small_coordinates ℝ γ))) *ᵥ v =
      normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ u)) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ v)) := fun u v => by
    rw [normalized_inverse_data_of_eval, exists_rational_intertwiner_of_weight_vanishing l1 o, neg_mul (real_linear_combination ℝ c _), trace_neg, ← hT, mulVec_mulVec u, adjoint_quadratic_exp a, ← auxiliary_polynomial_substitution_1,
      transpose_neg, transpose_mul, scaled_mul_mem_filtration_transpose, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (scaled_mul_mem_filtration L ℝ),
      show scaled_mul_mem_filtration L ℝ * exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ = (exists_congruent_lift_of_small_coordinates ℝ γ)ᵀ * scaled_mul_mem_filtration L ℝ by
        conv_lhs => rw [← transpose_mul_form_mul_eq_1 a, mul_assoc, (lift_mul_inv_and_inv_mul γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (exists_endomorphism_of_transcendence_basis fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, normalized_inverse_data_of_eval, normalized_inverse_data_of_eval,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (normalized_inverse_self_nonneg l1 o.1.1 (by simpa using map_aeval_eq_zero_of_ker_le (c := c) exists_affine_fourth_power_repr _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (exists_congruent_lift_of_small_coordinates ℝ γ), (lift_mul_inv_and_inv_mul γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem finite_bound_of_valuation_reduction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (red : valuation_reduction_principle) (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100) (pt : etale_solution_specialization_lift) : analytic_matrix_condition_1 := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.LocalAutomorphismCompatibility (a γ c.τ₀) (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (local_automorphism_compatibility c l1)
  have sg : ∀ (δ : GermExpressionBound g), ∀ τ ∈ exi_130 g, arithmeticAction_1 δ.1 τ ∈ exi_130 g := fun δ τ s => by
    rw [(exists_square_decomposition_of_quartic g).1]; exact (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, tendsto_inv_pow_at_top_zero, red⟩ := red g
    obtain ⟨r', r1, determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g r tendsto_inv_pow_at_top_zero
    obtain ⟨B, det_102⟩ := det_102 (power_series_order_ideal g) r' r1
    obtain ⟨D, C, padic_field_derivation, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 exists_affine_fourth_power_repr p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → upper_half_plane_relation g ℤ,
        (∀ γ i, real_matrix_of_int (F γ (.inl i)) = (D : ℝ) • exists_alg_equiv_of_fixed_values (δ γ) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, real_matrix_of_int (F γ (.inr k)) = (D : ℝ) • exists_alg_equiv_of_fixed_values (δ γ) (residue_subspace_element ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, ad_apply_eq_sum, mulVec_single_one, coordinate_map_eq_sum, Finset.smul_sum]
          refine (map_mul projective_line_zero_count _ _).trans (congrArg (· * _) ((map_mul projective_line_zero_count _ _).trans (congrArg _
            ((map_sum projective_line_zero_count _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, ad_apply_eq_sum, residue_subspace_element, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul projective_line_zero_count _ _).trans (congrArg (· * _) ((map_mul projective_line_zero_count _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, exists_alg_equiv_of_fixed_values (δ γ) (real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • real_matrix_of_int (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ padic_field_derivation, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, exists_alg_equiv_of_fixed_values (δ γ) (residue_subspace_element ℝ c w) = ∑ i, (w i / D) • real_matrix_of_int (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ padic_field_derivation, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, PlaceSpecialization (real_linear_combination ℝ c x) := fun x => by simpa using map_aeval_eq_zero_of_ker_le (c := c) exists_affine_fourth_power_repr x 0
    have s2 : ∀ w, PlaceSpecialization (residue_subspace_element ℝ c w) := fun w => by simpa using map_aeval_eq_zero_of_ker_le (c := c) exists_affine_fourth_power_repr 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-residue_subspace_element ℝ c (Pi.single k 1) * residue_subspace_element ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have norm_sq_mul_pow_le_sum_of_squares : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 padic_field_derivation
      refine det_102 _ _ _ (Set.range (F γ)) (determinant_product_equations_of_pos _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [trace_eq_normalized_inverse_data l1 (sg _ _ s) (place_specialization_ad _ (s1 _)), valuation_action_eq_ad exists_square_decomposition_of_quartic _ s, normalized_inverse_data_ad_invariant]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [trace_eq_normalized_inverse_data l1 (sg _ _ s) (place_specialization_ad _ (s2 _)), valuation_action_eq_ad exists_square_decomposition_of_quartic _ s, normalized_inverse_data_ad_invariant, normalized_inverse_data_of_eval, tendsto_padic_of_pow_dvd_sub l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [agree_on_adjoin l1 (sg _ _ s) (place_specialization_ad _ (s1 _)), valuation_action_eq_ad exists_square_decomposition_of_quartic _ s, ← map_mul, ← map_mul, exists_rational_intertwiner_of_weight_vanishing l1 (o γ), map_neg,
            mulVec_mulVec, show _ * exists_congruent_lift_of_small_coordinates ℝ γ.1 = _ from adjoint_quadratic_exp (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [agree_on_adjoin l1 (sg _ _ s) (place_specialization_ad _ (s2 _)), valuation_action_eq_ad exists_square_decomposition_of_quartic _ s, ← map_mul, ← map_mul, tendsto_padic_of_pow_dvd_sub l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have exists_uniform_adjoint_residual_bound : ∀ (ε : GermExpressionBound g) Y, exists_alg_equiv_of_fixed_values ε⁻¹ (exists_alg_equiv_of_fixed_values ε Y) = Y := fun ε Y => by rw [← local_matrix_data_mul_1, inv_mul_cancel, one_action_apply_1]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, exists_alg_equiv_of_fixed_values ε (real_linear_combination ℝ c v) = real_linear_combination ℝ c (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ v)) ∧ ∀ w, exists_alg_equiv_of_fixed_values ε (residue_subspace_element ℝ c w) = residue_subspace_element ℝ c w}
        one_mem' := ⟨1, fun v => by rw [one_action_apply_1, Subgroup.coe_one, matrix_lift_one, one_mulVec], fun _ => one_action_apply_1 _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [local_matrix_data_mul_1, a', a, Subgroup.coe_mul, lift_mul_eq_lift_add, mulVec_mulVec], fun w => by rw [local_matrix_data_mul_1, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← exists_uniform_adjoint_residual_bound ε (real_linear_combination ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (lift_mul_inv_and_inv_mul γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (exists_uniform_adjoint_residual_bound _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (norm_sq_mul_pow_le_sum_of_squares γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [local_matrix_data_mul_1, g2, ← e, ← g2, exists_uniform_adjoint_residual_bound]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, lift_mul_eq_lift_add, ← mulVec_mulVec, ← exists_uniform_adjoint_residual_bound (δ γ) (real_linear_combination ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (lift_mul_inv_and_inv_mul γ'.1).1, one_mulVec, local_matrix_data_mul_1]
    · obtain ⟨x, w, rfl⟩ := (residue_linear_combination_add c A).1 h
      refine ⟨_, (residue_linear_combination_add c _).2 ⟨exists_congruent_lift_of_small_coordinates ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change projective_line_zero_count _ * toR _ = toR _ * projective_line_zero_count _
      rw [to_real_add, to_real_add, coe_linear_combination, coe_linear_combination, to_real_residue_subspace, show (fun i => ((exists_congruent_lift_of_small_coordinates ℚ γ.1 *ᵥ x) i : ℝ)) = exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, ad_apply_eq_sum, mul_assoc, projective_count_inv_mul, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, valuation_action_eq_ad exists_square_decomposition_of_quartic _ h.1, q.2, translation_cocycle_identity, translation_cocycle_identity, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, tendsto_inv_pow_at_top_zero, H⟩ := SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 p.2
    choose b hb using fun j => exists_nat_ge
      ((-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ J₀ = J₀ := mul_vec_injective c ((o γ).2.symm.trans ((congrArg complex_of_rooted_direction_system (h _ (local_automorphism_compatibility c l1).1)).trans (local_automorphism_compatibility c l1).2))
    have t := adjoint_quadratic_exp (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) tendsto_inv_pow_at_top_zero.le).trans
      (H (exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, transpose_mul_form_mul_eq_1 (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' tendsto_inv_pow_at_top_zero] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end Sym_100.U
