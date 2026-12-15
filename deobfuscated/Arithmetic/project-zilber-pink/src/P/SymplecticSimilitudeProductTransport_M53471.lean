import P.ExistsQuarticDuplicationMatrix_M69550
import P.InvariantSiegelFamily_M39453

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T.H
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
open smooth_action_condition_1 (BoundedAlgebraicInteger)
open smooth_action_condition_1.P ClosedProjectiveEmbedding
open Polynomial (aeval)
theorem bounded_algebraic_integer_pow (R k : ℕ) : BoundedAlgebraicInteger (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using exists_binomial_remainder R k)
theorem exp_mul_of_triple_commutator_zero {x a : ℝ} {c : ℕ} (deformed_anticommutator : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans deformed_anticommutator
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two deformed_anticommutator E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem spectrum_bound_of_subset {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ BoundedAlgebraicInteger (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer
  | cons a s ih =>
    obtain ⟨ist_101, ite_101⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have mem_level_three_of_related := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, exists_square_decomposition_of_quartic⟩ := smooth_action_condition_1.level_zero_bot.coordinate_derivative_of_simple_root (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 mem_level_three_of_related)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [smooth_action_condition_1.exists_separating_vanishing_polynomial (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a mem_level_three_of_related).1 ist_101, mul (.reindex_bounded_family ⟨⟨_, β.charpoly_monic, (m a).1 mem_level_three_of_related⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 mem_level_three_of_related, map_zero])))).2.trans (by
        linarith [smooth_action_condition_1.exists_separating_vanishing_polynomial (X + Fintype.card ι)])⟩ l1 exists_square_decomposition_of_quartic (by
          linarith [smooth_action_condition_1.exists_separating_vanishing_polynomial (X + Fintype.card ι), (norm_nonneg a).trans (h a mem_level_three_of_related).2])) ite_101⟩
theorem symplectic_similitude_product_transport : smooth_action_condition_1.polynomial_group_condition → bounded_symmetric_polynomial_square_root → smooth_action_condition_1.square_corner_polynomial_hypothesis := fun exists_rational_intertwiner_of_weight_vanishing cf g => by
  obtain ⟨c₀, r, tendsto_inv_pow_at_top_zero, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨base_change_morphism, ⟨q₀, q0, h_loc_7062, hq⟩, transformed_chart_value, period_growth_bounds⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : exists_derivation_over_algebraic_extension F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := exists_period_matrix_intertwiner hτ.1 hτ'.1 (X := number_field_prime_condition_16.com_124 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← complexify_matrix_eq, hF, complexify_matrix_rat_smul_1, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : number_field_prime_condition_16.com_124 F' * stacked_period_matrix τ' = stacked_period_matrix τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, ist_101, ite_101, -⟩ := (coefficient_norm_estimate g).1 τ hτ
    obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ' hτ'
    have c1 : number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F := by rw [← to_real_int_matrix, hF, to_real_rat_smul, smul_mul_assoc, mul_smul_comm, period_growth_bounds]
    have c2 : finite_type_of_open_fiber_point τ * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over (F' * F) = (number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F)ᴴ * finite_type_of_open_fiber_point τ' * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F := by
      rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, ← eq_neg_of_add_eq_zero_left ist_101, ← eq_neg_of_add_eq_zero_left derivation_coordinate_eq_sum, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, map_symplectic_matrix_real, matrix_map_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have pair_eq_code_of_equality : (number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F).det ≠ 0 := by
      rw [← to_real_int_matrix, hF, to_real_rat_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [base_change_morphism, q0.ne']
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := spec ite_101 (c2 ▸ deriv_eq_sub_base_value.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 pair_eq_code_of_equality.isUnit))) x (by convert hx using 2; exact transform_eq_complexification _)
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans ?_⟩
    have : (exists_derivation_over_algebraic_extension (F' * F)).trace = q₀ ^ 2 * eval_ratio_field_descent φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, rational_matrix_int_smul, germ_value_mul, germ_value_mul, germ_value_mul, matrix_extension_transpose, map_symplectic_form_rat_1, hF, eval_ratio_field_descent]
      simp
      ring
    rw [← to_real_int_matrix, finite_place_chordal_distance_properties.T.trace_to_real_1, this]
    have : (q₀ : ℚ) ^ 2 * eval_ratio_field_descent φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left transformed_chart_value (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have exists_unit_intertwiner_2 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := sp x hx
    exact ⟨fun h => by simp [h] at mul_106, by rwa [← abs_re_eq_norm.2 shifted_commutator_sandwich_eq_zero, abs_of_pos mul_106]⟩
  obtain ⟨d1, -, d2⟩ := determinant_spectral_bound _ _ exists_unit_intertwiner_2 subset_rfl
  obtain ⟨e1, e2⟩ := spectrum_bound_of_subset _ (((q₀ : ℂ) • Λ)ᵀ * W) exists_unit_intertwiner_2 fun x hx => by
    obtain ⟨v, v0, wed_100⟩ := isolate_weight_component.1 hx
    refine isolate_weight_component.2 ⟨stacked_period_matrix τ *ᵥ v, fun h => v0 (funext fun i => by simpa [stacked_period_matrix] using congrFun h (.inr i)), ?_⟩
    change number_field_prime_condition_16.com_124 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, wed_100, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_quartic_duplication_matrix ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ exi_130 g, ∀ i : FiniteRelationWitnesses g M, number_field_evaluation_estimate M (det_linear_evaluations_eq_det_mul_det ε ℂ σ) (fun j => i (eval_product_coeff_relation ε j).1) = number_field_evaluation_estimate M σ i ^ r := fun σ h i => by
    rw [lifted_relation_estimate ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [is_algebraic_of_mem_adjoin_1])
  obtain ⟨-, t, t0, ht⟩ := (exists_rational_intertwiner_of_weight_vanishing _ (derivative_equivariant ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [lifted_relation_estimate ε hτ, Finset.prod_mul_distrib] using
        witt_filtration_finset_prod Finset.univ _ (fun _ => B) fun k _ => hs (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((com_124 α).toBlocks₂₁ * det_linear_evaluations_eq_det_mul_det ε ℂ τ + (com_124 α).toBlocks₂₂).det = Δ at le_one_sub_inv_mul ht
  rw [det_transpose, det_smul, Fintype.card_fin] at le_one_sub_inv_mul
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  have deformed_anticommutator : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have h_le_4472 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have norm_sq_mul_pow_le_sum_of_squares : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have map_zeta_ratio_inv_action : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have determinant_product_equations_of_fintype := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have unit_equation_ratio_height_le : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) determinant_product_equations_of_fintype) (r.cast_nonneg (α := ℝ))]
    have four_tuple_coordinates := (pow_le_pow_left₀ (by positivity) unit_equation_ratio_height_le c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_loc_6351 := h_le_4472.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) four_tuple_coordinates
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) tendsto_inv_pow_at_top_zero
  have h_ne_zero_33 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← le_one_sub_inv_mul, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (integral_outside_of_pow (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) tendsto_inv_pow_at_top_zero (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (exp_mul_of_triple_commutator_zero deformed_anticommutator norm_sq_mul_pow_le_sum_of_squares _))⟩
  · rw [h, zero_pow tendsto_inv_pow_at_top_zero.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_ne_zero_33, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (bounded_algebraic_integer_pow q₀ (g * r)) ?_) (ht (.inr fun j => i (eval_product_coeff_relation ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast h_loc_7062.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (integral_outside_of_pow (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (le_one_sub_inv_mul.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (eval_product_coeff_relation ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end finite_scale_index.polynomial_differentiation_condition_1.T.H
