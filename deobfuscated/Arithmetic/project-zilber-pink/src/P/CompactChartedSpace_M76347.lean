import P.PrimeQuotientSubstitutionRelations_M47962
import P.NumberFieldApproximationData_M32103
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IntegralValuations_3 (weighted_integrality_condition NumberFieldApproximationData)
variable {ν μ : Fin l → ℤ} {Λ : IntegralLieBracketBasis l} {g g' : transform_compatible n R} {A : Subring R} {ϖ : Rˣ}

theorem weight_neg_mul_weight (ν) (ϖ : Rˣ) : H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = 1 := mul_eq_one_comm.1 (binary_lie_comparison_property.rpow_two_div_eq ν ϖ)
theorem mem_intertwining_set_iff : weighted_integrality_condition H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, binary_lie_comparison_property.rpow_two_div_eq, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, weight_neg_mul_weight, one_mul]⟩
variable (H Λ A ϖ ν) in
def CompactChartedSpace : Submonoid (transform_compatible n R) where
  carrier := {g | weighted_integrality_condition H Λ A ϖ ν g}
  one_mem' := mem_intertwining_set_iff.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := mem_intertwining_set_iff.1 a; let ⟨evr_100, _, blm_100, def_100⟩ := mem_intertwining_set_iff.1 b
    mem_intertwining_set_iff.2 ⟨mul_mem a1 evr_100, _, mul_mem a2 blm_100, by rw [mul_assoc, def_100, ← mul_assoc, a3, mul_assoc]⟩
theorem root_element_mem_chart {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ CompactChartedSpace H ν Λ A ϖ := ⟨root_element_mem_1 hi h ha, by rw [torus_root_commutation, mul_assoc, weight_neg_mul_weight, mul_one, dotProduct_neg]; exact root_element_mem_1 hi h hb⟩
theorem growth_le_chart_bound : G H (homogeneous_pullback_vanishing Λ ν) A ≤ CompactChartedSpace H ν Λ A ϖ := fun _ h =>
  mem_intertwining_set_iff.2 ⟨filtration_antitone inf_le_left h, _, filtration_antitone inf_le_left h, binary_lie_comparison_property.commute_with_weight_operator h (fun _ a => a.2) ϖ⟩
theorem valued_subfield_le_chart (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : bounded_lattice_pairs_of_mem H Λ A ρ ≤ CompactChartedSpace H ν Λ A ϖ :=
  root_submonoid_le fun i a b _ c => root_element_mem_chart a b.1 c (mul_mem (binary_lie_comparison_property.nonnegative_zpow_mem h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem PairedRepresentationBounds.exists_inverse_in_compact_chart (γ : PairedRepresentationBounds H R) (h : g ∈ CompactChartedSpace H ν Λ A ϖ) : ∃ g' ∈ CompactChartedSpace H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := mem_intertwining_set_iff.1 h
  obtain ⟨g', evr_100, blm_100, def_100⟩ := γ.exists_right_inverse_mem a1
  obtain ⟨y', c1, c2, -⟩ := γ.exists_right_inverse_mem a2
  exact ⟨g', mem_intertwining_set_iff.2 ⟨evr_100, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, def_100, one_mul]⟩, blm_100, def_100⟩
theorem SeparatedWeightHypotheses.exists_uniform_correspondence_bound_1 [IsLocalRing A] (γ : SeparatedWeightHypotheses H A) (δ : SeparatedWeightBounds H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : NumberFieldApproximationData H Λ A ϖ μ g) :
    ∃ μ', RationalAndLocalMatrixData H Λ μ μ' ∧ ∃ k ∈ CompactChartedSpace H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * k' := by
  obtain ⟨_, com_109, k', mul_106, rfl⟩ := hg
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.two com_109
  obtain ⟨ρ, r1, r2, -⟩ := γ.exists_uniformization_lattice.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.exists_uniformization_lattice.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩, y, mixed_anticommutator_eq_scaled_delta, v, v1, y2, rfl⟩ := γ.exists_residue_kernel_factorization δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) shifted_commutator_sandwich_eq_zero
  obtain ⟨μ', hμ⟩ := binary_lie_comparison_property.exists_dual_coordinate_expansion w μ
  obtain ⟨-, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := mem_intertwining_set_iff.1 (mul_mem (Submonoid.mem_comap.1 (γ.local_bound_matrix_image δ (IsLocalRing.residue A) (M := (CompactChartedSpace H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (map_matrix_generator A.subtype γ.two i c ▸ root_element_mem_chart a b c.2 (by
      have := mul_mem (binary_lie_comparison_property.nonnegative_zpow_mem h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => growth_le_chart_bound (binary_lie_comparison_property.map_mem_generated_group γ.two (mem_group_of_mem_torus a))) mixed_anticommutator_eq_scaled_delta y2)) (valued_subfield_le_chart h e2 (binary_lie_comparison_property.subtype_map_matrix_mem γ.two v1)))
  refine ⟨μ', ⟨_, mul_vec_eq_zero_of_det_ne_zero, hμ⟩, _, valued_subfield_le_chart h r2 (binary_lie_comparison_property.subtype_map_matrix_mem γ.two u1), _, mul_mem (mul_mem (binary_lie_comparison_property.map_mem_generated_group γ.two s1) map_zeta_ratio_inv_action) mul_106, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), determinant_product_equations_of_fintype, ← mul_assoc, mul_assoc _ _ (H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ),
    (rational_adjoint_span_map A.subtype s2).exists_uniform_valuation_bound_of_is_algebraic hμ]
  simp only [mul_assoc]

theorem AffineRelationSystem.le {c c' : ℕ} (h : AffineRelationSystem c' A) (e : c ≤ c') : AffineRelationSystem c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem analytic_estimate_of_operator (operator_relations_of_anticommutation : galois_level_intertwining_congruence) : IntegralValuations_3.analytic_estimate_condition := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c', -, h2⟩ := operator_relations_of_anticommutation n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ exists_monic_division_degree_bound ok μ ν b m tez_100 twm_100 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, NumberFieldApproximationData H Λ O.toSubring ϖ ν (H.exists_uniform_valuation_bound_of_is_algebraic ν' ϖ) → RationalAndLocalMatrixData H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, NumberFieldApproximationData H Λ O.toSubring ϖ ν g → ∃ η, RationalAndLocalMatrixData H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        NumberFieldApproximationData H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, shifted_commutator_sandwich_eq_zero, k', mul_106, rfl⟩
      obtain ⟨η, a, d⟩ := σ.prime_quotient_substitution_relations Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.exists_weight_intertwiner a
      obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := γ'.exists_right_inverse_mem s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, binary_lie_comparison_property.dot_one_pos_of_nonneg q z⟩, _, mul_mem shifted_commutator_sandwich_eq_zero s1, _,
        mul_mem mul_vec_eq_zero_of_det_ne_zero mul_106, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, determinant_product_equations_of_pos, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.exists_uniform_valuation_bound_of_is_algebraic ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ exists_monic_division_degree_bound (ok.le le_add_self) _ (mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := exists_monic_division_degree_bound
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.exists_uniform_correspondence_bound_1 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, le_one_sub_inv_mul⟩ := nb (-ν) _ twm_100
  have com_109 : H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * k * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ ∈ CompactChartedSpace H ν Λ O.toSubring ϖ :=
    mem_intertwining_set_iff.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, weight_neg_mul_weight, mul_one]⟩
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := γ'.exists_inverse_in_compact_chart com_109
  have iterate_two_pow_le_ack : r * b * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic (ν + μ') ϖ * y := by
    rw [← matrix_pow_prod_add_single, ← one_mul (_ * y), ← add_le_mul_add_div, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-ν) ϖ),
      weight_neg_mul_weight, one_mul, mul_assoc _ k, ← mul_assoc k, ← le_one_sub_inv_mul, ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ), binary_lie_comparison_property.rpow_two_div_eq, one_mul]
  obtain ⟨μ'', evr_100, t, blm_100, z, def_100, par_102⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, k', mul_106, rfl⟩ := tez_100
    exact ⟨_, mul_mem r1.1 shifted_commutator_sandwich_eq_zero, k', mul_106, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ CompactChartedSpace H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.exists_uniform_valuation_bound_of_is_algebraic η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ = H.exists_uniform_valuation_bound_of_is_algebraic (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.exists_inverse_in_compact_chart p
    obtain ⟨-, y', mixed_anticommutator_eq_scaled_delta, y2⟩ := mem_intertwining_set_iff.1 t1
    refine ⟨_, mul_mem mixed_anticommutator_eq_scaled_delta a3, ?_⟩
    rw [sub_eq_neg_add, ← matrix_pow_prod_add_single, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← iterate_two_pow_le_ack, e]
    simp only [← mul_assoc t', ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-η) ϖ), t2, weight_neg_mul_weight, one_mul]
  obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2⟩ := q blm_100 par_102
  obtain ⟨y'', h_le_4472, distinguished_value_2, -⟩ := γ'.exists_right_inverse_mem mixed_anticommutator_eq_scaled_delta
  obtain ⟨s, s1, s2⟩ := γ.exists_weight_intertwiner (σ.local_matrix_data_of_differences (Λ := Λ) (ν := ν + μ') (σ.weight_predicate_transfer (p := (· ≤ 1)) a1.symm m1) (σ.weight_predicate_transfer (p := (· ≤ 1)) evr_100.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, def_100, y'', h_le_4472, by rw [y2, mul_assoc, distinguished_value_2, mul_one]⟩))
  obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩ := γ'.exists_right_inverse_mem (filtration_antitone inf_le_left s1)
  have auxiliary_height_bound : r * b = t * s * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * (s' * z) := by rw [par_102, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, determinant_product_equations_of_pos, one_mul]
  have polynomial_matrix_data_1 := mul_mem blm_100 (growth_le_chart_bound s1)
  exact ⟨μ', _, _, _, γ.exists_weight_intertwiner a1, com_109, polynomial_matrix_data_1, mem_intertwining_set_iff.2 ⟨mul_mem mul_vec_eq_zero_of_det_ne_zero def_100, by simpa only [add_sub_cancel_right] using q polynomial_matrix_data_1 auxiliary_height_bound⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← auxiliary_height_bound, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem valuation_estimate_of_nondegenerate (nondegenerate_level_four_frame : bounded_root_factorization_over_valuation_ring) : IntegralValuations_3.weighted_integrality_over_valuation_subring := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.exists_factorial_unit_threshold_of_std
  obtain ⟨c', -, h2⟩ := nondegenerate_level_four_frame n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have summand_witt_lift : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : transform_compatible n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ CompactChartedSpace H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, growth_le_chart_bound (mem_group_of_mem_torus ?_)⟩
    exact (cubic_splitting_bound fun ν u a b => Submonoid.mem_comap.2 (map_end_pow_apply C ν u ▸ unit_image_mem ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, evr_100, blm_100, def_100, par_102⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, map_matrix_generator _ t2, blm_100]; simp [mul_assoc], by rw [map_mul, map_matrix_generator _ t2, def_100]; simp [root_element_zero],
      mul_mem (root_element_mem_chart p1 p2 (mul_mem (cm _ projection_eq_of_bracket_eq_zero) summand_witt_lift) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ transpose_mul_form_eq_form_mul) summand_witt_lift)) par_102⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : transform_compatible n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, coeff_derivative_recurrence, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := evr_100 a j
    rw [List.length_cons]; omega

end finite_scale_index.growth_subalgebra
