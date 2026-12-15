import P.CommuteOrBoundedCommonMultiple_M06148
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_mul_action_eq_comp_apply (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (β α : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (β * α).1 τ = arithmeticAction_1 β.1 (arithmeticAction_1 α.1 τ) := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := exists_square_decomposition_of_quartic g
  rw [a1, a1, a1, Submonoid.coe_mul, germ_value_mul]
  exact ((le_one_sub_inv_mul _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem one_matrix_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(exists_square_decomposition_of_quartic g).1, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 from integral_matrix_one (R := ℚ)]; exact ((exists_square_decomposition_of_quartic g).2.2.1 τ).1
theorem conjugate_representation_apply {G : Type} [Group G] (α : GermExpressionBound g) (ρ : G →* GermExpressionBound g) (γ : G) : conjugate_germ_representation α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem fraction_field_image_mono_2 {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    IsFractionFieldImage K c q → IsFractionFieldImage K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem projective_point_field_condition_mono_1 {τ : WittCoordinateLift g} {Y Y' : ℝ} (h : Y ≤ Y') : projective_point_field_condition τ Y → projective_point_field_condition τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem two_le_exp_of_two_le {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem exists_four_smul_of_congruence {x : HomogeneousDerivationPolynomial g ℤ} (h : Isr_100 4 (x - 1)) : ∃ z : HomogeneousDerivationPolynomial g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem congruent_twisted_action_condition {G : Type} [Group G] (σ σ' : G →* GermExpressionBound g) (h : ∀ γ, congruent_at_prime 4 (σ γ).1 1) (h' : ∀ γ, congruent_at_prime 4 (σ' γ).1 1)
    (y : HomogeneousDerivationPolynomial g ℤ) : group_map_condition fun γ => germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := exists_four_smul_of_congruence (relative_derivation_of_congruent _ (h γ))
  obtain ⟨q, hq⟩ := exists_four_smul_of_congruence (relative_derivation_of_congruent _ (congruent_one_inv _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, germ_map_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (frobenius_semilinear_generation : polynomial_relation_condition_16) (gp : prime_power_residue_ring) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* GermExpressionBound g) (A : Set G)
    (y : HomogeneousDerivationPolynomial g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, congruent_at_prime 4 (σ γ).1 1) → (∀ γ, congruent_at_prime 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → has_normalized_inverse_data (Real.exp Y ^ c₁) y → HomogeneousMonomialCircuit σ A (Real.exp Y ^ c₁) → HomogeneousMonomialCircuit σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ ScaleDominates → ∀ v v' : HomogeneousDerivationPolynomial g ℤ, ((∀ γ, Isr_100 l (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ * v - v' * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹))) →
        l ∣ m) → IsFractionFieldImage K c fun γ => Isr_100 l (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ * v - v' * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹)) := by
  obtain ⟨c₃, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := exists_pow_bound (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 dot_product_singleton_words => ?_⟩
  obtain ⟨b, -⟩ := frobenius_semilinear_generation G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (congruent_twisted_action_condition σ σ' f f' y) (hB.trans (translated_subobject_le hB _))
    fun k γ hw => normalized_inverse_mono (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * ScaleDominates, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul dot_product_singleton_words power_growth_estimate_of_le_pow (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (polynomial_bound_by_sixth_power l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (fraction_field_image_mono_2 (fun _ k => k) (by omega))

theorem analytic_bound_of_arithmetic_data (en : number_field_polynomial_height_condition_6) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y : ℝ),
    PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, root_coordinate_condition 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → projective_point_field_condition (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_arg_9587, N, h1, h2, h3, h4⟩ := adjoin_image_eq_top_of_base_change G ρ 𝒯 A a τ₀ Y D hb
  refine projective_point_field_condition_mono_1 ?_ (en G ρ 𝒯 𝔥 h_arg_9587 N D.pro_100 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have abv_100 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem large_degree_power_bounds (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := exists_pow_bound C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem two_le_parameter : polynomial_derivative_condition_1 := fun exists_square_decomposition_of_quartic polynomial_matrix_data_5 valuation_aeval_eq_one_map _ frobenius_semilinear_generation matrix_submodule_bound_combined gp r2 en adjoin_image_eq_top_of_base_change exists_frame_change_det_automorphy g c₀ => by
  obtain ⟨C, hC, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  obtain ⟨c₁, sz⟩ := large_degree_power_bounds C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin frobenius_semilinear_generation gp g c₁ c₂
  obtain ⟨c₄, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data en adjoin_image_eq_top_of_base_change g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_loc_17035 => ?_⟩
  have D' := (exists_frame_change_det_automorphy g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (exists_frame_change_det_automorphy g).2 α _ ha.1.1
  obtain ⟨h_arg_9587, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_submodule_bound_combined 𝔥 _ N v ((polynomial_matrix_data_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_arg_9587 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  obtain ⟨map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := sz _ hE
  have m0 := D.pro_100.mem _ D.base.2.2.2.1 false
  have m1 := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic α m0).1
  have hb' := normalized_inverse_mono hb le
  have norm_sq_mul_pow_le_sum_of_squares : ∀ γ : GermExpressionBound g, Eqv (Real.exp (Y + 1)) (arithmeticAction_1 α.1 (τ₀ false)) (arithmeticAction_1 γ.1 (arithmeticAction_1 α.1 (τ₀ false))) → _ := fun γ h =>
    (((valuation_aeval_eq_one_map _ m1).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : HomogeneousMonomialCircuit (conjugate_germ_representation α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares _ (D'.eq x hx false)).1 unit_equation_ratio_height_le, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares _ (D'.eq x hx false)).2 unit_equation_ratio_height_le⟩
  have e : ∀ γ, (conjugate_germ_representation α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, coe_mul_inv]; rfl
  have derivation_pairing : has_normalized_inverse_data (Real.exp (Y + 1) ^ c₁) (is_term_add ((conjugate_germ_representation α (ρ false) T).1 - 1)) := by
    refine normalized_inverse_mono (normalized_inverse_double (normalized_inverse_sub (norm_sq_mul_pow_le_sum_of_squares _ ?_).1 bounded_one)) four_tuple_coordinates
    have k := (((valuation_aeval_eq_one_map _ m0).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ m0).1).2 _ (by linarith [two_le_exp_of_two_le hY]) hT).2.1 _ le
    have := (((valuation_aeval_eq_one_map _ m0).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ m0, conjugate_representation_apply, inv_mul_cancel_right, matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ m0]
  refine (r2 G _ _ A _ T h_arg_9587 N _ D'.pro_100 D.gen (hE.trans map_zeta_ratio_inv_action) sh derivation_pairing (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1).1 hp' (hN.trans (le.trans map_zeta_ratio_inv_action))).imp
    (fun h => g1 _ (projective_point_field_condition_mono_1 (up hY (by omega)) (analytic_bound_of_arithmetic_data G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_arg_9587 ha' h)))
    fun ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_
  · simpa [conjugate_representation_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * inv_val_mul_val_1 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : GermExpressionBound g, integral_matrix_over_ring ℤ γ = γ.1 := fun γ => by ext; simp [integral_matrix_over_ring]
    have := place_specialization_action α _ h_loc_17035
    rwa [period_relation_action, z, z] at this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := fin G _ _ A _ _ K m D.gen (D'.pro_100.four false) (D'.pro_100.four false) D'.two
      (hE.trans map_zeta_ratio_inv_action) derivation_pairing sh sh shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (Real.exp_le_exp.2 ?_), fun l hl hd => fraction_field_image_mono_2 (fun γ h => ?_) (by omega)
      (polynomial_bound_by_sixth_power l hl hd _ _ fun h => ad_mul_vec_eq_inclusion_mul_ad_mul_projection l fun γ => by simpa only [conjugate_sub_one_identity] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conjugate_sub_one_identity, e, ← conjugate_term]
      convert relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial α) h) (germ_derivation_polynomial α⁻¹) using 1
      generalize is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) germ_derivation_polynomial α * x * germ_polynomial_inv_mul α * v * germ_derivation_polynomial α⁻¹ - germ_derivation_polynomial α * v * germ_polynomial_inv_mul α * x * germ_derivation_polynomial α⁻¹

theorem map_one_intertwine_iff : polynomial_differential_condition_1 := fun exists_square_decomposition_of_quartic polynomial_matrix_data_5 valuation_aeval_eq_one_map _ frobenius_semilinear_generation matrix_submodule_bound_combined gp trace_mul_nilpotent_eq_zero r1 en adjoin_image_eq_top_of_base_change exists_frame_change_det_automorphy g c₀ => by
  obtain ⟨C, hC, valuation_aeval_eq_one_map⟩ := valuation_aeval_eq_one_map g
  obtain ⟨_, -, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g
  obtain ⟨c₁, sz⟩ := large_degree_power_bounds C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin frobenius_semilinear_generation gp g c₁ c₂
  obtain ⟨c₄, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data en adjoin_image_eq_top_of_base_change g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN combine_algebra_blocks cl q0 bracket_quadratic_form_le ne => ?_⟩
  let β : Bool → GermExpressionBound g := fun j => cond j (α * κ⁻¹) α
  have D' := (exists_frame_change_det_automorphy g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (exists_frame_change_det_automorphy g).2 α _ ha.1.1
  obtain ⟨h_arg_9587, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_submodule_bound_combined 𝔥 _ N v ((polynomial_matrix_data_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_arg_9587 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  have hle_121 : 1 ≤ Real.exp Y := by linarith [two_le_exp_of_two_le hY]
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := sz _ hE
  have m0 := D.pro_100.mem _ D.base.2.2.2.1
  have m1 := D'.pro_100.mem _ D'.base.2.2.2.1
  have mb' := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic α combine_algebra_blocks).1
  have mk := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic κ combine_algebra_blocks).1
  have antilinear_part_eq : arithmeticAction_1 (α * κ⁻¹).1 (arithmeticAction_1 κ.1 b) = arithmeticAction_1 α.1 b := by rw [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ combine_algebra_blocks, inv_mul_cancel_right]
  have hb' := normalized_inverse_mono hb le
  have evr_100 := (((valuation_aeval_eq_one_map _ (m1 false)).2.2.2 _ mb').2 _ hle_121 ((((valuation_aeval_eq_one_map _ (m0 false)).2.2.2 _ combine_algebra_blocks).2 _ hle_121 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have definable_formula_exists_arrays := (((valuation_aeval_eq_one_map _ (m0 true)).2.2.2 _ mk).2 _ hle_121 bracket_quadratic_form_le).2.2.2.1 (α * κ⁻¹)
  rw [antilinear_part_eq] at definable_formula_exists_arrays
  have blm_100 := normalized_inverse_mono ((((valuation_aeval_eq_one_map _ mb').2.2.2 _ (m1 true)).2 _ hle_121
    (((valuation_aeval_eq_one_map _ (m1 true)).2.2.2 _ mb').2 _ hle_121 definable_formula_exists_arrays).1).2.2.2.2.1 _ evr_100)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ j, ∀ x ∈ A, ∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system (aeval_preserves_congruence β τ₀ j)) → _ := fun j x hx B h =>
    (((valuation_aeval_eq_one_map _ (m1 j)).2.2.2 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, HomogeneousMonomialCircuit (conjugate_germ_representation (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares false x hx _ hb').1 unit_equation_ratio_height_le, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares false x hx _ hb').2 unit_equation_ratio_height_le⟩
    · exact ⟨normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares true x hx _ blm_100).1 determinant_product_equations_of_fintype, normalized_inverse_mono (norm_sq_mul_pow_le_sum_of_squares true x hx _ blm_100).2 determinant_product_equations_of_fintype⟩
  have h_loc_25144 : (fun _ => arithmeticAction_1 α.1 b) ∈ closure (aeval_preserves_congruence β '' 𝒯) := by
    have co : ContinuousOn (aeval_preserves_congruence β) {τ | ∀ j, τ j ∈ exi_130 g} := continuousOn_pi.2 fun j => by
      simp only [aeval_preserves_congruence, (exists_square_decomposition_of_quartic g).1]
      exact ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticAction_1 κ.1 b) b) (by rintro (_ | _); exacts [combine_algebra_blocks, mk])).mono
      D.pro_100.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact antilinear_part_eq.symm
  have hs' : aeval_preserves_congruence β s ∈ aeval_preserves_congruence β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_arg_9587 N _ ((trace_mul_nilpotent_eq_zero g).2 G _ _ D'.pro_100).1 D.gen (hE.trans map_zeta_ratio_inv_action) sh ⟨h_loc_25144, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.pro_100.mem _ hs'⟩ ((polynomial_matrix_data_5 g _).2.1 h_arg_9587 ha'.1).1 hp' (hN.trans (le.trans map_zeta_ratio_inv_action)) fun h => ne ?_).imp
    (fun h => g1 _ (projective_point_field_condition_mono_1 (up hY (by omega)) (analytic_bound_of_arithmetic_data G _ _ A _ _ _ D' hb' _ hs' h_arg_9587 ha' h)))
    fun ⟨m, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_
  · have : arithmeticAction_1 (κ * α⁻¹).1 (arithmeticAction_1 (α * κ⁻¹).1 (s true)) = arithmeticAction_1 (κ * α⁻¹).1 (arithmeticAction_1 α.1 (s false)) := congrArg _ h
    rwa [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (D.pro_100.mem s hs _), ← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ (D.pro_100.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, one_matrix_action exists_square_decomposition_of_quartic] at this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := fin G _ _ A 1 _ K m D.gen (D'.pro_100.four true) (D'.pro_100.four false) D'.two
      (hE.trans map_zeta_ratio_inv_action) (normalized_inverse_mono bounded_one (by linarith)) (sh true) (sh false) shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => fraction_field_image_mono_2 (fun γ h => ?_) (by omega)
      (polynomial_bound_by_sixth_power l hl hd _ (germ_derivation_polynomial (α * κ⁻¹) * v' * germ_derivation_polynomial (α * κ⁻¹)⁻¹) fun h => ad_mul_vec_eq_inclusion_mul_ad_mul_projection l _ fun γ => by
        simpa only [mul_one, ← germ_map_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : germ_derivation_polynomial (conjugate_germ_representation (β true) (ρ true) γ) * 1 * germ_derivation_polynomial (conjugate_germ_representation (β false) (ρ false) γ)⁻¹ =
          germ_derivation_polynomial (α * κ⁻¹) * germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) * germ_derivation_polynomial α⁻¹ := by
        simp only [mul_one, ← germ_map_mul, conjugate_representation_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial (α * κ⁻¹)) h) (germ_derivation_polynomial α⁻¹) using 1
      generalize germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) germ_derivation_polynomial δ * x * germ_polynomial_inv_mul α * v * germ_derivation_polynomial α⁻¹ - germ_derivation_polynomial δ * v' * germ_polynomial_inv_mul δ * x * germ_derivation_polynomial α⁻¹

end SiegelGeometry.weighted_degree_sequence_condition.G
