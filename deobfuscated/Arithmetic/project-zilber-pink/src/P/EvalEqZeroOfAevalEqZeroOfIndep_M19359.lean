import P.ExistsCommonPeriodModIdeal_M09508

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (GermExpressionBound g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

def ThetaLevelHypotheses {G : ℕ} {ι : Type} (e : ι → power_series_order_ideal G → ℤ) : Subgroup (GermExpressionBound G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def extended_automorphy_subgroup (H : WeightedAutomorphyFactor) (Γ : Subgroup (GermExpressionBound g)) (n : ℕ) : Subgroup (GermExpressionBound (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ ThetaLevelHypotheses fun j : Fin n => Pi.single (spe_100 g (n + 1) (.inr (.inr j.succ))) 1
def eval_eq_zero_of_aeval_eq_zero_of_indep (T : WittCoordinateLift (g + (n + 1))) (y : Fin n → ℂ) : height_parameters_1 g n := (local_component_lifting T, eve_101 (local_component_lifting T) fun i => elliptic_quotient_parameter T i 0, y)
def transform_germ_index (γ : GermExpressionBound (g + (n + 1))) (p : height_parameters_1 g n) : height_parameters_1 g n := eval_eq_zero_of_aeval_eq_zero_of_indep (arithmeticAction_1 γ.1 (exists_combined_theta_data p)) p.2.2
def conjugate_commutation_criterion (g n : ℕ) (t : ℂ) : WittCoordinateLift (g + (n + 1)) := idempotent_glue_mul g (t • single 0 0 1)

theorem is_symm_smul_single_zero {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : IteratedIdealBounds (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem symmetric_single_perturbation (y : Fin n → ℂ) (t : ℂ) : (eta_100 y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (is_symm_smul_single_zero t)
theorem cast_matrix_is_isotropic (l : power_series_order_ideal g → ℤ) : (nat_matrix_cast (commuting_span_involution_bound n l))ᵀ * J (Fin g) ℚ * nat_matrix_cast (commuting_span_involution_bound n l) = 0 := by
  rw [nat_matrix_cast, map_span_matrix _ Int.cast_zero, Matrix.mul_assoc, mul_column_eq_column_mul_vec_1, transpose_mul_eq_dot_single]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem rat_cast_int_matrix_mul_vec (A : upper_half_plane_relation g ℤ) (l : power_series_order_ideal g → ℤ) : toR (exists_derivation_over_algebraic_extension A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, exists_derivation_over_algebraic_extension, mulVec, dotProduct]
theorem period_translation_formula (τ : WittCoordinateLift g) (v w : power_series_order_ideal g → ℝ) : eve_101 τ v + eve_101 τ w = eve_101 τ (v + w) := by
  rw [eve_101, eve_101, eve_101, ← mulVec_add]; congr 1; funext i; simp
theorem mem_extended_subspace_iff_scalar_single {S : WittCoordinateLift (n + 1)} : S ∈ extend_matrix_subspace ℂ (successor_subspace n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : IteratedIdealBounds (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem is_symm_of_mem_successor : ∀ S ∈ successor_subspace n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact is_symm_smul_single_zero a
theorem eval_shifted_monomial_1 {μ : IteratedIdealBounds (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : exists_galois_equivariant_injection μ (eta_100 y + t • single 0 0 1) = eval_product_coeff_relation (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (eta_100 y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, eta_100, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [exists_galois_equivariant_injection, e, eval_product_coeff_relation, eval_product_coeff_relation, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : WeightedAutomorphyFactor) {γ δ : GermExpressionBound (g + (n + 1))} {p q : height_parameters_1 g n} {T : WittCoordinateLift (g + (n + 1))}
theorem exists_subgroup_matrix_decomposition (h : γ ∈ extended_automorphy_subgroup H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : power_series_order_ideal g → ℤ) (x : ℤ), padic_operator_condition γ γ₀ (commuting_span_involution_bound n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.projection_eq_of_decomposition d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (spe_100 g _ x) (spe_100 g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (spe_100 g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = commuting_span_involution_bound n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.corrected_block_apply
  simp only [cast_matrix_is_isotropic, smul_zero, sub_zero] at k
  have shifted_commutator_sandwich_eq_zero : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (spe_100 g _ (.inr (.inl 0))) (spe_100 g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k shifted_commutator_sandwich_eq_zero d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.auxiliary_polynomial_substitution_1.apply, shifted_commutator_sandwich_eq_zero]; simp [(Fin.succ_ne_zero i).symm]
  · rw [shifted_commutator_sandwich_eq_zero]; simp [(Fin.succ_ne_zero j).symm]

theorem exists_germ_in_orbit {γ₀ : GermExpressionBound g} (h : γ₀ ∈ Γ) (l : power_series_order_ideal g → ℤ) : ∃ γ ∈ extended_automorphy_subgroup H Γ n, padic_operator_condition γ γ₀ (commuting_span_involution_bound n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.exists_extension_of_transcendence_basis γ₀ (commuting_span_involution_bound n l) (is_symm_smul_single_zero ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [cast_matrix_is_isotropic]⟩
  refine ⟨γ, ⟨⟨d.admissible_on_group, γ₀, h, (H.projection_eq_of_decomposition d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (spe_100 g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [rel_index_bound_and_finite_cover, cast_matrix_is_isotropic]
  rcases x with i | i | i <;> simp [eval_sum_elim_eq_algebra_map_mul, nat_matrix_cast, commuting_span_involution_bound, Pi.single_apply, one_apply]

include H
theorem arithmetic_action_symmetric {γ₀ : GermExpressionBound g} {l : power_series_order_ideal g → ℤ} {x : ℤ} (d : padic_operator_condition γ γ₀ (commuting_span_involution_bound n l) ((x : ℚ) • single 0 0 1)) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) {s : WittCoordinateLift (n + 1)} (hs : s.IsSymm) : arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) s) =
      field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 τ) (commuting_span_involution_bound n (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - exists_integral_adjoint_separator (fun i => l i) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : exists_positive_trace_ratio (nat_matrix_cast (commuting_span_involution_bound n l)) = commuting_span_involution_bound n fun i => (l i : ℝ) := by
    rw [nat_matrix_cast, map_span_matrix _ Int.cast_zero, exists_positive_trace_ratio, map_span_matrix _ Rat.cast_zero]; simp
  rw [H.exists_lift_of_arithmetic_action hτ _ hs d, valuation_of_directional_difference, e, mul_column_eq_column_mul_vec_1, ← commuting_span_bound_add, bilinear_operation_bound, Matrix.mul_assoc, Matrix.mul_assoc, mul_column_eq_column_mul_vec_1, transpose_mul_eq_dot_single, mul_column_eq_column_mul_vec_1, transpose_mul_eq_dot_single,
    ← exists_integral_adjoint_separator, ← exists_integral_adjoint_separator, separator_swap]
  clear * -
  congr 2
  ext i j
  simp only [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem evaluation_translation {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) {s : WittCoordinateLift (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    eval_eq_zero_of_aeval_eq_zero_of_indep (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) s) y = (τ, eve_101 τ v, y) := by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, H.local_component_lifting_recover hτ _ hs, H.quotient_parameter_reconstruction hτ _ hs]; rfl
theorem pushout_add_conjugate_invariant (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : eval_eq_zero_of_aeval_eq_zero_of_indep (T + conjugate_commutation_criterion g n t) y = eval_eq_zero_of_aeval_eq_zero_of_indep T y := by
  rw [eval_eq_zero_of_aeval_eq_zero_of_indep, conjugate_commutation_criterion, (H.homogeneous_triple_comparison h (is_symm_smul_single_zero t)).2.1, H.elliptic_parameter_add_period h (is_symm_smul_single_zero t), eval_eq_zero_of_aeval_eq_zero_of_indep]
theorem mem_transform_add_conjugate (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (t : ℂ) : T + conjugate_commutation_criterion g n t ∈ theta_coordinate_value_pow_four_transform g (n + 1) := (H.homogeneous_triple_comparison h (is_symm_smul_single_zero t)).1
theorem arithmetic_action_add_translation (a : laurent_series_compatible γ) (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (t : ℂ) : arithmeticAction_1 γ.1 (T + conjugate_commutation_criterion g n t) = arithmeticAction_1 γ.1 T + conjugate_commutation_criterion g n t :=
  ((H.homogeneous_triple_comparison h (is_symm_smul_single_zero t)).2.2.2 γ a).1
theorem translation_add (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (t u : ℂ) : T + conjugate_commutation_criterion g n t + conjugate_commutation_criterion g n u = T + conjugate_commutation_criterion g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [conjugate_commutation_criterion, conjugate_commutation_criterion, conjugate_commutation_criterion, ← H.add_block_eq_reconstruct hτ v hs, ← H.add_block_eq_reconstruct hτ v hs, ← H.add_block_eq_reconstruct hτ v (hs.add (is_symm_smul_single_zero t)), add_smul, add_assoc]
theorem transform_germ_index_apply {γ₀ : GermExpressionBound g} {l : power_series_order_ideal g → ℤ} {x : ℤ} (d : padic_operator_condition γ γ₀ (commuting_span_involution_bound n l) ((x : ℚ) • single 0 0 1)) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) (y : Fin n → ℂ) : transform_germ_index γ (τ, eve_101 τ v, y) =
      (arithmeticAction_1 γ₀.1 τ, eve_101 (arithmeticAction_1 γ₀.1 τ) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [transform_germ_index, combined_theta_data_apply, arithmetic_action_symmetric H d hτ v (symmetric_single_perturbation y _), evaluation_translation H (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ) _ ((symmetric_single_perturbation y _).add (is_symm_smul_single_zero _))]
theorem polynomial_specialization_at_rank_one_update (evr_100 : vector_submodule_of_matrix) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : FiniteRelationWitnesses g M) : co M (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (eta_100 y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (eta_100 y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.pow_mul_mem_of_span_mul_le hτ (commuting_span_involution_bound n v) (symmetric_single_perturbation y t)
  rw [coefficient_eq_mul_exp evr_100 m, coefficient_eq_mul_exp evr_100 m, H.quotient_parameter_reconstruction hτ _ (symmetric_single_perturbation y t), H.recover_semisimple_parameter hτ _ (symmetric_single_perturbation y t),
    eval_shifted_monomial_1 (α := Pi.single j 1) (fun i => by simp [exists_bounded_conjugate_cocharacter, exi_110, Pi.single_apply]) hy,
    eval_shifted_monomial_1 (α := 0) (fun i => by simp [exists_bounded_conjugate_cocharacter, exi_110]) hy,
    show (commuting_span_involution_bound n v *ᵥ fun i => (exi_110 (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = commuting_span_involution_bound n v *ᵥ fun i => (exi_110 none i : ℝ) by
      funext i; simp [mulVec, dotProduct, commuting_span_involution_bound, exi_110, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [exists_bounded_conjugate_cocharacter, exi_110, eval_product_coeff_relation, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem exists_arithmetic_translate (core_condition_22 : analytic_continuity_condition_1) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) {T'} (h' : T' ∈ theta_coordinate_value_pow_four_transform g (n + 1)) :
    HomogeneousEliminationData (D.θ T) (D.θ T') ↔ ∃ δ ∈ iterated_ratio_analytic_criterion g (n + 1) M, ∃ t, T' = arithmeticAction_1 δ.1 (T + conjugate_commutation_criterion g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((core_condition_22 g _).2.2 T h).2.2.2.2.2 _ is_symm_of_mem_successor).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (mem_extended_subspace_iff_scalar_single.1 a).imp fun t f => by rw [e, b, ← f, conjugate_commutation_criterion],
    fun ⟨t, e⟩ => ⟨_, ⟨_, mem_extended_subspace_iff_scalar_single.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (general_position_polynomial_transform : polynomial_differential_condition_6)
include general_position_polynomial_transform
omit H in
theorem exists_cone_coordinates (h : p ∈ exists_etale_algebra_of_polynomials g n) : ∃ τ ∈ exi_130 g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, eve_101 τ v, y) := by
  obtain ⟨v, e⟩ := ((general_position_polynomial_transform g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem theta_data_roundtrip (h : p ∈ exists_etale_algebra_of_polynomials g n) : exists_combined_theta_data p ∈ theta_coordinate_value_pow_four_transform g (n + 1) ∧ eval_eq_zero_of_aeval_eq_zero_of_indep (exists_combined_theta_data p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform h
  rw [combined_theta_data_apply]
  exact ⟨H.pow_mul_mem_of_span_mul_le hτ _ (symmetric_single_perturbation y _), evaluation_translation H hτ v (symmetric_single_perturbation y _) y⟩
theorem complex_transform_relation (a : γ ∈ extended_automorphy_subgroup H Γ n) (h : p ∈ exists_etale_algebra_of_polynomials g n) : transform_germ_index γ p ∈ exists_etale_algebra_of_polynomials g n ∧ ∃ t, exists_combined_theta_data (transform_germ_index γ p) = arithmeticAction_1 γ.1 (exists_combined_theta_data p + conjugate_commutation_criterion g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform h
  obtain ⟨γ₀, -, l, x, d⟩ := exists_subgroup_matrix_decomposition H a
  rw [transform_germ_index_apply H d hτ, combined_theta_data_apply, combined_theta_data_apply]
  refine ⟨⟨scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ, hy⟩, mem_of_automorphic_norm_identity (arithmeticAction_1 γ₀.1 τ) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - mem_of_automorphic_norm_identity τ v -
    ((x - exists_integral_adjoint_separator (fun i => l i) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [conjugate_commutation_criterion, ← H.add_block_eq_reconstruct hτ _ (symmetric_single_perturbation y _), arithmetic_action_symmetric H d hτ v ((symmetric_single_perturbation y _).add (is_symm_smul_single_zero _))]
  congr 1
  module
theorem transform_germ_index_mul (a : γ ∈ extended_automorphy_subgroup H Γ n) (b : δ ∈ extended_automorphy_subgroup H Γ n) (h : p ∈ exists_etale_algebra_of_polynomials g n) : transform_germ_index (δ * γ) p = transform_germ_index δ (transform_germ_index γ p) := by
  obtain ⟨t, e⟩ := (complex_transform_relation H general_position_polynomial_transform a h).2
  have m := (theta_data_roundtrip H general_position_polynomial_transform h).1
  rw [transform_germ_index.eq_1 δ, e, ← H.siegel_arithmetic_action_mul a.1.1 b.1.1 (mem_transform_add_conjugate H m t), arithmetic_action_add_translation H (laurent_series_compatible.mul b.1.1 a.1.1) m,
    pushout_add_conjugate_invariant H (H.aeval_mem_valuation_subring_2 (laurent_series_compatible.mul b.1.1 a.1.1) m)]
  rfl
theorem orbit_iff_exists_transform (h : p ∈ exists_etale_algebra_of_polynomials g n) : same_subgroup_orbit Γ p q ↔ ∃ γ ∈ extended_automorphy_subgroup H Γ n, q = transform_germ_index γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform h
  simp only [same_subgroup_orbit, period_translation_formula, ((general_position_polynomial_transform g).1 τ hτ).2, mulVec_add, rat_cast_int_matrix_mul_vec]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := exists_germ_in_orbit (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (transform_germ_index_apply H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := exists_subgroup_matrix_decomposition H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [transform_germ_index_apply H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end is_admissible_matrix.subfield_descent
