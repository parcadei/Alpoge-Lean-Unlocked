import P.ExistsBoundedConjugateCocharacter_M64289

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : IteratedIdealBounds r ℚ} {f : WittCoordinateLift (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem polarization_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem div_eq_of_homogeneous_elimination_1 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem WeightedAutomorphyFactor.eval_fixed_of_mem (H : WeightedAutomorphyFactor) {γ : GermExpressionBound (g + r)} {T : WittCoordinateLift (g + r)} (a : laurent_series_compatible γ) (t : T ∈ theta_coordinate_value_pow_four_transform g r) :
    arithmeticAction_1 γ.1 (arithmeticAction_1 γ⁻¹.1 T) = T ∧ arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 T) = T :=
  ⟨by rw [← H.siegel_arithmetic_action_mul (laurent_series_compatible.exi_104 a) a t, mul_inv_cancel, scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic],
    by rw [← H.siegel_arithmetic_action_mul a (laurent_series_compatible.exi_104 a) t, inv_mul_cancel, scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic]⟩
def exists_base_coordinates_of_galois_stable_line (H : WeightedAutomorphyFactor) {κ : Type} (θ : WittCoordinateLift (g + r) → κ → ℂ) : Subgroup (GermExpressionBound (g + r)) where
  carrier := {γ | laurent_series_compatible γ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (θ T) (θ (arithmeticAction_1 γ.1 T))}
  one_mem' := ⟨laurent_series_compatible.tendsto_of_flat_valuation_transfer, fun T _ => by rw [scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic]; exact homogeneous_elimination_refl _⟩
  mul_mem' := fun a b => ⟨laurent_series_compatible.mul a.1 b.1, fun T t => by
    rw [H.siegel_arithmetic_action_mul b.1 a.1 t]; exact div_eq_of_homogeneous_elimination_1 (b.2 T t) (a.2 _ (H.aeval_mem_valuation_subring_2 b.1 t))⟩
  inv_mem' := fun a => ⟨laurent_series_compatible.exi_104 a.1, fun T t => polarization_symm (by
    have := a.2 _ (H.aeval_mem_valuation_subring_2 (laurent_series_compatible.exi_104 a.1) t); rwa [(H.eval_fixed_of_mem a.1 t).1] at this)⟩
theorem exists_finite_coset_representatives {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def max_le_norm_shift_add (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def scaled_from_cols_weight_le (t : ℚ) (T : WittCoordinateLift (g + r)) : WittCoordinateLift (g + r) := Matrix.of fun i j => max_le_norm_shift_add g t i * max_le_norm_shift_add g t j * T i j
theorem twisted_sum_real_smul {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (t • A) = (t : ℂ) • exists_nonzero_twisted_power_sum A := by ext i j; simp [exists_nonzero_twisted_power_sum]
theorem real_matrix_map_smul {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : exists_positive_trace_ratio (t • A) = (t : ℝ) • exists_positive_trace_ratio A := by ext i j; simp [exists_positive_trace_ratio]
theorem field_range_rational_scaling (t : ℚ) (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) :
    scaled_from_cols_weight_le t (field_range_le_of_ratios_generate τ v s) = field_range_le_of_ratios_generate τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [field_range_le_of_ratios_generate, e, twisted_sum_real_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [scaled_from_cols_weight_le, max_le_norm_shift_add, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem scale_inverse_cancel {t u : ℚ} (h : t * u = 1) (T : WittCoordinateLift (g + r)) : scaled_from_cols_weight_le t (scaled_from_cols_weight_le u T) = T := by
  have : ∀ i : Fin (g + r), max_le_norm_shift_add g t i * max_le_norm_shift_add g u i = 1 := fun i => by
    unfold max_le_norm_shift_add; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [scaled_from_cols_weight_le, Matrix.of_apply]
  linear_combination (max_le_norm_shift_add g t j * max_le_norm_shift_add g u j * T i j) * this i + T i j * this j
theorem smul_argument_eq_smul_index (t : ℚ) (μ : IteratedIdealBounds r ℚ) (S : WittCoordinateLift r) : exists_galois_equivariant_injection μ ((t : ℂ) • S) = exists_galois_equivariant_injection (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [exists_galois_equivariant_injection, exists_galois_equivariant_injection, this, Matrix.mul_smul, Matrix.smul_mul]
theorem WeightedAutomorphyFactor.scalar_pullback_properties (H : WeightedAutomorphyFactor) (t : ℚ) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : scaled_from_cols_weight_le t T ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (scaled_from_cols_weight_le t T) = local_component_lifting T ∧
    is_semisimple_ad_of_commuting (scaled_from_cols_weight_le t T) = ((t * t : ℚ) : ℂ) • is_semisimple_ad_of_commuting T ∧ scaled_from_cols_weight_le t T = pull (t • 1) T ∧
    ∀ S, scaled_from_cols_weight_le t (T + idempotent_glue_mul g S) = scaled_from_cols_weight_le t T + idempotent_glue_mul g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have bracket_quadratic_form_le : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (1 : IteratedIdealBounds r ℚ)) = 1 ∧ exists_positive_trace_ratio (1 : IteratedIdealBounds r ℚ) = 1 := by simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
  rw [pull, field_range_rational_scaling, H.local_component_lifting_recover hτ v hs, H.quotient_parameter_reconstruction hτ v hs, H.recover_semisimple_parameter hτ v hs]
  refine ⟨H.pow_mul_mem_of_span_mul_le hτ _ (hs.smul _), H.local_component_lifting_recover hτ _ (hs.smul _), H.recover_semisimple_parameter hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [real_matrix_map_smul, twisted_sum_real_smul, bracket_quadratic_form_le.1, bracket_quadratic_form_le.2]; simp [smul_smul]
  · rw [← H.add_block_eq_reconstruct hτ v hs, field_range_rational_scaling, smul_add, H.add_block_eq_reconstruct hτ _ (hs.smul _)]
theorem FourierJacobiConditions.scaled_from_cols_weight_le (H : WeightedAutomorphyFactor) (t : ℚ) (h : FourierJacobiConditions M k μ f) : FourierJacobiConditions M k ((t * t) • μ) fun T => f (scaled_from_cols_weight_le t T) := by
  obtain ⟨C, p, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨h.integral_of_derivation_valuation_bounds.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => max_le_norm_shift_add g t i * max_le_norm_shift_add g t j * T i j)
    (by fun_prop) fun T a => (H.scalar_pullback_properties t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.scalar_pullback_properties t a).2.2.2.2, h.idx _ (H.scalar_pullback_properties t a).1 _ (s.smul _), smul_argument_eq_smul_index]
  · have := b _ (H.scalar_pullback_properties t a).1
    rwa [(H.scalar_pullback_properties t a).2.1, (H.scalar_pullback_properties t a).2.2.1, smul_argument_eq_smul_index] at this
theorem WeightedAutomorphyFactor.field_range_transform (H : WeightedAutomorphyFactor) (t : ℚ) {γ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition γ γ₀ b c) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g)
    (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r} (hs : s.IsSymm) : scaled_from_cols_weight_le t (arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ v s)) = field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 τ)
      (toR (exists_derivation_over_algebraic_extension γ₀.1) * ((t : ℝ) • v) + exists_positive_trace_ratio (t • nat_matrix_cast b))
      (((t * t : ℚ) : ℂ) • s + exists_nonzero_twisted_power_sum (valuation_of_directional_difference (exists_derivation_over_algebraic_extension γ₀.1) (t • nat_matrix_cast b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.exists_lift_of_arithmetic_action hτ v hs d, field_range_rational_scaling, smul_add, smul_add, real_matrix_map_smul, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← twisted_sum_real_smul]
  congr 3
  simp only [valuation_of_directional_difference, bilinear_operation_bound, real_matrix_map_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem cast_matrix_int_smul {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : nat_matrix_cast ((N : ℤ) • b) = (N : ℚ) • nat_matrix_cast b := by
  ext i j; simp only [nat_matrix_cast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem WeightedAutomorphyFactor.matrix_relation_of_modular_compatibility (H : WeightedAutomorphyFactor) {N : ℕ} (is_compatible_lie_extension : 0 < N) {γ δ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition δ γ₀ b c)
    (e : padic_operator_condition γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) = arithmeticAction_1 δ.1 (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  rw [H.field_range_transform _ e hτ v hs, field_range_rational_scaling, H.exists_lift_of_arithmetic_action hτ _ (hs.smul _) d, cast_matrix_int_smul, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem scalar_of_preserves_annihilator (N : ℕ) (b : is_projective_tensor_power g r ℤ) (c : IteratedIdealBounds r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((nat_matrix_cast ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    nat_matrix_cast ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((nat_matrix_cast b)ᵀ * J (Fin g) ℚ * nat_matrix_cast b)) := by
  simp only [cast_matrix_int_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem WeightedAutomorphyFactor.lift (H : WeightedAutomorphyFactor) (N : ℕ) {δ : GermExpressionBound (g + r)} {γ₀ b c} (d : padic_operator_condition δ γ₀ b c) :
    ∃ γ, padic_operator_condition γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (congruent_at_prime N γ₀.1 1 → congruent_at_prime N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.exists_extension_of_transcendence_basis γ₀ ((N : ℤ) • b) (d.auxiliary_polynomial_substitution_1.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j))), by
      rw [scalar_of_preserves_annihilator, Matrix.smul_apply, d.corrected_block_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨j, rfl⟩ := (spe_100 g r).surjective j
  have a : ((γ.1 (spe_100 g r i) (spe_100 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (spe_100 g r i) (spe_100 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [rel_index_bound_and_finite_cover, scalar_of_preserves_annihilator, cast_matrix_int_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [rel_index_bound_and_finite_cover] at b'
  simp only [eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (spe_100 g r i) (spe_100 g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (spe_100 g r i) (spe_100 g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [exists_derivation_over_algebraic_extension, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem WeightedAutomorphyFactor.drop (H : WeightedAutomorphyFactor) {N : ℕ} (is_compatible_lie_extension : 0 < N) {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ) (h : congruent_at_prime (N * N) γ.1 1) :
    ∃ δ, laurent_series_compatible δ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, scaled_from_cols_weight_le (N : ℚ)⁻¹ (arithmeticAction_1 γ.1 T) = arithmeticAction_1 δ.1 (scaled_from_cols_weight_le (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (spe_100 g r i) (spe_100 g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (spe_100 g r i) (spe_100 g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.exists_extension_of_transcendence_basis γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.auxiliary_polynomial_substitution_1.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.corrected_block_apply i j
    rw [scalar_of_preserves_annihilator, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.admissible_on_group, fun T t => H.matrix_relation_of_modular_compatibility is_compatible_lie_extension e d t⟩

def exists_integral_adjoint_separator (x y : power_series_order_ideal g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem characteristic_locus_eq_local_eval (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [exists_integral_adjoint_separator, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem separator_swap (x y : power_series_order_ideal g → ℝ) : exists_integral_adjoint_separator y x = -exists_integral_adjoint_separator x y := by
  rw [characteristic_locus_eq_local_eval, characteristic_locus_eq_local_eval, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem series_add_integer (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (m : power_series_order_ideal g → ℤ) : complex_series_value τ (y + fun i => (m i : ℝ)) =
    ex ((exists_integral_adjoint_separator (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * complex_series_value τ y := by
  unfold complex_series_value
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← scaled_corrections_mem_valuation_subring.determinant_product_equations_add, ← mul_one (ex (_ + (_ - _))), ← scaled_corrections_mem_valuation_subring.quadratic_exp_invariant_int_shift (∑ j, n j * m (.inl j)), ← scaled_corrections_mem_valuation_subring.determinant_product_equations_add, characteristic_locus_eq_local_eval]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem theta_transform_up_to_scalar (hM : 0 < M) (w : power_series_order_ideal g → ℤ) (x : FiniteRelationWitnesses g M) : ∃ (x' : FiniteRelationWitnesses g M) (ζ : ℂ), ∀ (τ : WittCoordinateLift g) y,
    exi_113 M τ (y + fun i => (w i : ℝ) / M) x * ex (-(exists_integral_adjoint_separator (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * exi_113 M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : FiniteRelationWitnesses g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : power_series_order_ideal g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold exi_113 weight_lt_of_boundary_bound
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((exists_integral_adjoint_separator (fun i => l i) q - exists_integral_adjoint_separator p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, series_add_integer, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← scaled_corrections_mem_valuation_subring.determinant_product_equations_add, ← scaled_corrections_mem_valuation_subring.determinant_product_equations_add, ← scaled_corrections_mem_valuation_subring.determinant_product_equations_add]
  congr 2
  simp only [exists_integral_adjoint_separator, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem quadratic_phase_formula (o : analytic_index_space r) (β v : is_projective_tensor_power g r ℝ) : exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter o) (exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound β v)) =
    ex (-(exists_integral_adjoint_separator (β *ᵥ fun j => exi_110 o j) (v *ᵥ fun j => exi_110 o j) : ℂ) / 2) := by
  have a : ∀ A : IteratedIdealBounds r ℝ, (fun j => (exi_110 o j : ℂ)) ⬝ᵥ exists_nonzero_twisted_power_sum A *ᵥ (fun j => (exi_110 o j : ℂ)) =
      ((fun j => (exi_110 o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (exi_110 o j : ℝ)) : ℝ) := fun A => by
    simp [exists_nonzero_twisted_power_sum, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : is_projective_tensor_power g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = exists_integral_adjoint_separator (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [exists_integral_adjoint_separator, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [theta_term_eq_quadratic_exponential, a, bilinear_operation_bound, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, separator_swap]
  congr 2; simp; ring

end is_admissible_matrix.subfield_descent
