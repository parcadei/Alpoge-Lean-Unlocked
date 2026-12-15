import P.ExistsResidueSpecialization_M45429
import P.ExistsPositiveTraceRatio_M89270
import P.ExistsMatrixBoundOfWronskian_M72816
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
section
variable {n W : ℕ} {D H : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : complex_coordinate_condition D.n ℝ} {q : ℚ}
  {y : complex_coordinate_condition H.n ℝ} {γ : matrix_transformation_group D.n} {γ' : matrix_transformation_group H.n}
namespace LieStructureConstants
variable (I : LieStructureConstants n W D H l φ ψ c q)
include I
end LieStructureConstants
theorem germ_bound_of_lie_structure_constants (w : measure_family_condition) (z : differential_independence_condition_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 12) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun k => ∀ W D H l φ ψ c q, LieStructureConstants n W D H l φ ψ c q → ∀ y ∈ H.X,
    (GermExpressionBound H W y → GermExpressionBound D (W ^ k) (exists_positive_trace_ratio φ *ᵥ y + c)) ∧ (GermExpressionBound D W (exists_positive_trace_ratio φ *ᵥ y + c) → GermExpressionBound H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := matrix_bound_of_germ w z n
  obtain ⟨c2, b⟩ := height_subset_of_affine_relations w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := a H W y (pairing_condition_of_abs_det_le 1) I.o' s (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans I.o.2.2.2))
      ((arithmetic_action_block_formula 1 y).symm.trans ((congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, matrix_submodule_bound_combined⟩ := I.exists_commuting_span_generators (k := c1 + 2) m (s1.trans (even_height_inequalities_mono (pow_le_restrict_scalars I.o.exists_rescaled_parameter_bounds (by omega)))) mul_vec_eq_zero_of_det_ne_zero
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.pow_mul_mem_of_span_mul_le m).1 t1 (matrix_submodule_bound_combined fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := a D W _ l I.o s I.L.i I.dl (I.L.pow_mul_mem_of_span_mul_le m).2
  obtain ⟨k, com_109, e⟩ := I.L.exi_145 I.dp I.twm_100 m
  refine b H _ y ((k • (exists_positive_trace_ratio ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ com_109).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • exists_positive_trace_ratio ψ *ᵥ u, k • exists_positive_trace_ratio ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.bracket_map_of_fixed_vector (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.intertwine_and_conjugate_hom, I.L.trace_matrix_mul_vec_eq_zero, add_zero] using
    apply_mem_span_image_of_mem_span (k • (exists_positive_trace_ratio ψ).mulVecLin) mul_vec_eq_zero_of_det_ne_zero
end
variable {D H : IsHypersurfacePresentation} {n W : ℕ} {T r : ℝ}
theorem theta_level_of_differential_independence (h : differential_independence_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 33) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun k => ∀ W D l y, AffineRelationSystem n W D → D.OrderedFamilyIso D l → rational_matrix_bound_2 W l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) →
    ∃ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, wronskian_valuation_bounds_mono a.2.1
    ((add_two_pow_le_pow o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem exists_wronskian_of_affine_relation (h : differential_independence_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 34) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun k => ∀ W D, AffineRelationSystem n W D → ∃ x, WronskianValuationBounds D (W ^ (k + 1)) x := (theta_level_of_differential_independence h n).projective_point_condition_mono fun _ h W D o =>
  (h W D (pairing_condition_of_abs_det_le 1) _ o (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans o.2.2.2))
    ⟨base_point_mem_1, by rw [base_change_matrix_eq, matrix_lift_one, one_mulVec]⟩).imp fun _ a => a.2
theorem lie_structure_norm_bound (w : measure_family_condition) (h : differential_independence_1) (z : polynomial_system_hypothesis_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 35) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun k => ∀ W D H l φ ψ c q Γ, LieStructureConstants n W D H l φ ψ c q → Sig_100 D Γ W →
    ∃ Γ', Sig_100 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ := by
  obtain ⟨c0, s⟩ := exists_matrix_bound_of_wronskian w n
  obtain ⟨c1, h⟩ := exists_wronskian_of_affine_relation h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, w⟩ := w n
  obtain ⟨b, h_loc_15278, evr_100, blm_100⟩ : ∃ b, PolynomialMethods.FiniteVariableFamily.EtaleSolution (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (max ((c0 + 1 + 1) * n) (3 * curve_point_vanishing_of_fiber_hypotheses + (1 + (n * 3 + 7))))) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * curve_point_vanishing_of_fiber_hypotheses + (1 + (n * 3 + 7)) ≤ b := ⟨_, .transfer_definable_iff_from_distinguished_model le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, exists_rational_intertwiner_of_weight_vanishing⟩ := h W H I.o'
  have tez_100 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono tez_100
  replace v : Sig_100 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans tez_100⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v exists_rational_intertwiner_of_weight_vanishing
  have t := I.o.exists_rescaled_parameter_bounds
  replace tez_100 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (matrix_transformation_group H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', intertwines_mul e e', intertwines_mul f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [pairing_condition_of_abs_det_le], by simp [pairing_condition_of_abs_det_le]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, inverse_intertwines e, inverse_intertwines f⟩ }
  have t1 : ∀ δ : H.norm_kronecker_eq_mul 3, WronskianValuationBounds H W (exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! wronskian_valuation_bounds_transform (N := 1) (congruence_subgroup_decomposition (inv_mem δ.2)).1 (inv_eq_right_inv (inverse_factor_mul_eq_one δ.1).2 ▸ aeval_mul_pow_mem_int_range _) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 lift_compatibility_of_intertwining _ level_subgroup_of_matrix_and_polynomial using fun δ : H.norm_kronecker_eq_mul 3 => s2 l _ I.L.i (matrix_condition_mono I.dl tez_100) (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, mem_subfield_of_algebraic_sequence, -⟩ := I.exists_commuting_span_generators (t1 δ).1 subset_rfl (span_height_vectors_eq_top B trivial)
    exact wronskian_bounds_of_group_data I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).exists_rescaled_parameter_bounds (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).1 (span_mono u1 mem_subfield_of_algebraic_sequence) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (pow_le_restrict_scalars t evr_100)))
  have j : Function.Injective fun a : H.norm_kronecker_eq_mul 3 ⧸ Γ'.subgroupOf (H.norm_kronecker_eq_mul 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) = pairing_condition_of_abs_det_le (γ δ')⁻¹ * pairing_condition_of_abs_det_le (γ δ) := lift_mul_eq_lift_add _ _
    have e1 : pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) * l = l * pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← lift_compatibility_of_intertwining, e, ← mul_one (p δ').1, ← (inverse_factor_mul_eq_one (γ δ')).1, ← mul_assoc (p δ').1, lift_compatibility_of_intertwining, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (inverse_factor_mul_eq_one _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.exists_residue_specialization (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have constantZero_1 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have mul_106 := exists_automorphism_independent I.o.1 t ((finite_family_of_congruent_lift (v.1 (g1 δ))).2 _ (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).1) ((finite_family_of_congruent_lift (v.1 (g1 δ'))).2 _ (I.L.pow_mul_mem_of_span_mul_le (t1 δ').1).1)
      (e ▸ level_subgroup_of_matrix_and_polynomial δ) (level_subgroup_of_matrix_and_polynomial δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 constantZero_1.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), lift_mul_eq_lift_add, ← mulVec_mulVec, ← mulVec_sub, quadratic_form_map_mul_vec (finite_family_of_congruent_lift (v.1 (g1 δ'))).1, ← base_change_matrix_eq,
      show bifiltration_and_deriv_compatibility_of_over _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (trace_ratio_mul_vec_comp e2 _) (I.sub_one_annihilates_and_commutes_ad (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.eventually_bounded_family_relation_of_mem_adjoin, I.L.intertwine_and_conjugate_hom, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at mul_106
    rw [deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product, arithmetic_action_block_formula, mulVec_mulVec, ← matrix_transform_mul_1, show pairing_condition_of_abs_det_le _ * pairing_condition_of_abs_det_le δ'.1⁻¹ = pairing_condition_of_abs_det_le γ' * pairing_condition_of_abs_det_le δ.1⁻¹ from (lift_mul_eq_lift_add _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (lift_mul_eq_lift_add _ _)), matrix_transform_mul_1, ← mulVec_mulVec] at k
    have z0 := (matrix_reduction_of_auxiliary_bounds (t1 δ').1).dot_mul_vec_nonneg_of_mem (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ') *ᵥ exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ.1⁻¹) *ᵥ y - exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k mul_106 z0
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.twm_100 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left mul_106 (by positivity)))
    have := (zero_free_polydisc_mul t (by exact_mod_cast add_two_pow_le_pow I.o.2.2.2 le_rfl le_rfl curve_point_vanishing_of_fiber_hypotheses : (W + W + 2 : ℝ) ^ curve_point_vanishing_of_fiber_hypotheses ≤ _) ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by positivity)).trans
      (pow_le_restrict_scalars (j := b + 1) t (blm_100.trans b.le_succ))
    have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at scaled_product_le_scaled_sq
    exact (scaled_product_le_scaled_sq.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.exists_residue_specialization (v.1 a) f
    Units.ext (matrix_transfer_injective (analytic_growth_of_local_bounds (exi_111.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (sum_pow_le_power I.o.2.2.2 tez_100 tez_100 le_rfl c2)))⟩, fun _ => .rfl⟩
end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
