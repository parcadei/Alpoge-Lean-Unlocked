import P.ExistsBoundedCounterexampleCondition_M46449
import P.PadicComplexValuation_M34871
import P.IsolateWeightComponent_M46480
import P.WeightedMonomialMem_M37336

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
open Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.Lie finite_scale_index.L Complex Submodule
open Module (finrank)
open Top (BoundedLieFiltration FermionicVacuumRelations)
variable {D : IsHypersurfacePresentation} {E : BoundedLieFiltration} (p : FermionicVacuumRelations D E) {V : Submodule ℂ (complex_coordinate_condition D.n ℂ)} {t x y : complex_coordinate_condition D.n ℂ} {i j : Fin p.m} {σ : InvariantTensorStabilizer}

theorem siegel_lattice_integrality (d : i ≠ j) (a : x ∈ exists_uniform_bound_of_small_sq_integral (p.U i)) (b : y ∈ exists_uniform_bound_of_small_sq_integral (p.U j)) : B D.L x y = 0 := commutator_mem_scalar_extension (V := ⊥) (fun u c w e => by
  rw [← bilinear_form_transform, mem_matrix_centralizer_iff.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem sixth_power_dyadic_bound (h : ∀ j, exists_uniform_bound_of_small_sq_integral (p.U j) ≤ V) (x) : x ∈ V :=
  linear_map_mem_of_span.2 (fun _ m => iSup_le (a := aeval_eq_zero_iff_of_prime_relation V) (fun j _ c => h j (mem_image_subspace_iff.2 c)) (p.sum.1.ge m)) (Top.U.top_coordinate_bound x)
theorem bilinear_map_preserves_weight_space (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := mem_bilinear_preimage_iff.1 (sixth_power_dyadic_bound p (fun i u a => mem_bilinear_preimage_iff.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [eval_eq_zero_of_mapped_theta_vanishing _ a b, exists_bounded_polynomial_coefficients (siegel_lattice_integrality p d a (wronskian_index_le_integral_bound _ b))]) x)
theorem log_104 (j σ i) : S σ ((p.P j).e i) ∈ exists_uniform_bound_of_small_sq_integral (p.U j) := (p.P j).gen.1.2 σ i
theorem ad_annihilates_of_nilpotent_projection (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (sixth_power_dyadic_bound p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (eval_complexity_bound x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := sixth_power_dyadic_bound p (fun j => by
  have k : ∀ u, permuted_coordinate_valuation_gap (W (p.P j)) ≤ (permuted_coordinate_valuation_gap (W (p.P j))).comap (B D.L u) := fun u => coordinate_closure_mono fun σ y c => by
    rw [mem_comap, bracket_semilinear_equivariance]; exact tensor_action_mem_image σ (bilinear_map_preserves_weight_space p j _ y c)
  exact (A.gen (p.P j) (W := permuted_coordinate_valuation_gap (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => tensor_action_mem_image σ (basis_vector_mem i)).trans
    (coordinate_closure_mono (h j))) x
def T : Submodule ℂ (complex_coordinate_condition D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem mem_coordinate_space_iff : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem matrix_transform_compatible_tensor : matrix_transform_compatible (T p) := fun ρ t h => (mem_coordinate_space_iff p).2 fun j σ i =>
  let ⟨a, e⟩ := (mem_coordinate_space_iff p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← action_symm_cancel ρ (S σ _), ← action_map_binary_operation, ← map_smul_semilinear, reindex_reindex_1 ρ.symm, e]⟩
theorem base_point_mem_locus : block_mem_lie_algebra_iff D.y₀ ∈ T p := (mem_coordinate_space_iff p).2 fun _ σ i => ⟨_, (con_105 _ σ i).symm⟩
theorem specialized_coefficient_mem (j k) : specialize_at_vanishing_parameter (p.P j) k ∈ T p := (mem_coordinate_space_iff p).2 fun i σ l => by
  have m : specialize_at_vanishing_parameter (p.P j) k ∈ W (p.P j) := bracket_mem (basis_vector_mem k) (coordinate_mem_generated_set k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.PadicComplexValuation E σ (.refl ℂ)
    · exact (preserves_or_negates_weights p.cm q).elim (fun h => ⟨_, ((h _ _ (matrix_pair_basis _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (matrix_pair_basis _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((exi_200 _).adjoint_commutator_estimate (p.prime_power_move_estimate j).1 (fun z => q z.symm) m (basis_vector_mem l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (siegel_lattice_integrality p d (wronskian_index_le_integral_bound _ m) (log_104 p i σ l)).symm⟩
variable {p}
theorem bilinear_vanishes_on_subspace (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := ad_annihilates_of_nilpotent_projection p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((mem_coordinate_space_iff p).1 a j σ i) ((mem_coordinate_space_iff p).1 b j σ i)
  have := eval_complexity_bound (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem mem_of_pairing_zero (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (mem_coordinate_space_iff p).2 fun j σ i => by
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (matrix_pair_basis _ i) ((exi_200 _).e0 i)
    ⟨bilinear_map_preserves_weight_space p j _ _ (basis_vector_mem i), fun k => by
      rw [eval_complexity_bound, (matrix_pair_basis _ i).2, map_smul, bracket_semilinear_equivariance, h _ (matrix_transform_compatible_tensor p _ _ (specialized_coefficient_mem p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [bracket_semilinear_equivariance, ← e, map_smul_semilinear]⟩
theorem exists_linear_weight_action (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, matrix_pair_compatible_1 (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (mem_coordinate_space_iff p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (exists_alg_equiv_of_fixed_values.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (exi_200 _).lowering_eq_inv_smul_raising i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem pairing_eq_zero_of_weight_sum_ne_zero {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ y = 0 := by
  have := ad_skew_adjoint (L := D.L) t x y
  rw [← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def prod_ratio_le_of_pointwise_le (x : complex_coordinate_condition D.n ℂ) : Fin 2 → complex_coordinate_condition D.n ℂ := ![x, S exists_alg_equiv_of_fixed_values x]
def pow_ratio_bounds_of_mul_eq (x : complex_coordinate_condition D.n ℂ) (_ : Fin 1) : complex_coordinate_condition D.n ℂ := B D.L x (S exists_alg_equiv_of_fixed_values x)
abbrev log_product_ratio_le_matrix_bound (x : complex_coordinate_condition D.n ℂ) := permuted_coordinate_valuation_gap (Set.range (prod_ratio_le_of_pointwise_le x))
abbrev exists_minor_with_bounded_coordinates_1 (x : complex_coordinate_condition D.n ℂ) := permuted_coordinate_valuation_gap (Set.range (pow_ratio_bounds_of_mul_eq x))
theorem bilinear_mem_span_of_mem_span {a b} (c : a ∈ span ℂ (Set.range (prod_ratio_le_of_pointwise_le x))) (e : b ∈ span ℂ (Set.range (prod_ratio_le_of_pointwise_le x))) : B D.L a b ∈ span ℂ (Set.range (pow_ratio_bounds_of_mul_eq x)) := by
  have t : B D.L x (S exists_alg_equiv_of_fixed_values x) ∈ span ℂ (Set.range (pow_ratio_bounds_of_mul_eq x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show prod_ratio_le_of_pointwise_le x 0 = x from rfl, show prod_ratio_le_of_pointwise_le x 1 = S exists_alg_equiv_of_fixed_values x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, fderiv_chart_comp_symm, prod_linear_combinations_eq_det_smul (S exists_alg_equiv_of_fixed_values x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem sup_minor_span_le (s : matrix_transform_compatible V) (a : x ∈ V) (b : B D.L x (S exists_alg_equiv_of_fixed_values x) ∈ V) : log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x ≤ V :=
  sup_le (fun _ => linear_map_mem_of_span_1 .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s exists_alg_equiv_of_fixed_values _ a)⟩) fun _ => linear_map_mem_of_span_1 .id fun σ _ => s σ _ b
theorem le_sup_matrix_bounds : matrix_transform_compatible (log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (permuted_coordinates_compatible σ u b) (permuted_coordinates_compatible σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : matrix_pair_compatible_1 (p.P j) v x)
include h
theorem exists_simultaneous_valuation_decomposition : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ matrix_pair_compatible_1 (p.P j) u (prod_ratio_le_of_pointwise_le x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.exists_alg_equiv_of_fixed_values⟩
theorem exists_congruent_lift_of_small_coordinates (i) : prod_ratio_le_of_pointwise_le x i ∈ W (p.P j) := (exists_simultaneous_valuation_decomposition h i).choose_spec.2.1
theorem map_padic_mul_vec (i) : pow_ratio_bounds_of_mul_eq x i ∈ W (p.P j) := bracket_mem h.1 h.exists_alg_equiv_of_fixed_values.1
theorem exists_product_coeff_of_bounded_degree (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (prod_ratio_le_of_pointwise_le x i)) = c • S σ (prod_ratio_le_of_pointwise_le x i) :=
  let ⟨_, e⟩ := exists_linear_weight_action (matrix_transform_compatible_tensor p σ.symm t a) j
  ⟨_, by rw [bracket_semilinear_equivariance, e _ _ (exists_simultaneous_valuation_decomposition h i).choose_spec.2, map_smul_semilinear]⟩
theorem trace_ad_mul_ad_eq_dot_product : exists_minor_with_bounded_coordinates_1 x ≤ T p := fun _ => linear_map_mem_of_span_1 .id fun σ _ => matrix_transform_compatible_tensor p σ _ (mem_of_pairing_zero fun t a => by
  obtain ⟨c, e⟩ := exists_linear_weight_action a j
  rw [pow_ratio_bounds_of_mul_eq, eval_complexity_bound, e _ _ h, e _ _ h.exists_alg_equiv_of_fixed_values]; simp)
theorem maps_to_sup (t) (a : t ∈ T p) : ∀ w ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x, B D.L t w ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, bilinear_vanishes_on_subspace a (trace_ad_mul_ad_eq_dot_product h e), add_zero]
  refine mem_sup_left (linear_map_mem_of_span_1 (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := exists_product_coeff_of_bounded_degree h a σ i
  rw [e]
  exact smul_mem _ c (tensor_action_mem_image σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem analytic_comparison_of_trace : log_product_ratio_le_matrix_bound x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => faithful_killing_representation D.mem (matrix_transform_compatible_tensor p exists_alg_equiv_of_fixed_values) (fun w b => exists_bounded_polynomial_coefficients (bilinear_vanishes_on_subspace (base_point_mem_locus p) b)) w a.2 fun t b => by
  obtain ⟨l, analytic_at_of_local_condition⟩ := exists_vec_mul_ne_zero (p.P j) v0
  rw [← toBilin'_apply']
  refine linear_map_mem_of_span_1 ((toBilin' (scaled_mul_mem_filtration D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := exists_simultaneous_valuation_decomposition h i
  show toBilin' (scaled_mul_mem_filtration D.L ℂ) (S σ (prod_ratio_le_of_pointwise_le x i)) t = 0
  rw [toBilin'_apply']
  refine pairing_eq_zero_of_weight_sum_ne_zero (t := S σ (specialize_at_vanishing_parameter (p.P j) l)) (by rw [← action_map_binary_operation, e.2, map_smul_semilinear]) ((bilinear_vanishes_on_subspace (matrix_transform_compatible_tensor p σ _ (specialized_coefficient_mem p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using analytic_at_of_local_condition
variable (x0 : x ≠ 0)
include x0
theorem image_mem_span (σ) (a : A.PadicComplexValuation E σ (.refl ℂ)) (i) : S σ (prod_ratio_le_of_pointwise_le x i) ∈ span ℂ (Set.range (prod_ratio_le_of_pointwise_le x)) := by
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  have max_le_norm_shift_add : ∀ u y, u = v ∨ u = -v → matrix_pair_compatible_1 (p.P j) u y → y ∈ span ℂ (Set.range (prod_ratio_le_of_pointwise_le x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.exists_alg_equiv_of_fixed_values (stabilizer_map_ne_zero x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := exists_simultaneous_valuation_decomposition h i
  exact (preserves_or_negates_weights p.cm a).elim (fun e => max_le_norm_shift_add _ _ b (e _ _ c)) fun e => max_le_norm_shift_add _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem adjoint_orbit_functions : ∀ t ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x, ∀ w ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x, B D.L t w ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (maps_to_sup h t (trace_ad_mul_ad_eq_dot_product h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, prod_linear_combinations_eq_det_smul u w]
  refine add_mem (mem_sup_right (linear_map_mem_of_span_1 (B D.L u) (fun ρ k => linear_map_mem_of_span_1 ((B D.L).flip (S ρ (prod_ratio_le_of_pointwise_le x k))) (fun σ i => ?_) c) c'))
    (neg_mem (maps_to_sup h w (trace_ad_mul_ad_eq_dot_product h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, bracket_semilinear_equivariance, reindex_reindex_1]
  by_cases c : A.PadicComplexValuation E (σ.trans ρ.symm) (.refl ℂ)
  · exact map_span_mem_2 ρ (bilinear_mem_span_of_mem_span (image_mem_span h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact exists_bounded_polynomial_coefficients ((congrArg (S ρ) ((exi_200 _).adjoint_commutator_estimate (p.prime_power_move_estimate j).1 c (exists_congruent_lift_of_small_coordinates h i) (exists_congruent_lift_of_small_coordinates h k))).trans (map_zero _))
theorem com_109 : B D.L x (S exists_alg_equiv_of_fixed_values x) ≠ 0 := fun z => by
  obtain ⟨l, analytic_at_of_local_condition⟩ := exists_vec_mul_ne_zero (p.P j) v0
  refine x0 (faithful_killing_representation D.mem (W := span ℂ (Set.range (prod_ratio_le_of_pointwise_le x))) (fun w => map_span_range_mem (S exists_alg_equiv_of_fixed_values) (image_mem_span h v0 x0 exists_alg_equiv_of_fixed_values fun _ _ => id))
    (fun w => map_span_range_mem (B D.L (block_mem_lie_algebra_iff D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (prod_ratio_le_of_pointwise_le x i) = c • prod_ratio_le_of_pointwise_le x i⟩ := exists_product_coeff_of_bounded_degree h (base_point_mem_locus p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine map_span_range_mem (toBilin' (scaled_mul_mem_filtration D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact pairing_eq_zero_of_weight_sum_ne_zero (h.2 l) (h.2 l) (add_self_eq_zero.not.2 analytic_at_of_local_condition)
  · have := ad_skew_adjoint (L := D.L) x (specialize_at_vanishing_parameter (p.P j) l) (S exists_alg_equiv_of_fixed_values x)
    rw [← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left analytic_at_of_local_condition
theorem finrank_and_independence_of_span : finrank ℂ ↥(log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x) = 3 * finrank ℂ ↥((log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x) ⊓ T p) := by
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  obtain ⟨d, mollify_support_and_fderiv⟩ := R.dim D.mem (p.prime_power_move_estimate j).1 p.cm
  obtain ⟨l, analytic_at_of_local_condition⟩ := exists_vec_mul_ne_zero (p.P j) v0
  have d2 := mollify_support_and_fderiv 2 (prod_ratio_le_of_pointwise_le x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (specialize_at_vanishing_parameter (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.exists_alg_equiv_of_fixed_values.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using analytic_at_of_local_condition)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (stabilizer_map_ne_zero (σ := exists_alg_equiv_of_fixed_values) x0)⟩) (exists_congruent_lift_of_small_coordinates h) (image_mem_span h v0 x0)
  have d1 := mollify_support_and_fderiv 1 (pow_ratio_bounds_of_mul_eq x) (linearIndependent_unique_iff.2 (com_109 h v0 x0)) (map_padic_mul_vec h) fun σ a _ => by
    rw [pow_ratio_bounds_of_mul_eq, action_map_binary_operation]; exact bilinear_mem_span_of_mem_span (image_mem_span h v0 x0 σ a 0) (image_mem_span h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (log_product_ratio_le_matrix_bound x) (exists_minor_with_bounded_coordinates_1 x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (trace_ad_mul_ad_eq_dot_product h)).trans (analytic_comparison_of_trace h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (trace_ad_mul_ad_eq_dot_product h), analytic_comparison_of_trace h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem pairing_eq_zero_of_dot_eq_zero {q} (R : EquivariantProjection (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x) : B D.L (S σ.symm (block_mem_lie_algebra_iff D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.PadicComplexValuation E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (block_mem_lie_algebra_iff D.y₀)) (S ρ (g i)) = 0) → y ∈ permuted_coordinate_valuation_gap (Set.range g) → B D.L (S σ.symm (block_mem_lie_algebra_iff D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    linear_map_mem_of_span_1 (B D.L (S σ.symm (block_mem_lie_algebra_iff D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.PadicComplexValuation E ρ (.refl ℂ)
      · rw [R.id _ ((exi_200 _).wronskian_locus_stable p.cm e (a i)), b ρ e]
      · rw [R.exists_common_exceptional_integer D.mem (p.prime_power_move_estimate j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (map_padic_mul_vec h) (fun ρ _ i => bilinear_vanishes_on_subspace (matrix_transform_compatible_tensor p _ _ (base_point_mem_locus p)) (trace_ad_mul_ad_eq_dot_product h (tensor_action_mem_image ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (exists_congruent_lift_of_small_coordinates h) (fun ρ e i => map_span_range_mem (B D.L _) (N := ⊥) (fun i => ?_) (image_mem_span h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := exists_simultaneous_valuation_decomposition h i
  rw [mem_bot, ← symm_action_action σ (prod_ratio_le_of_pointwise_le x i), ← action_map_binary_operation, c.con_105 p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem exists_finite_valuation_cover_2 (al : p.box_parametrization_principle) (definable_coordinate_bounds : LocalPeriodChart (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := exists_even_dot_product (𝓜 := Set.range (p.P j).μ) (p.P j).operator_relations_of_anticommutation.1 (p.prime_power_move_estimate j).2.1 (p.prime_power_move_estimate j).2.2.1 ⟨_, exists_alg_equiv_of_fixed_values, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) definable_coordinate_bounds
  obtain ⟨m, m1, dot_product_singleton_words⟩ := isolate_weight_component D.mem (stabilizer_map_ne_zero x0) (h.con_105 p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero dot_product_singleton_words)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem eq_zero_of_nilpotent_ad_1 {q u} (R : EquivariantProjection (p.P j) q) (z : B D.L (S σ.symm (block_mem_lie_algebra_iff D.y₀)) (q *ᵥ A.intermediate_field_of_polynomial_hypotheses u) = 0) (a : u ∈ p.U j)
    (padic_value_prime_zpow : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have map_zeta_ratio_inv_action : ∀ w ∈ W (p.P j), B D.L (A.intermediate_field_of_polynomial_hypotheses u - q *ᵥ A.intermediate_field_of_polynomial_hypotheses u) w = 0 := fun w b => by
    rw [prod_linear_combinations_eq_det_smul, map_sub, ← R.adjoint_commutator_estimate, R.id _ (by rw [prod_linear_combinations_eq_det_smul]; exact neg_mem (bilinear_map_preserves_weight_space p j _ w b)), sub_self, neg_zero]
  have pl : A.PadicComplexValuation E ((σ.trans exists_alg_equiv_of_fixed_values).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := logarithmic_size_estimate (x := S σ (q *ᵥ A.intermediate_field_of_polynomial_hypotheses u)) (by
    have := R.map_coefficients_of_algebra_compatibility D.mem (x := S ((σ.trans exists_alg_equiv_of_fixed_values).trans σ.symm) (A.intermediate_field_of_polynomial_hypotheses u - q *ᵥ A.intermediate_field_of_polynomial_hypotheses u)) fun w b => by
      rw [← action_symm_cancel ((σ.trans exists_alg_equiv_of_fixed_values).trans σ.symm) w, ← action_map_binary_operation, map_zeta_ratio_inv_action _ ((exi_200 _).wronskian_locus_stable p.cm (σ := ((σ.trans exists_alg_equiv_of_fixed_values).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, matrix_action_invariant, mulVec_sub, R.id _ ((exi_200 _).wronskian_locus_stable p.cm pl (R.mem _)), sub_eq_zero, ← reindex_reindex_1, ← reindex_reindex_1] at this
    exact ((congrArg (S σ) this).trans (action_symm_cancel _ _)).symm)
  have matrix_relation_of_mem : ad D.L ℂ (q *ᵥ A.intermediate_field_of_polynomial_hypotheses u) = q * ad D.L ℂ (A.intermediate_field_of_polynomial_hypotheses u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul, ← R.adjoint_commutator_estimate, prod_linear_combinations_eq_det_smul (A.intermediate_field_of_polynomial_hypotheses u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.intermediate_field_of_polynomial_hypotheses u)) := (congrArg IsNilpotent (ad_complexification_1 u)).mpr (padic_value_prime_zpow.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.intermediate_field_of_polynomial_hypotheses u)) := by
    rw [matrix_relation_of_mem]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.adjoint_commutator_estimate _ w) n0
  have tez_100 : ad D.L ℝ D.y₀ *ᵥ w = 0 := block_map_injective (by rw [coordinates_ad_mul_vec, hw, bracket_semilinear_equivariance, z, map_zero]; exact funext fun _ => rfl)
  have twm_100 : w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [block_pairing_formula, hw, semilinear_pairing_eq, dot_killing_mul_vec_eq_trace_2, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := fib_100.MatrixNorm_1.centralizer_eq_zero_of_nonneg_killing (mem_connectedComponentIn D.mem) tez_100 twm_100.ge
  rw [show q *ᵥ A.intermediate_field_of_polynomial_hypotheses u = 0 from by_contra fun z => stabilizer_map_ne_zero z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at map_zeta_ratio_inv_action
  refine rat_matrix_map_injective ((ad_annihilates_of_nilpotent_projection p fun i ρ c => ?_).trans coordinate_map_zero_2.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [bracket_semilinear_equivariance, matrix_action_invariant, map_zeta_ratio_inv_action _ (basis_vector_mem c), map_zero]
  · exact siegel_lattice_integrality p e (mem_image_subspace_iff.2 a) (log_104 p i ρ c)
theorem matrix_comparison_of_valuative_condition (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (al : p.box_parametrization_principle) {v} (v0 : v ≠ 0) (definable_coordinate_bounds : LocalPeriodChart (p.A j) v) (h : matrix_pair_compatible_1 (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, root_coroot_compatibility D.y₀ (aeval_eq_zero_iff_of_prime_relation (T p)) U ∧ S σ x ∈ exists_uniform_bound_of_small_sq_integral U := by
  have e1 := recover_compatible_subspace a2 (le_sup_matrix_bounds (x := x))
  have variable_degree_and_coeff_le : S σ x ∈ exists_uniform_bound_of_small_sq_integral (aeval_eq_zero_iff_of_prime_relation (log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x)) := e1.ge (mem_sup_left (tensor_action_mem_image σ ⟨0, rfl⟩))
  have self_adjoint_projection_unit : ∀ u ∈ aeval_eq_zero_iff_of_prime_relation (log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x), ad D.L ℝ D.y₀ *ᵥ cartier_operator_of_perfect_field u ∈ derivation_residue_set (aeval_eq_zero_iff_of_prime_relation (log_product_ratio_le_matrix_bound x ⊔ exists_minor_with_bounded_coordinates_1 x)) := fun u a => by
    rw [← root_coordinate_mem, e1, coordinates_ad_mul_vec]; exact maps_to_sup h _ (base_point_mem_locus p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, ad_mul_vec_mem_invariant_space (adjoint_orbit_functions h v0 x0), self_adjoint_projection_unit⟩, fun U s le u a => ?_⟩, ad_mul_vec_mem_invariant_space (maps_to_sup h), ?_, fun u a padic_value_prime_zpow => ?_⟩, variable_degree_and_coeff_le⟩
  · have := map_mem_of_subspace_condition (B D.L (block_mem_lie_algebra_iff D.y₀)) (V := exists_uniform_bound_of_small_sq_integral U) (fun u a =>
      (congrArg (· ∈ exists_uniform_bound_of_small_sq_integral U) (coordinates_ad_mul_vec D.y₀ (cartier_operator_of_perfect_field u))).mp (root_coordinate_mem.2 (le ⟨self_adjoint_projection_unit u a, _, rfl⟩))) variable_degree_and_coeff_le
    rw [h.con_105 p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := stabilizer_maps_root_space σ.symm _ this
    rw [symm_action_action] at xU
    exact mem_image_subspace_iff.1 (sup_minor_span_le stabilizer_maps_root_space xU (commutator_mem_scalar_extension (fun u a w b => by rw [← bilinear_form_transform]; exact mem_image_subspace_iff.2 (s u a w b)) xU (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values x xU)) a)
  · rw [← finrank_complexification, ← finrank_complexification, map_inf_eq_inf, e1, recover_compatible_subspace a2 (matrix_transform_compatible_tensor p), finrank_and_independence_of_span h v0 x0]
  · obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
    obtain ⟨τ, z⟩ := exists_finite_valuation_cover_2 h x0 al definable_coordinate_bounds
    exact eq_zero_of_nilpotent_ad_1 R (pairing_eq_zero_of_dot_eq_zero h v0 x0 R z a) (mem_image_subspace_iff.1 (sup_minor_span_le stabilizer_maps_root_space (wronskian_index_le_integral_bound _ h.1) (wronskian_index_le_integral_bound _ (map_padic_mul_vec h 0)) a)) padic_value_prime_zpow
theorem residue_set_isup_le {n : ℕ} {Q : RootCorootAxioms n → Prop} : derivation_residue_set (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, derivation_residue_set U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, derivation_residue_set U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show cartier_operator_of_perfect_field u ∈ (⨆ U, ⨆ _ : Q U, derivation_residue_set U) from mem_iSup_of_mem U (mem_iSup_of_mem b (rational_cast_mem_real_span c))
  exact mul_vec_mem_of_generators.2 this
theorem mem_iff_ad_vanishes (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (a) : a ∈ aeval_eq_zero_iff_of_prime_relation (T p) ↔ ∀ b ∈ aeval_eq_zero_iff_of_prime_relation (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => rat_matrix_map_injective ?_, fun h => subspace_membership_iff.2 (mem_of_pairing_zero fun t c => ?_)⟩
  · rw [bilinear_form_transform, coordinate_map_zero_2, bilinear_vanishes_on_subspace (subspace_membership_iff.1 c) (subspace_membership_iff.1 d)]
  · rw [← recover_compatible_subspace a2 (matrix_transform_compatible_tensor p)] at c
    rw [prod_linear_combinations_eq_det_smul, neg_eq_zero, ← mem_bot ℂ]
    exact map_mem_of_subspace_condition (B D.L (A.intermediate_field_of_polynomial_hypotheses a)) (fun b d => exists_bounded_polynomial_coefficients (by rw [← bilinear_form_transform, h b d, coordinate_map_zero_2])) c
theorem root_coroot_comap_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (al : p.box_parametrization_principle) {U₀} (h₀ : ∀ U, root_coroot_compatibility D.y₀ (aeval_eq_zero_iff_of_prime_relation (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((exists_uniform_bound_of_small_sq_integral U₀).comap (B D.L (block_mem_lie_algebra_iff D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, definable_coordinate_bounds, h⟩ := a
  · exact exists_bounded_polynomial_coefficients (bilinear_vanishes_on_subspace (base_point_mem_locus p) (matrix_transform_compatible_tensor p σ _ (specialized_coefficient_mem p j i)))
  rw [h.con_105 p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact exists_bounded_polynomial_coefficients (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := matrix_comparison_of_valuative_condition a2 al v0 definable_coordinate_bounds h x0 z
  exact smul_mem _ _ (map_mem_of_subspace_condition .id (fun u c => mem_image_subspace_iff.2 (h₀ U a c)) b)
theorem exi_138 (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : eventual_linear_change_height_criterion := fun D ⟨E, p, al⟩ => by
  refine ⟨aeval_eq_zero_iff_of_prime_relation (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, mem_iff_ad_vanishes a2, le_trans ?_ residue_set_isup_le⟩
  · rw [(mem_iff_ad_vanishes a2 a).1 c b d]; exact zero_mem _
  · rw [← root_coordinate_mem, recover_compatible_subspace a2 (matrix_transform_compatible_tensor p)]; exact base_point_mem_locus p
  rintro _ ⟨w, rfl⟩
  rw [← root_coordinate_mem, mulVecLin_apply, coordinates_ad_mul_vec, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (root_coroot_comap_bound a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension
