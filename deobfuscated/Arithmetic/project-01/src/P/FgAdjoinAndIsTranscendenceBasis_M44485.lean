import P.MulVecMemIdeal_M34291
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology Metric SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData blo_100 matrix_directional_derivative)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem analytic_extension_condition_holds_1 : analytic_extension_condition_6 := by
  intro _ tensor_valuation_bound g p _ _ R
  have e : ∀ J, blo_100 (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = blo_100 R.Hp J ⊗ₖ blo_100 R.Hp J := fun J => by
    ext a b; simp [blo_100]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.mal_100 a ⊗ₖ 1 + 1 ⊗ₖ R.mal_100 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => blo_100 R.Hp (lift_paired_indices y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => (tensor_valuation_bound g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.aev_100 v h w]
    ext a b
    simp only [matrix_directional_derivative, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem span_scalar_tower {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem kronecker_mul_vec_apply_1 {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem derivative_estimate_of_analytic_regularity : derivative_estimate_of_analytic_regularity_1 := by
  intro eventually_det_norm_controls_sum ht scaled_product_le_scaled_sq g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := eventually_det_norm_controls_sum g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (coordinate_linear_map_2 g) (coordinate_linear_map_2 g)
  replace r1 : ∀ γ, R.ρ γ = germ_derivation_polynomial γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (kronecker_mul_vec_apply_1 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.mal_100 a = is_term_add a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := kronecker_mul_vec_apply_1 (.refl _) a 1 (of (Function.curry x))
    have v := kronecker_mul_vec_apply_1 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((coordinate_linear_map_2 g × coordinate_linear_map_2 g) × coordinate_linear_map_2 g × coordinate_linear_map_2 g → ℝ) →ₗ[ℝ] HomogeneousDerivationPolynomial g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => span_scalar_tower _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := scaled_product_le_scaled_sq g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : HomogeneousDerivationPolynomial g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => span_scalar_tower (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (kronecker_mul_vec_apply_1 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [germ_derivation_polynomial, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := span_scalar_tower (p := real_span_of_lattice Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ real_span_of_lattice Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize lift_paired_indices p.2.1 - lift_paired_indices q.2.1 = a at k ⊢
  have u := kronecker_mul_vec_apply_1 s (is_term_add a) 1 (etale_solution_span_pow y)
  have v := kronecker_mul_vec_apply_1 s 1 (-is_term_add a) (etale_solution_span_pow y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-is_term_add a)ᵀ.submatrix s s = is_term_add a by ext x z; simp [is_term_add, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (is_term_add a * etale_solution_span_pow y) (etale_solution_span_pow y * is_term_add a)).symm.subst (motive := (· ∈ real_span_of_lattice Λ)) k

section
variable (R : Type) [CommRing R]
theorem integral_matrix_mul (γ δ : GermExpressionBound g) : integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem integral_matrix_one : integral_matrix_over_ring R (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem integral_matrix_inv (γ : GermExpressionBound g) : integral_matrix_over_ring R γ⁻¹ * integral_matrix_over_ring R γ = 1 := by rw [← integral_matrix_mul, inv_mul_cancel, integral_matrix_one]
def upper_half_plane_endomorphism (γ : GermExpressionBound g) : upper_half_plane_relation g R →ₐ[R] upper_half_plane_relation g R :=
  .ofLinearMap (LinearMap.mulRight R (integral_matrix_over_ring R γ⁻¹) ∘ₗ LinearMap.mulLeft R (integral_matrix_over_ring R γ)) (by simpa using integral_matrix_inv R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (integral_matrix_over_ring R γ⁻¹), integral_matrix_inv]
theorem upper_half_plane_endomorphism_inv_apply (γ : GermExpressionBound g) (a : upper_half_plane_relation g R) : upper_half_plane_endomorphism R γ⁻¹ (upper_half_plane_endomorphism R γ a) = a := by
  simp [upper_half_plane_endomorphism, mul_assoc, ← mul_assoc (integral_matrix_over_ring R γ⁻¹), integral_matrix_inv]
end
theorem action_mem_real_span (γ : GermExpressionBound g) {U U' : Set (upper_half_plane_relation g ℚ)} (h : ∀ a ∈ U, upper_half_plane_endomorphism ℚ γ a ∈ U') {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ real_span_of_rational_matrices U) :
    upper_half_plane_endomorphism ℝ γ Y ∈ real_span_of_rational_matrices U' := span_scalar_tower (upper_half_plane_endomorphism ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [upper_half_plane_endomorphism, integral_matrix_over_ring, Matrix.mul_apply]⟩)

theorem trace_action_inverse (γ : GermExpressionBound g) (a b : upper_half_plane_relation g ℝ) : (upper_half_plane_endomorphism ℝ γ a * b).trace = (a * upper_half_plane_endomorphism ℝ γ⁻¹ b).trace := by
  change (integral_matrix_over_ring ℝ γ * a * integral_matrix_over_ring ℝ γ⁻¹ * b).trace = (a * (integral_matrix_over_ring ℝ γ⁻¹ * b * integral_matrix_over_ring ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem exists_simultaneous_valuation_witness {Γ : Subgroup (GermExpressionBound g)} {U : Set (upper_half_plane_relation g ℚ)} (h : ∀ a ∈ U, holds_for_admissible_forms.germ_subgroup_condition_1 ℝ Γ a) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ real_span_of_rational_matrices U) :
    holds_for_admissible_forms.is_automorphic_at Γ Y := by
  let Ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ → upper_half_plane_relation g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (span_scalar_tower (p := .span ℝ (period_relation_action ℝ '' (Γ : Set (GermExpressionBound g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (period_relation_action ℝ γ - period_relation_action ℝ 1) := funext fun b =>
        (v b).trans (by simp [period_relation_action, integral_matrix_one, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun exists_square_decomposition_of_quartic b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem analytic_differentiation_criterion : analytic_variation_condition := by
  intro tensor_valuation_bound mon analytic_family_continuity count_le_succ_height_mul_pi g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := count_le_succ_height_mul_pi g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => eight_mul_sq_le_add_three_cube p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show complex_of_rooted_direction_system (sym p.2.1) = lift_paired_indices p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at mixed_sum_le_cube
  replace power_growth_estimate_of_le_pow : ∀ q ∈ S, ∀ q' ∈ S, lift_paired_indices q.2.1 - lift_paired_indices q'.2.1 ∈ derivation_residue_set 𝔫 := fun q a q' b => power_growth_estimate_of_le_pow q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, lift_paired_indices (exists_rational_matrix_polynomials γ q.2).1 = upper_half_plane_endomorphism ℝ γ (lift_paired_indices q.2.1) := fun γ q a => ((tensor_valuation_bound g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ derivation_residue_set 𝔫, upper_half_plane_endomorphism ℝ γ Y ∈ derivation_residue_set 𝔫 := fun γ a Y => action_mem_real_span γ fun x hx => by
    refine polynomial_bound_by_sixth_power (𝔫.comap (upper_half_plane_endomorphism ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := action_mem_real_span γ⁻¹ (U' := {x | upper_half_plane_endomorphism ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := upper_half_plane_endomorphism_inv_apply ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (power_growth_estimate_of_le_pow _ (hc.der_100 γ a q b) _ (hc.der_100 γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, upper_half_plane_endomorphism_inv_apply] at this
    exact this
  refine ⟨lift_paired_indices p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (upper_half_plane_endomorphism ℝ γ (lift_paired_indices p.2.1 - A) - (lift_paired_indices p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => exists_simultaneous_valuation_witness (fun a ha => ((analytic_family_continuity g Γ).2 a (mixed_sum_le_cube a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (power_growth_estimate_of_le_pow _ (hc.der_100 γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, trace_action_inverse, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (power_growth_estimate_of_le_pow q hq p hp) a1

def matrix_reindex_condition {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem matrix_reindex_condition.matrix_evaluations_eq_on_domain [Fintype m] [Fintype n] (h : matrix_reindex_condition f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem matrix_reindex_condition.r [Fintype m] [Fintype n] (h : matrix_reindex_condition f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem matrix_reindex_condition.T (h : matrix_reindex_condition f A a) : matrix_reindex_condition f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem matrix_reindex_condition.fg_adjoin_and_is_transcendence_basis (h : matrix_reindex_condition f A a) (h' : matrix_reindex_condition f B b) : matrix_reindex_condition f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem matrix_reindex_condition.exists_bounded_integer_kernel_generators (h : matrix_reindex_condition f A a) (h' : matrix_reindex_condition f B b) : matrix_reindex_condition (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem combined_period_blocks_reindex (c : Bool → upper_half_plane_relation g R) (j : Bool) : matrix_reindex_condition (mul_vec_mem_ideal j) (combine_period_blocks c) (c j) :=
  ⟨by ext; simp [combine_period_blocks_single], fun p r x => by
    obtain ⟨i, q, rfl⟩ := exists_block_inclusion r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [combine_period_blocks_single, this, this.symm]⟩
end

theorem arithmetic_action_sym (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (γ : GermExpressionBound g) {v : invariant_forms_submodule g} (h : v ∈ weight_submonoid g) : arithmeticAction_1 γ.1 (sym v) = sym (act_on_analytic_coordinates γ v) := by
  obtain ⟨a, -, b, -⟩ := (deriv_eq_sub_base_value g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (integral_matrix_over_ring ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem even_theta_of_derivative_estimate : even_theta_of_differential_hypotheses := by
  intro deriv_eq_sub_base_value _ pulled_back_operator_condition shifted_commutator_sandwich_eq_zero weighted_monomial_mem g d e _ _ h S Γ ρ hc hH cn block_diagonal_adjoint lie_bracket_matrix_intertwine
  obtain ⟨evr_100, -, blm_100, b⟩ := pulled_back_operator_condition g
  choose π hπ using evr_100
  have weighted_polynomial_degree : ∀ j, Function.Injective (mul_vec_mem_ideal j : coordinate_linear_map_2 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (initial_term_injective.1 e).2, fun _ _ e => (initial_term_injective.1 e).2⟩
  have complex_coordinate_components : ∀ p ∈ S, p.2.1 = pair_invariant_forms fun j => invariant_form_block j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := block_diagonal_adjoint.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => blm_100 j (hH p a)
  have upper_half_plane_value_1 : ∀ p ∈ S, ∀ j, matrix_reindex_condition (mul_vec_mem_ideal j) (lift_paired_indices p.2.1) (complex_of_rooted_direction_system (sym (invariant_form_block j p.2.1))) := fun p a j =>
    ((congrArg lift_paired_indices (complex_coordinate_components p a)).trans (B p a).2.1).symm ▸ combined_period_blocks_reindex (fun j => lift_paired_indices (invariant_form_block j p.2.1)) j
  have h_loc_25101 : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) γ.1.1 (ρ j γ).1 := fun γ j => (block_diagonal_adjoint.2 γ).symm ▸ combined_period_blocks_reindex _ j
  have bi : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ h_loc_25101 γ⁻¹ j
  have h_loc_15100 : ∀ (γ : Γ) j, matrix_reindex_condition (mul_vec_mem_ideal j) (integral_matrix_over_ring ℝ γ.1) (integral_matrix_over_ring ℝ (ρ j γ)) := fun γ j => by
    rw [integral_matrix_over_ring, block_diagonal_adjoint.2 γ, exists_quartic_binary_map Int.cast Int.cast_zero]; exact combined_period_blocks_reindex _ j
  have extend_rational_matrix_algebra : ∀ (γ : Γ) j Z, (period_relation_action ℝ γ.1 Z).submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j) = period_relation_action ℝ (ρ j γ) (Z.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) := fun γ j Z => by
    rw [period_relation_action, period_relation_action, ← map_inv, ← (h_loc_15100 γ j).matrix_evaluations_eq_on_domain (weighted_polynomial_degree j), ← (h_loc_15100 γ⁻¹ j).r (weighted_polynomial_degree j)]; rfl
  have evr_100 : ∀ j, matrix_reindex_condition (mul_vec_mem_ideal j) (1 : upper_half_plane_relation (g + g) ℝ) 1 := fun j => (block_embedding_alg_hom g ℝ).map_one ▸ combined_period_blocks_reindex 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact blm_100 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.der_100 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (arithmetic_action_sym deriv_eq_sub_base_value _ (blm_100 j (hH p a))).symm⟩
    exact (congrArg (invariant_form_block j) ((congrArg _ (complex_coordinate_components p a)).trans ((B p a).2.2.1 _ _ (block_diagonal_adjoint.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (invariant_form_coordinates_1 g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (h_loc_25101 γ j).1, Matrix.one_apply, (weighted_polynomial_degree j).eq_iff] using lie_bracket_matrix_intertwine γ γ.2 (mul_vec_mem_ideal j p) (mul_vec_mem_ideal j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have ite_101 := fun j => (weighted_polynomial_degree j).prodMap (weighted_polynomial_degree j)
    have bounded_aeval_int := fun j => ((((upper_half_plane_value_1 p hp j).fg_adjoin_and_is_transcendence_basis (upper_half_plane_value_1 q hq j)).exists_bounded_integer_kernel_generators (evr_100 j)).fg_adjoin_and_is_transcendence_basis ((evr_100 j).exists_bounded_integer_kernel_generators ((upper_half_plane_value_1 p hp j).fg_adjoin_and_is_transcendence_basis (upper_half_plane_value_1 q hq j)).T))
    let Ψ : HomogeneousDerivationPolynomial (g + g) ℝ →ₗ[ℝ] HomogeneousDerivationPolynomial g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => span_scalar_tower _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : HomogeneousDerivationPolynomial (g + g) ℤ, y'.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((ite_101 j).prodMap (ite_101 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (real_span_of_lattice Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (shifted_commutator_sandwich_eq_zero _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (mul_vec_mem_ideal j) (mul_vec_mem_ideal j)) (Prod.map (mul_vec_mem_ideal i) (mul_vec_mem_ideal i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, germ_derivation_polynomial, germ_derivation_polynomial, ← ((h_loc_25101 _ j).exists_bounded_integer_kernel_generators (bi _ j).T).matrix_evaluations_eq_on_domain (ite_101 j), ← ((h_loc_25101 _ i).exists_bounded_integer_kernel_generators (bi _ i).T).r (ite_101 i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((bounded_aeval_int j).matrix_evaluations_eq_on_domain (ite_101 j) _ _) ((bounded_aeval_int i).r (ite_101 i) _ _)).subst (motive := (· ∈ real_span_of_lattice Λ)) k
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := weighted_monomial_mem _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j), fun γ => by rw [← extend_rational_matrix_algebra, map_zeta_ratio_inv_action _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := determinant_product_equations_of_fintype p hp
    let Ψ : upper_half_plane_relation (g + g) ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := ⟨⟨fun t => t.submatrix (mul_vec_mem_ideal j) (mul_vec_mem_ideal j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := combined_period_blocks_reindex (fun _ => x) j
    have k : Ψ _ ∈ U := (v (combine_period_blocks fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((extend_rational_matrix_algebra ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (upper_half_plane_value_1 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (weighted_polynomial_degree j) _ _) (t.matrix_evaluations_eq_on_domain (weighted_polynomial_degree j) _ _)).subst (motive := (· ∈ U)) k

end SiegelGeometry.CompatibleRealComplexCoordinates
