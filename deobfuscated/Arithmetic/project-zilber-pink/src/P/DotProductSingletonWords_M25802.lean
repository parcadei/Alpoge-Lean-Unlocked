import P.ExistsResidueSpecialization_M33513
import P.ImageSubspaceLeEvaluation_M30945
import P.ExistsChartForParameterFiber_M21919
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix Complex Filter Topology Metric MvPolynomial finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift complex_family_growth DifferentiablePointGerm)
open finite_scale_index.N.AnalyticPolynomialMaps (polynomial_function_subalgebra field_range_le_of_ratios_generate frame_residual)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
open finite_scale_index.finite_family_element (exists_computable_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def FiniteComparisonData (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ polynomial_function_subalgebra (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem tangent_comparison_of_differentiable_germs (ta : SiegelGeometry.complex_family_growth_of_derivative_test) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : DifferentiablePointGerm w) (h2 : DifferentiablePointGerm s) (h3 : complex_family_growth a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, FiniteComparisonData S (w 0) (s 0) Δ → Δ ∈ U) :
    complex_family_growth (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem exists_branched_fibers_and_pullback (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem comparison_data_of_curve_derivative {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : FiniteComparisonData S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (is_admissible_matrix.N.value_direct_sum_ge_log_card (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (exists_branched_fibers_and_pullback _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem inr_coordinates_polynomial : local_section_family_1 (polynomial_function_subalgebra (ι ⊕ σ)) fun x j => x (.inr j) := fun j => projection_mem_polynomial_subalgebra (Sum.inr j)
theorem local_section_family_sub_const {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : local_section_family_1 𝓡 f) (a : κ → ℂ) : local_section_family_1 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (local_section_family_1.const a j)
omit [Fintype ι] in
theorem linear_map_vanishes_on_tangent {κ : Type} (h : FiniteComparisonData S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (local_section_family_linear_map inr_coordinates_polynomial L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem algebraic_of_affine_coordinates {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : IsHypersurfacePresentation} {y y' : complex_coordinate_condition D.n ℝ} {c : transform_compatible D.n ℂ} {ξ : complex_coordinate_condition D.n ℂ}
def zero_free_polydisc_iff_ring_bifiltration (y : complex_coordinate_condition D.n ℝ) (c : transform_compatible D.n ℂ) (ξ w : complex_coordinate_condition D.n ℂ) : complex_coordinate_condition D.n ℂ := D.pm y *ᵥ (transfer_derivation_bounds (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem translated_section_family {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → transform_compatible D.n ℂ} {ξ w : X → complex_coordinate_condition D.n ℂ} (h1 : theta_conjugation_relation 𝓡 c) (h2 : local_section_family_1 𝓡 ξ)
    (h3 : local_section_family_1 𝓡 w) : local_section_family_1 𝓡 fun x => zero_free_polydisc_iff_ring_bifiltration y (c x) (ξ x) (w x) := (theta_conjugation_relation.const _).aeval_preserves_congruence ((theta_relation_transfer h2.e2).aeval_preserves_congruence (h1.aeval_preserves_congruence h3))
theorem theta_relation_of_coordinate_transform {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → transform_compatible D.n ℂ} (h : theta_conjugation_relation 𝓡 c) (N : ℕ) : theta_conjugation_relation 𝓡 fun x => exists_computable_bound N (c x) :=
  fun i j => sub_mem (theta_conjugation_relation.const ((N : ℂ) • (1 : transform_compatible D.n ℂ)) i j) (h i j)
theorem lattice_sum_last_coordinate (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (z : y ∈ D.X) (u : ProductFieldAutomorphism D (D.e2 ξ)) (t : real_pair_transform_condition D (D.e2 ξ) y y') (k : D.weighted_witt_matrix_condition c y') (N : ℕ) :
    zero_free_polydisc_iff_ring_bifiltration y (exists_computable_bound N c) ξ (D.e2 ξ *ᵥ block_mem_lie_algebra_iff y) = 0 := by
  have connected_invariant_open_comparison := (finite_family_element.differential_height_at_zero y).pm (by ring)
  have scaled_product_le_scaled_sq := congrArg (· *ᵥ block_mem_lie_algebra_iff y) ((((((weighted_projectors_mul_inverse D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, connected_invariant_open_comparison, sub_zero, zero_mulVec, inv_eq_right_inv (specialize_at_vanishing_parameter u)] at scaled_product_le_scaled_sq
  rw [zero_free_polydisc_iff_ring_bifiltration, exists_computable_bound, sub_mulVec, mulVec_sub, mulVec_sub, scaled_product_le_scaled_sq, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (block_mem_lie_algebra_iff _),
    mul_eq_one_comm.1 (specialize_at_vanishing_parameter u), one_mulVec, mulVec_smul, connected_invariant_open_comparison, smul_zero]
theorem period_mul_vec_eq_zero (z : y ∈ D.X) (h1 : c * D.complex_structure_intertwine y = D.complex_structure_intertwine y * c) (h2 : c *ᵥ block_mem_lie_algebra_iff y = 0)
    (e : ∀ i, deriv (fun e : ℂ => zero_free_polydisc_iff_ring_bifiltration y c (e • ξ) (D.e2 (e • ξ) *ᵥ block_mem_lie_algebra_iff y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : complex_coordinate_condition D.n ℂ, local_section_family_1 (analytic_at_subalgebra (0 : ℂ)) fun e => a + e • b := fun a b => analytic_germ_iff_analytic_at.2 (by fun_prop)
  have ana_103 := translated_section_family (y := y) (theta_conjugation_relation.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (ana_103 i)).hasDerivAt).deriv
    simp only [zero_free_polydisc_iff_ring_bifiltration, zero_smul, AnalyticContinuity_13.second_factor_zero, AnalyticDerivative_5.ad_action_eq_commutator, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [zero_free_polydisc_iff_ring_bifiltration, finite_family_element.quadratic_exp_mul_vec, finite_family_element.ad_smul_of_comm_ring, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [finite_family_element.prod_linear_combinations_eq_det_smul, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← IsHypersurfacePresentation.complex_structure_intertwine,
    (finite_family_element.annihilator_eigenvalue_imaginary z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : PeriodDomainRepresentation g}
abbrev WeightedAutomorphyFactor (B : PeriodDomainRepresentation g) (r : ℕ) := is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ
def supported_monomial_degree_bound : WeightedAutomorphyFactor B r →ₗ[ℂ] WittCoordinateLift (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def dot_product_singleton_words : WeightedAutomorphyFactor B r →ₗ[ℂ] complex_coordinate_condition B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def integral_field_realization_norm_of_coords (n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition B.LieDirectSumDecomposition.n ℂ) : WeightedAutomorphyFactor B r →ₗ[ℂ] complex_coordinate_condition B.E.n ℂ := append_linear_map ℂ B.e ∘ₗ (n ∘ₗ restrict_witt_coordinates ∘ₗ supported_monomial_degree_bound).prod dot_product_singleton_words
def preserves_product_and_polynomial (B : PeriodDomainRepresentation g) (r : ℕ) : Set (FiniteRelationWitnesses B r ⊕ (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.weighted_witt_matrix_condition (homogeneous_eval_ne_zero_and_place d) (B.image_kernel_factorizations x) ∧ u = Sum.elim d (smooth_transition_chain_rule x)}
def automorphy_factor_submodule (n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition B.LieDirectSumDecomposition.n ℂ) (c : transform_compatible B.E.n ℂ) (p : B.P r) : Submodule ℂ (WeightedAutomorphyFactor B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ supported_monomial_degree_bound) supported_monomial_degree_bound ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ dot_product_singleton_words) dot_product_singleton_words ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.image_kernel_factorizations p)).mulVecLin ∘ₗ integral_field_realization_norm_of_coords n)
theorem projector_mul_vec_bound {n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition B.LieDirectSumDecomposition.n ℂ} {c : transform_compatible B.E.n ℂ} {p : B.P r} (Δ : WeightedAutomorphyFactor B r) : Δ ∈ automorphy_factor_submodule n c p ↔ (supported_monomial_degree_bound Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ dot_product_singleton_words Δ = dot_product_singleton_words Δ ∧ c *ᵥ (B.E.pm (B.image_kernel_factorizations p) *ᵥ integral_field_realization_norm_of_coords n Δ) = 0 := and_assoc
variable (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) {n : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition B.LieDirectSumDecomposition.n ℂ} (ν : NilpotentPeriodMap B.LieDirectSumDecomposition B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : WeightedAutomorphyFactor B r}
include b hp
section
include ν
theorem addition_formula_derivatives (hx : x ∈ B.X r) :
    ProductFieldAutomorphism B.E (B.E.e2 (integral_field_realization_norm_of_coords n (smooth_transition_chain_rule x - smooth_transition_chain_rule p))) ∧ real_pair_transform_condition B.E (B.E.e2 (integral_field_realization_norm_of_coords n (smooth_transition_chain_rule x - smooth_transition_chain_rule p))) (B.image_kernel_factorizations p) (B.image_kernel_factorizations x) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := finite_family_element.exists_chart_for_parameter_fiber b.ch b.aut frame_residual hp.2
  obtain ⟨l1, -, exi_119⟩ := finite_family_element.exists_chart_for_parameter_fiber b.ch b.aut frame_residual hx.2
  have w : finite_family_element.DifferentialHeightData B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [finite_family_element.DifferentialHeightData, mulVec_sub, shifted_commutator_sandwich_eq_zero, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (finite_family_element.exi_200 frame_residual w w w))
  rw [show integral_field_realization_norm_of_coords n (smooth_transition_chain_rule x - smooth_transition_chain_rule p) = bound_succ_of_transfer B.e (n (is_admissible_matrix.local_component_lifting x.1 - is_admissible_matrix.local_component_lifting p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, paired_embedding_apply B.prod_map_permuted_ratio]
  refine ⟨product_field_automorphism_pair B.prod_map_permuted_ratio ((b.aut _).1 _ (ν.nil _)) u, block_diagonal_pairing B.prod_map_permuted_ratio (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ frame_residual).2.2.2 _ _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2.1 _ _ u).2 ?_)⟩
  rwa [← finite_family_element.exponential_add_of_fixed frame_residual w shifted_commutator_sandwich_eq_zero, sub_add_cancel]

theorem comparison_of_homogeneous_evaluations {N : ℕ} {d : FiniteRelationWitnesses B r → ℂ} (h1 : exists_computable_bound N (homogeneous_eval_ne_zero_and_place d) * B.E.complex_structure_intertwine (B.image_kernel_factorizations p) = B.E.complex_structure_intertwine (B.image_kernel_factorizations p) * exists_computable_bound N (homogeneous_eval_ne_zero_and_place d))
    (h2 : exists_computable_bound N (homogeneous_eval_ne_zero_and_place d) *ᵥ block_mem_lie_algebra_iff (B.image_kernel_factorizations p) = 0) (h : FiniteComparisonData (preserves_product_and_polynomial B r) d (smooth_transition_chain_rule p) Δ) : Δ ∈ automorphy_factor_submodule n (exists_computable_bound N (homogeneous_eval_ne_zero_and_place d)) p := by
  have e1 := linear_map_vanishes_on_tangent h (optional_label_branch ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ supported_monomial_degree_bound - supported_monomial_degree_bound)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := linear_map_vanishes_on_tangent h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ dot_product_singleton_words - dot_product_singleton_words) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ frame_residual).2 _ hx.2).1)
  refine (projector_mul_vec_bound _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, period_mul_vec_eq_zero (image_mem_iff_of_transform hp) h1 h2 fun i => ?_⟩
  have q : local_section_family_1 (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n))) fun u => integral_field_realization_norm_of_coords n ((fun j => u (.inr j)) - smooth_transition_chain_rule p) :=
    local_section_family_linear_map (local_section_family_sub_const inr_coordinates_polynomial (smooth_transition_chain_rule p)) (integral_field_realization_norm_of_coords n)
  have q' : theta_conjugation_relation (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n))) fun u => exists_computable_bound N (homogeneous_eval_ne_zero_and_place fun e => u (.inl e)) :=
    theta_relation_of_coordinate_transform (fun i j => projection_mem_polynomial_subalgebra (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (translated_section_family (y := B.image_kernel_factorizations p) q' q (q.e2.aeval_preserves_congruence (local_section_family_1.const (block_mem_lie_algebra_iff (B.image_kernel_factorizations p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, lattice_sum_last_coordinate b.aut (image_mem_iff_of_transform hp) (addition_formula_derivatives b ν hp hx).1 (addition_formula_derivatives b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem analytic_criterion_of_rational_blocks (exists_square_decomposition_of_quartic : analytic_hypothesis_2) {U : RootCorootAxioms B.E.n} {N : ℕ} {v : FiniteRelationWitnesses B r → ℤ} (pj : B.E.HomogeneousMetricData U N (homogeneous_eval_ne_zero_and_place v)) (hU : B.E.SmallRangeSequence U (B.image_kernel_factorizations p))
    {𝔭 : SiegelGeometry.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ is_admissible_matrix.rational_block_condition A) (h2 : is_admissible_matrix.lie_subspace_compatible 𝔭 p.1) (h3 : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔭 p.1 = is_admissible_matrix.theta_coordinate_value_pow_four_transform g r)
    (h : FiniteComparisonData (preserves_product_and_polynomial B r) (fun e => v e) (smooth_transition_chain_rule p) Δ) : B.D.pm B.D.y₀ *ᵥ dot_product_singleton_words Δ = dot_product_singleton_words Δ ∧ Δ ∈ PeriodDomainRepresentation.sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses (𝔭, U) p) p := by
  have number_field_pair_height := finite_family_element.small_range_sequence_spec hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.count_le_succ_height_mul_pi _ U _ number_field_pair_height
  have t := fun Δ => comparison_of_homogeneous_evaluations b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (finite_family_element.cast_matrix_commutes_complex_structure b.aut hU.1 ((s2 N _ pj _ hU.1).2 number_field_pair_height))
    (finite_family_element.cast_matrix_annihilates_block pj number_field_pair_height hU.2.2)
  refine ⟨((projector_mul_vec_bound Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (comparison_data_of_curve_derivative u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.polynomial_continuity_2 _ U _ number_field_pair_height).1 _ m.2).1, rfl⟩))
  refine (algebraic_of_affine_coordinates ((B.E.pm (B.image_kernel_factorizations p)).mulVecLin ∘ₗ integral_field_realization_norm_of_coords n) (A := B.E.slice U (B.image_kernel_factorizations p)) (B := PeriodDomainRepresentation.sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨finite_family_element.mem_subspace_of_annihilated pj ((projector_mul_vec_bound Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (bound_succ_of_transfer B.e _ _) *ᵥ bound_succ_of_transfer B.e (n (is_admissible_matrix.local_component_lifting (supported_monomial_degree_bound Δ))) (dot_product_singleton_words Δ) = 0 at e
    rw [product_projection_matrix B.prod_map_permuted_ratio, block_mul_vec_pair, ← coordinate_pair_zero (e := B.e), pair_eq_pair_iff_1] at e
    obtain ⟨auxiliary_polynomial_substitution_1, cont_diff_at_smul_fderiv_apply, -⟩ := (projector_mul_vec_bound Δ).1 m
    have e1 : restrict_witt_coordinates (supported_monomial_degree_bound Δ) = 0 := ν.inj _ hp.1.2 _ (auxiliary_polynomial_substitution_1.submatrix _) e.1
    have e2 : dot_product_singleton_words Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ frame_residual).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, cont_diff_at_smul_fderiv_apply, e.2,
        sub_self, mulVec_zero, add_zero])
    have spe_100 : ∀ s : ℂ, is_admissible_matrix.local_component_lifting (p.1 + s • supported_monomial_degree_bound Δ) = is_admissible_matrix.local_component_lifting p.1 := fun s => show restrict_witt_coordinates _ = restrict_witt_coordinates _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • supported_monomial_degree_bound Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (auxiliary_polynomial_substitution_1.smul s), (spe_100 s).symm.subst (motive := (· ∈ SiegelGeometry.exi_130 g)) hp.1.2⟩, ?_⟩,
      (exists_branched_fibers_and_pullback (smooth_transition_chain_rule p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [image_kernel_factorizations, spe_100]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change smooth_transition_chain_rule p (.inr i) = smooth_transition_chain_rule p (.inr i) + s * dot_product_singleton_words Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (exists_square_decomposition_of_quartic g r B (𝔭, U) p ⟨h2, number_field_pair_height⟩).2.1.symm
    rw [(exists_square_decomposition_of_quartic g r B (𝔭, ⊥) p ⟨h2, local_approximation_bound.bot_lie_subspace_properties hU.1⟩).2.1, s1, dyadic_quadratic_valuation_bound, dyadic_quadratic_valuation_bound, bot_inf_eq, (inf_eq_left (a := U)).2, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound.eq_1 B.E ⊥,
      show derivation_residue_set (⊥ : RootCorootAxioms B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨is_admissible_matrix.bounded_aeval_of_common_denominator 0 _ 0 0, (h1 _).2 ((((a.l.scalar_field_condition g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.real_bound_of_theta_relations.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.scalar_field_condition g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem lie_compatible_partial_derivative_sum {𝔩 : SiegelGeometry.Lie (g + r)} (h1 : is_admissible_matrix.lie_subspace_compatible 𝔩 p.1) (h2 : supported_monomial_degree_bound Δ ∈ is_admissible_matrix.eval_eq_sum_of_degree_cover 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ dot_product_singleton_words Δ = dot_product_singleton_words Δ) :
    Δ ∈ PeriodDomainRepresentation.sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨def_101, -, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩, ana_103, -, -, ta, -⟩ := a.l.admissible_continuity g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 ist_100).2 _).1 (matrix_criterion_of_valuation_reduction.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ frame_residual).2 _ hp.2
  have valuation_bound_polynomial_eval : ∀ y ∈ B.D.X, field_range_le_of_ratios_generate (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    AnalyticPolynomialMaps.integral_generator_mod_prime b.aut frame_residual (finite_family_element.exists_chart_for_parameter_fiber b.ch b.aut frame_residual m).2.1 (finite_family_element.exists_chart_for_parameter_fiber b.ch b.aut frame_residual m).2.2
  have l1 := exists_branched_fibers_and_pullback (B.D.co B.D.y₀ p.2) (dot_product_singleton_words Δ)
  have exists_square_decomposition_of_quartic := exists_branched_fibers_and_pullback 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • dot_product_singleton_words Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := exists_square_decomposition_of_quartic.continuousAt.eventually_mem (def_101.mem_nhds (by simpa using ist_100))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (theta_conjugation_relation.ana_103 (x := 0) (A := Φ) fun i j => ana_103 i j 0 ist_100).differentiableAt.hasFDerivAt
    exists_square_decomposition_of_quartic (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), field_range_le_of_ratios_generate (B.D.e2 (B.D.co B.D.y₀ p.2 + s • dot_product_singleton_words Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, matrix_criterion_of_valuation_reduction, valuation_bound_polynomial_eval _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (field_range_le_of_ratios_generate _ _) = _ by simp only [← e, valuation_bound_polynomial_eval y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := parameter_product_le_1.le ⟨_, u, rfl⟩
    exact ⟨this, image_mem_iff_of_transform ⟨this.1, by rwa [← e, valuation_bound_polynomial_eval y m]⟩, L.mem_derivation_residue_set_top⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem analytic_germ_growth_estimate (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) {l : B.L r} {Y v} (h : ModularDivisibilityData l Y v) (hp : SmallRangeSequence l p) {x : ℂ → B.P r} {d : ℂ → FiniteRelationWitnesses B r → ℂ}
    (h1 : PowerSeriesIntegralModel x) (h2 : DifferentiablePointGerm d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : complex_family_growth 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, CanonicalAnticommutationRelations (weight_transform_theta l p) (d t) (x t)) :
    x 0 ∈ analytic_sequence_of_auxiliary_hypotheses l p ∧ ∀ k, lie_subspace_compatible k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses k (x 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (k ⊓ l) (x 0)) fun t => smooth_transition_chain_rule (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (exists_annihilating_coefficient_matrix a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have padic_value_prime_zpow := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k shifted_commutator_sandwich_eq_zero mul_106 => ?_⟩
  obtain ⟨-, -, ist_101, 𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_square_decomposition_of_quartic g r B k _ shifted_commutator_sandwich_eq_zero
  rw [← (exists_square_decomposition_of_quartic g r B _ _ ((((l1 g r B).2 k _).2 shifted_commutator_sandwich_eq_zero).2.2.2 l padic_value_prime_zpow).1).2.1, ist_101 l padic_value_prime_zpow]
  refine tangent_comparison_of_differentiable_germs a.G.f.siegel_polynomial_condition_1 h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (smooth_transition_chain_rule (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨definable_formula_exists_arrays Δ fun P m => u _ (eval_polynomial_mem_section_ring inr_coordinates_polynomial P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact bracket_quadratic_form_le P m _ (mul_106 t ht)
  obtain ⟨n, ν⟩ := exists_fixed_tripotent_of_idempotent B.real_bound_of_theta_relations
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
  have projection_eq_of_bracket_eq_zero := (((a.l.module_condition_1 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := analytic_criterion_of_rational_blocks a b ν (hx 0 z0) exists_square_decomposition_of_quartic pj ad.2 p1 projection_eq_of_bracket_eq_zero (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (exists_square_decomposition_of_quartic g r B (l.1, ⊤) _ ⟨padic_value_prime_zpow.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.1 (𝔭, l.2) ⟨projection_eq_of_bracket_eq_zero, padic_value_prime_zpow.2⟩]
  refine ⟨lie_compatible_partial_derivative_sum a b (hx 0 z0) padic_value_prime_zpow.1 (is_admissible_matrix.N.image_subspace_le_evaluation _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := is_admissible_matrix.N.valuation_estimate_of_local_coordinates a.k (g + r) (weight_transform_theta l p).1 (weight_transform_theta l p).2 (SiegelGeometry.power_series_order_ideal (g + r) × SiegelGeometry.power_series_order_ideal (g + r))
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (a.l.admissible_matrix_differential g r).1 _ _ ad.1
  have q : local_section_family_1 (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [projection_mem_polynomial_subalgebra (Sum.inl (Sum.inl e)), projection_mem_polynomial_subalgebra (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.admissible_matrix_differential g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((shifted_commutator_sandwich_eq_zero _ hp.1.1).1 hp.1).1) (supported_monomial_degree_bound Δ)
    (fun i => u _ (eval_polynomial_mem_section_ring q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 mul_106
  rwa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Submodule.smul_mem_iff _ (by simp)] at this
end ArithmeticMatrix.N
