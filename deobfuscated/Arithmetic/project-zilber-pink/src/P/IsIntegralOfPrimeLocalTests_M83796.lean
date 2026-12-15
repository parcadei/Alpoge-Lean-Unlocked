import P.HomogeneousVanishingBound_M62288
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81660
import P.CoordinateMapMulVec_M48485
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.integer_exponent_data.G
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P
open scoped Classical
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
variable {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : complex_coordinate_condition D.n ℝ} {M N : ℕ}

structure IrreducibleChartCriterion : Prop where
  (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11)
  (homogeneous_relation_of_graded_vanishing : ∀ (D : IsHypersurfacePresentation), ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : fib_100.analytic_mv_polynomial_condition) (analytic_comparison_of_trace : fib_100.analytic_condition_on_polynomials)
  (sl : analytic_matrix_hypothesis) (du : F.differentiability_continuity_condition_3) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility)
def compatible_presentation_maps (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem compatible_presentation_maps.symm (h : compatible_presentation_maps D D' α β) : compatible_presentation_maps D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem compatible_presentation_maps.symplectic_similitude_product_transport (h : compatible_presentation_maps D D' α β) : D.OrderedFamilyIso D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem compatible_presentation_maps.exists_congruent_factor (h : compatible_presentation_maps D D' α β) : ∃ d, WeightedPullbackData D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := fib_100.exists_common_positive_denominator α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem compatible_presentation_maps.bilinear_operation_bound (h : compatible_presentation_maps D D' α β) (y) : trdeg_of_independent_coordinate_polynomials β (trdeg_of_independent_coordinate_polynomials α y) = y := by rw [← action_iff_mul_action, h.2.2.1, trace_one_ne_zero_of_finite_extension]
theorem homogenize_mul_2 {E : IsHypersurfacePresentation} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨fib_100.int_102.height_prod_le_add h.1 h'.1, fun y m => (action_iff_mul_action (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem analytic_condition_of_chart (Y : IrreducibleChartCriterion) (h : D.OrderedFamilyIso D' α) (c : D.complex_matrix_function_condition y) : D'.complex_matrix_function_condition (trdeg_of_independent_coordinate_polynomials α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.lie_compatible_arithmetic_action D D' α _ y h (L.lie_compatible_of_small_range (Y.count_le_succ_height_mul_pi D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.1)
  exact ((Y.polynomial_continuity_condition_holds_1 D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.dyadic_quadratic_valuation_bound · _) b).trans (a.trans (((Y.polynomial_continuity_condition_holds_1 D).2.1 y c.1).1 c)))
variable (D) in
def configuration_permutation_subgroup : Subgroup (transform_compatible D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨homogenize_mul_2 b.1 a.1, homogenize_mul_2 a.2 b.2⟩⟩, hom_one_coeff, hom_one_coeff⟩,
  And.symm⟩
theorem inverse_pair_compatible (g : configuration_permutation_subgroup D) : compatible_presentation_maps D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (configuration_permutation_subgroup D) D.X where
  smul g y := ⟨trdeg_of_independent_coordinate_polynomials g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext trace_one_ne_zero_of_finite_extension
  mul_smul _ _ _ := Subtype.ext (action_iff_mul_action _)
theorem coordinate_map_mul_vec {n : ℕ} (γ δ : matrix_transformation_group n) : pairing_condition_of_abs_det_le (γ * δ).1 = pairing_condition_of_abs_det_le γ.1 * pairing_condition_of_abs_det_le δ.1 := L.lift_mul_eq_lift_add γ δ
theorem congruence_subgroup_decomposition {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le γ.1) := (L.canonical_heights D M).2 γ (((L.canonical_heights D M).1 γ).1 h).1
theorem exists_alg_equiv_of_fixed_values (h : α * β = 1) (γ δ : matrix_transformation_group D'.n) : β * (pairing_condition_of_abs_det_le γ.1 * α) * (β * (pairing_condition_of_abs_det_le δ.1 * α)) = β * (pairing_condition_of_abs_det_le (γ * δ).1 * α) := by
  rw [coordinate_map_mul_vec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem cartier_operator_conjugate (h : β * α = 1) : β * (pairing_condition_of_abs_det_le (1 : matrix_transformation_group D'.n).1 * α) = 1 := by rw [show pairing_condition_of_abs_det_le (1 : matrix_transformation_group D'.n).1 = 1 from L.matrix_lift_one, Matrix.one_mul, h]
def compatible_presentation_maps.lam (h : compatible_presentation_maps D D' α β) : D'.norm_kronecker_eq_mul 1 →* configuration_permutation_subgroup D := .mk' (fun γ => ⟨⟨β * (pairing_condition_of_abs_det_le γ.1.1 * α), β * (pairing_condition_of_abs_det_le γ.1⁻¹.1 * α), by
  rw [exists_alg_equiv_of_fixed_values h.2.2.2, mul_inv_cancel, cartier_operator_conjugate h.2.2.1], by rw [exists_alg_equiv_of_fixed_values h.2.2.2, inv_mul_cancel, cartier_operator_conjugate h.2.2.1]⟩, homogenize_mul_2 (homogenize_mul_2 h.1 (congruence_subgroup_decomposition γ.2).2.2)
    h.2.1, homogenize_mul_2 (homogenize_mul_2 h.1 (congruence_subgroup_decomposition γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (exists_alg_equiv_of_fixed_values h.2.2.2 _ _).symm)
theorem compatible_presentation_maps.lift_eq_iff_intertwines (h : compatible_presentation_maps D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = pairing_condition_of_abs_det_le γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem compatible_presentation_maps.valuation_map_equivariant (h : compatible_presentation_maps D D' α β) (γ) (y : D.X) : trdeg_of_independent_coordinate_polynomials α (h.lam γ • y).1 = arithmeticAction_1 γ.1 (trdeg_of_independent_coordinate_polynomials α y.1) :=
  (action_iff_mul_action α).symm.trans ((congrArg (trdeg_of_independent_coordinate_polynomials · y.1) (h.lift_eq_iff_intertwines.1 rfl)).trans ((action_iff_mul_action _).trans (congrFun (local_approximation_bound.action_matrix_mul_vec γ.1) _)))
def compatible_presentation_maps.Ari_100 (h : compatible_presentation_maps D D' α β) (N : ℕ) : Subgroup (configuration_permutation_subgroup D) := ((D'.norm_kronecker_eq_mul N).subgroupOf (D'.norm_kronecker_eq_mul 1)).map h.lam
theorem compatible_presentation_maps.pow_mul_mem_of_span_mul_le (h : compatible_presentation_maps D D' α β) {g} : g ∈ h.Ari_100 N ↔ ∃ γ ∈ D'.norm_kronecker_eq_mul N, α * g.1.1 = pairing_condition_of_abs_det_le γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.lift_eq_iff_intertwines.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, fib_100.generated_le_of_subset (one_dvd N) a⟩, a, h.lift_eq_iff_intertwines.2 b⟩⟩
theorem compatible_presentation_maps.le (h : compatible_presentation_maps D D' α β) (d : M ∣ N) : h.Ari_100 N ≤ h.Ari_100 M := Subgroup.map_mono (Subgroup.comap_mono (fib_100.generated_le_of_subset d))
theorem compatible_presentation_identity : compatible_presentation_maps D D 1 1 := inverse_pair_compatible 1
theorem compatible_presentation_maps.exists_bounded_coeffs_of_mem_span {E : IsHypersurfacePresentation} {α' β'} (h : compatible_presentation_maps D D' α β) (h' : compatible_presentation_maps D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.Ari_100 N ≤ h'.Ari_100 M := by
  obtain ⟨N, q, -, k⟩ := (fib_100.int_102.commute_local_parameter_pow D' E (α' * β) (compatible_presentation_maps.symplectic_similitude_product_transport (β := α * β') ⟨homogenize_mul_2 h.2.1 h'.1, homogenize_mul_2 h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.pow_mul_mem_of_span_mul_le.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def matrix_lattice_of_coprime_level (f : D.X → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem extension_apply_of_mem_2 (f : D.X → ℂ) (h : y ∈ D.X) : matrix_lattice_of_coprime_level f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def period_comparison_family : Subalgebra ℂ (D.X → ℂ) := (intertwining_condition D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : complex_coordinate_condition D.n ℝ → ℂ} (h : f ∈ D.affine_pullback_mem) : period_comparison_family D := ⟨fun y => f y, f, h, rfl⟩
theorem mul_mem_evaluation_subspace_1 (F : period_comparison_family D) : matrix_lattice_of_coprime_level F.1 ∈ D.affine_pullback_mem := F.2.elim fun _ h => mem_of_eq_on_domain h.1 fun _ m => (extension_apply_of_mem_2 _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : period_comparison_family D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (period_comparison_family D).val
variable (c : HomogeneousConePresentation D) (Y : IrreducibleChartCriterion)
theorem differentiable_at_chart (F : period_comparison_family D) (y : D.X) : DifferentiableAt ℂ (fun v => matrix_lattice_of_coprime_level F.1 (c.pt v)) (c.cd y) :=
  ((pull_differentiable_germ_iff c).1 (mul_mem_evaluation_subspace_1 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem fderiv_chart_congr {f g : complex_coordinate_condition D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem coordinate_derivative_of_simple_root {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem prime_quotient_substitution_relations : IsDomain (period_comparison_family D) :=
  have : Nontrivial (period_comparison_family D) := (ev ⟨_, exists_bounded_polynomial_coefficients⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (period_comparison_family D) := ⟨fun {F G} e => (weight_submonoid.P.minimal_relation_of_independent_eval Y.count_le_succ_height_mul_pi _ (mul_mem_evaluation_subspace_1 F) _ (mul_mem_evaluation_subspace_1 G) fun x m => by
    rw [extension_apply_of_mem_2 _ m, extension_apply_of_mem_2 _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (extension_apply_of_mem_2 _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (extension_apply_of_mem_2 _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem isi_100 (real_imag_entry_realizations : analytic_integral_condition) : IsIntegrallyClosed (period_comparison_family D) := by
  have := prime_quotient_substitution_relations Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (period_comparison_family D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := period_comparison_family D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have ana_103 := fun F : period_comparison_family D => ((Y.dyadic_quadratic_valuation_bound D c).choose_spec.2.2.2 _).1 (mul_mem_evaluation_subspace_1 F).1
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ K : complex_coordinate_condition D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖matrix_lattice_of_coprime_level a.1 y‖ ≤ K y * ‖matrix_lattice_of_coprime_level b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (mul_mem_evaluation_subspace_1 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖matrix_lattice_of_coprime_level (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (ana_103 _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := coordinate_derivative_of_simple_root (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [extension_apply_of_mem_2 _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (one_le_log_norm_discr_sum y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (one_le_log_norm_discr_sum y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← extension_apply_of_mem_2 b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := real_imag_entry_realizations _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (ana_103 a) (ana_103 b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((shifted_commutator_sandwich_eq_zero v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (mul_106 _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (shifted_commutator_sandwich_eq_zero v u)
    (((not_eventually.1 fun z' => hz ((ana_103 b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact mul_106 _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(pull_differentiable_germ_iff c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), ad_mul_vec_eq_inclusion_mul_ad_mul_projection.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, extension_apply_of_mem_2 _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem chart_evaluation_mem_affine_pullback (F : period_comparison_family D) (w) : (fun y => fderiv ℂ (fun v => matrix_lattice_of_coprime_level F.1 (c.pt v)) (c.cd y) w) ∈ D.affine_pullback_mem :=
  let ⟨_, h1, h2, _⟩ := Y.dyadic_quadratic_valuation_bound D c
  (h1 _).1 (h2 (fun v => matrix_lattice_of_coprime_level F.1 (c.pt v)) ((h1 _).2 (mem_of_eq_on_domain (mul_mem_evaluation_subspace_1 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def exists_monic_division_degree_bound (p : Fin c.N) : Derivation ℂ (period_comparison_family D) (period_comparison_family D) := .mk' ⟨⟨fun F => mk (chart_evaluation_mem_affine_pullback c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((fderiv_chart_congr c (g := fun x => matrix_lattice_of_coprime_level F.1 x + matrix_lattice_of_coprime_level G.1 x) (fun x m => by simp only [extension_apply_of_mem_2 _ m]; rfl)
    y).trans (fderiv_fun_add (differentiable_at_chart c F y) (differentiable_at_chart c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((fderiv_chart_congr c (g := fun x => a * matrix_lattice_of_coprime_level F.1 x) (fun x m => by simp only [extension_apply_of_mem_2 _ m]; rfl) y).trans (fderiv_const_mul (differentiable_at_chart c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((fderiv_chart_congr c (g := fun x => matrix_lattice_of_coprime_level F.1 x * matrix_lattice_of_coprime_level G.1 x) (fun x m => by
    simp only [extension_apply_of_mem_2 _ m]; rfl) y).trans (fderiv_fun_mul (differentiable_at_chart c F y) (differentiable_at_chart c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, extension_apply_of_mem_2 _ y.2, extension_apply_of_mem_2 _ y.2]; rfl))
def exists_simple_lie_algebra_realization (g : configuration_permutation_subgroup D) : period_comparison_family D →ₐ[ℂ] period_comparison_family D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, affine_pullback_comp c c Y.hc Y.ce g.2.1 (mul_mem_evaluation_subspace_1 F), funext fun y => extension_apply_of_mem_2 _ (g • y).2⟩
def wei_130 (g : configuration_permutation_subgroup D) : Matrix (Fin c.N) (Fin c.N) (period_comparison_family D) := of fun p q => mk (coordinate_relation_mem_intertwining c c Y.hc Y.ce Y.dyadic_quadratic_valuation_bound g⁻¹.2.1 q p)
theorem automorphy_factor_transform (g : configuration_permutation_subgroup D) (y : D.X) : ev (g • y) (wei_130 c Y g).det = D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g.1.1) y := by
  have := coordinate_relation_comp c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(inverse_pair_compatible g).2.2.1, transition_self_one c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (transition_mul_comparison_eq_one c Y.hc Y.ce (inverse_pair_compatible g).symplectic_similitude_product_transport y.2), comparison_matrix_idempotent, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def exists_limit_polynomial_system (real_imag_entry_realizations : analytic_integral_condition) : AnalyticDomainData where
  Y := D.X
  H := period_comparison_family D
  dom := prime_quotient_substitution_relations Y
  isi_100 := isi_100 c Y real_imag_entry_realizations
  ev := ev
  cm := {y | D.complex_matrix_function_condition y.1}
  den F h := Subtype.ext (funext fun y => (extension_apply_of_mem_2 _ y.2).symm.trans (weight_submonoid.P.den c Y.count_le_succ_height_mul_pi Y.polynomial_continuity_condition_holds_1 (mul_mem_evaluation_subspace_1 F) (one_mem _) exists_bounded_polynomial_coefficients one_ne_zero
    (fun p q _ => (extension_apply_of_mem_2 _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := exists_monic_division_degree_bound c Y
  G := configuration_permutation_subgroup D
  π := .mk' (fun g => .ofAlgHom (exists_simple_lie_algebra_realization c Y g⁻¹) (exists_simple_lie_algebra_realization c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  eval_smul_1 g F y := congrArg F.1 (inv_smul_smul g y)
  smul_mem_1 g _ := analytic_condition_of_chart Y (inverse_pair_compatible g).symplectic_similitude_product_transport
  j g := (wei_130 c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((fderiv_chart_congr c (g := fun x => matrix_lattice_of_coprime_level F.1 (trdeg_of_independent_coordinate_polynomials g⁻¹.1.1 x)) (fun x m => (extension_apply_of_mem_2 _ m).trans
      (extension_apply_of_mem_2 _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (value_direct_sum_ge_log_card c c Y.hc Y.ce g⁻¹.2.1 y.2 (differentiable_at_chart c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ compatible_presentation_identity.Ari_100 M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((compatible_presentation_identity.le
    (dvd_mul_right M N)).trans l) ((compatible_presentation_identity.le (dvd_mul_left N M)).trans k)⟩, fun g => (compatible_presentation_identity.exists_bounded_coeffs_of_mem_span (inverse_pair_compatible g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (compatible_presentation_identity.pow_mul_mem_of_span_mul_le.2 (((inverse_pair_compatible g).symm.pow_mul_mem_of_span_mul_le.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (inverse_pair_compatible g).2.2.1)))⟩)))⟩⟩

end finite_scale_index.integer_exponent_data.G
