import P.AdjointOrbitApproximation_M06423
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81660
import P.ExistsExponentialCountingParameters_M64142
import P.MemOfCoordinateExtension_M83225

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → transform_compatible n ℂ}
def weighted_analytic_condition (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem weighted_analytic_condition.const (z : ℂ) : weighted_analytic_condition ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem weighted_analytic_condition.add : weighted_analytic_condition ν a φ → weighted_analytic_condition ν a ψ → weighted_analytic_condition ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem weighted_analytic_condition.mul : weighted_analytic_condition ν a φ → weighted_analytic_condition ν b ψ → weighted_analytic_condition ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem weighted_analytic_condition.pol_100 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, weighted_analytic_condition ν a (f i)) (s : Finset ι) : weighted_analytic_condition ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => weighted_analytic_condition.add) (weighted_analytic_condition.const 0) fun i _ => h i
theorem weighted_analytic_condition.witt_filtration_finset_prod {ι : Type} {f : ι → X → ℂ} (h : ∀ i, weighted_analytic_condition ν a (f i)) (s : Finset ι) : weighted_analytic_condition ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact weighted_analytic_condition.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def uniform_realization_condition (ν : X → ℝ) (a : ℕ) (A : X → transform_compatible n ℂ) : Prop := ∀ i j, weighted_analytic_condition ν a fun x => A x i j
theorem uniform_realization_condition.const (M : transform_compatible n ℂ) : uniform_realization_condition ν a fun _ => M := fun _ _ => weighted_analytic_condition.const _
theorem uniform_realization_condition.add (h : uniform_realization_condition ν a A) (k : uniform_realization_condition ν a B) : uniform_realization_condition ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem uniform_realization_condition.mul (h : uniform_realization_condition ν a A) (k : uniform_realization_condition ν b B) : uniform_realization_condition ν (a + b) fun x => A x * B x :=
  fun i j => weighted_analytic_condition.pol_100 (fun l => (h i l).mul (k l j)) _
theorem uniform_realization_condition.smul (h : uniform_realization_condition ν a A) (b : ℕ) (z : ℂ) : uniform_realization_condition ν (b + a) fun x => z • A x := fun i j => (weighted_analytic_condition.const z).mul (h i j)
theorem uniform_realization_condition.det (h : uniform_realization_condition ν a A) : weighted_analytic_condition ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact weighted_analytic_condition.pol_100 (fun σ => (weighted_analytic_condition.const _).mul (by simpa using weighted_analytic_condition.witt_filtration_finset_prod (fun i => h (σ i) i) Finset.univ)) _
variable {D : IsHypersurfacePresentation} {v : X → complex_coordinate_condition D.n ℂ} (h : ∀ i, weighted_analytic_condition ν a fun x => v x i)
include h
theorem uniform_realization_condition.ad : uniform_realization_condition ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [finite_scale_index.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact weighted_analytic_condition.pol_100 (fun i => (h i).mul (weighted_analytic_condition.const (a := 0) _)) _
theorem uniform_realization_condition.e2 : uniform_realization_condition ν (a + a) fun x => D.e2 (v x) := by
  have := ((uniform_realization_condition.const 1).add ((uniform_realization_condition.ad h).smul a 1)).add (zero_add (a + a) ▸ ((uniform_realization_condition.ad h).mul (uniform_realization_condition.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def valuative_matrix_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → arithmeticAction_1 γ y ∈ a.set →
  ‖arithmeticAction_1 γ y‖ ≤ C * (1 + ‖y‖)
theorem reduced_gram_coordinate_bound {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : IsHypersurfacePresentation} {M k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem exists_polynomial_lower_bound (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ sum_100 D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : uniform_realization_condition (fun y : complex_coordinate_condition D.n ℝ => ‖y‖) 1 D.complex_structure_intertwine := uniform_realization_condition.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [block_mem_lie_algebra_iff] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : uniform_realization_condition (fun y : complex_coordinate_condition D.n ℝ => ‖y‖) 2 D.exi_101 := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((uniform_realization_condition.const (a := 0) (D.exi_101 D.y₀)).mul a).mul (uniform_realization_condition.const (a := 0) (D.exi_101 D.y₀))).add
    (uniform_realization_condition.const (1 - D.exi_101 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (norm_transition_det_eq_one ch weighted_projectors_mul_inverse m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem automorphy_factor_norm_le (cn : smooth_continuity_condition_2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : uniform_realization_condition (fun q : complex_coordinate_condition D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := uniform_realization_condition.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : uniform_realization_condition (fun q : complex_coordinate_condition D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := uniform_realization_condition.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((uniform_realization_condition.const (a := 0) (D.exi_101 D.y₀)).mul a).mul b).mul (uniform_realization_condition.const (a := 0) (D.exi_101 D.y₀))).add
    (uniform_realization_condition.const (1 - D.exi_101 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem exists_norm_le_polynomial_on_compact_domain (ch : N.analytic_matrix_condition_17) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (p : 0 < M) (h : D.OrthogonalTripotentDecomposition M k f) (a : D.CompactDomainData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, eta_pos, O, -, o', -, H⟩ := matrix_lattice_of_coprime_level D M a a.K p a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.exists_finite_valuation_cover_2.1.image_of_continuousOn (((ch D).1 _ exists_bounded_polynomial_coefficients).1.mono a.exists_finite_valuation_cover_2.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (complex_intermediate_field_bound.fg_adjoin_and_is_transcendence_basis p eta_pos) o'))
  obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨C₂, p₂, g2⟩ := automorphy_factor_norm_le (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.complex_linear_combination_1 fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have evr_100 := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.complex_linear_combination_1 fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨complex_intermediate_field_bound.ex_mem_closed_unit_ball p z, x, hx, rfl⟩).trans (le_abs_self C)
  have power_growth_estimate_of_le_pow := (g2 _ x (a.exists_finite_valuation_cover_2.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.complex_linear_combination_1 fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.exists_finite_valuation_cover_2.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) power_growth_estimate_of_le_pow k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem scaled_span_pow_mul_mem (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (commuting_span_involution_bound : complex_intermediate_field_bound.filter_topology_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (p : 0 < M) (d : 3 ∣ M) (h : D.OrthogonalTripotentDecomposition M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := exists_polynomial_lower_bound (D := D) ch weighted_projectors_mul_inverse
  obtain ⟨𝒞, f1, f2, -⟩ := commuting_span_involution_bound D M p d
  choose C C0 hC using exists_norm_le_polynomial_on_compact_domain ch cn matrix_lattice_of_coprime_level p h
  choose S hS using auxiliary_polynomial_substitution_1 D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i
  have b : ‖f (arithmeticAction_1 γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, one_le_log_norm_discr_sum y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have polynomial_bound_of_joint_filtration := (g1 y m).trans (mul_le_mul_of_nonneg_right (reduced_gram_coordinate_bound (c0 y m).1 (c0 y m).2.1 (c0 _ (matrix_action_mem_of_maps_le g m)).2.1 (valuation_subring_coordinate_criterion cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← local_parameter] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ polynomial_bound_of_joint_filtration (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
theorem derivative_chart_column (h : D.DifferentiablePointGerm f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((pull_differentiable_germ_iff c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← holds_after_finite_extension.AnalyticMap_3.lower_right_block c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def exists_integral_adjoint_separator : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def affine_lie_morphism_of_torsion_fixed (f : complex_coordinate_condition D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def admissible_polynomial_family_estimate (G : (Fin c.N → ℂ) → ℂ) (x : complex_coordinate_condition D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem open_convex_bounded_neighborhood (hy : y ∈ D.X) : IsOpen (exists_integral_adjoint_separator y c) ∧ Convex ℝ (exists_integral_adjoint_separator y c) ∧ Bornology.IsBounded (exists_integral_adjoint_separator y c) ∧ 0 ∈ exists_integral_adjoint_separator y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem exists_local_polynomial_expansion {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ exists_integral_adjoint_separator y c ∧ affine_lie_morphism_of_torsion_fixed y c f (c.cd x - c.cd y) = f x := by
  rw [exists_integral_adjoint_separator, affine_lie_morphism_of_torsion_fixed, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem polynomial_lift_apply {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ exists_integral_adjoint_separator y c) : affine_lie_morphism_of_torsion_fixed y c (admissible_polynomial_family_estimate y c G) z = G z := by
  rw [affine_lie_morphism_of_torsion_fixed, admissible_polynomial_family_estimate, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem fderiv_lift_at_zero (f : complex_coordinate_condition D.n ℝ → ℂ) : fderiv ℂ (affine_lie_morphism_of_torsion_fixed y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem differentiable_on_of_germ (h : D.DifferentiablePointGerm f) : DifferentiableOn ℂ (affine_lie_morphism_of_torsion_fixed y c f) (exists_integral_adjoint_separator y c) := ((pull_differentiable_germ_iff c).1 h).comp (by fun_prop) fun _ h => h
theorem differentiable_polynomial_family {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (exists_integral_adjoint_separator y c)) : D.DifferentiablePointGerm (admissible_polynomial_family_estimate y c G) := (pull_differentiable_germ_iff c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [admissible_polynomial_family_estimate, (c.bij.1 v m).2]; rfl)
theorem integrality_iff_valuation_le (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (exists_integral_adjoint_separator y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := local_congruence_of_intertwining D c
  exact (((m _).1 (differentiable_polynomial_family c h) _ (open_convex_bounded_neighborhood c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((open_convex_bounded_neighborhood c hy).1.eventually_mem (open_convex_bounded_neighborhood c hy).2.2.2).mono fun _ => polynomial_lift_apply c)
include hc ce
theorem polynomial_lift_preserves_relations (hy : y ∈ D.X) (h : D.DifferentiablePointGerm f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : GradedFractionGenerators (exists_integral_adjoint_separator y c) a (affine_lie_morphism_of_torsion_fixed y c f) := by
  obtain ⟨C₁, C0, h1⟩ := holds_after_finite_extension.AnalyticMap_3.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, local_pair_relation, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (open_convex_bounded_neighborhood c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (exists_integral_adjoint_separator y c)ᶜ).continuousOn
  refine ⟨differentiable_on_of_germ c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (exists_integral_adjoint_separator y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (exists_integral_adjoint_separator y c)ᶜ)
  generalize infDist z (exists_integral_adjoint_separator y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (holds_after_finite_extension.AnalyticMap_3.exists_integral_adjoint_separator c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (holds_after_finite_extension.AnalyticMap_3.exists_integral_adjoint_separator c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(holds_after_finite_extension.AnalyticMap_3.exists_integral_adjoint_separator c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem exists_polynomial_growth_bound (hy : y ∈ D.X) (pow_100 : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : GradedFractionGenerators (exists_integral_adjoint_separator y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖admissible_polynomial_family_estimate y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (exists_integral_adjoint_separator y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (open_convex_bounded_neighborhood c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (exists_local_polynomial_expansion c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (one_le_log_norm_discr_sum x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := pow_100
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (exists_local_polynomial_expansion c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end finite_scale_index.polynomial_differentiation_condition_1.J
