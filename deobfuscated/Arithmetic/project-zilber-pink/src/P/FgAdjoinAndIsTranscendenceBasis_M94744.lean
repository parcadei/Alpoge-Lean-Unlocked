import P.EtaleSolutionProductRatio_M83445
import P.FilterTopologyCondition_M86483

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
open Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry (HomogeneousEliminationData ex)
variable {κ : Type} {N M k k' : ℕ} {D : IsHypersurfacePresentation} {f f' : complex_coordinate_condition D.n ℝ → ℂ}

def analytic_family_at (F : κ → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Prop :=
  ∀ a v, (∀ i, a * F i p + fderiv ℂ (F i) p v = 0) → a = 0 ∧ v = 0

theorem differentiable_transition [Fintype κ] {Y : Type} {φ : (Fin N → ℂ) → Y} {u : κ → Y → ℂ} {F : κ → (Fin N → ℂ) → ℂ} {p}
    (h : ∀ i, DifferentiableAt ℂ (F i) p) (e : ∀ i, (fun v => u i (φ v)) =ᶠ[𝓝 0] fun v => F i (p + v)) :
    parametrized_analytic_family_condition φ u ↔ analytic_family_at F p := by
  have := fderiv_block_component (fun i => (e i).differentiableAt_iff.2 ((differentiableAt_comp_add_left p).2 ((add_zero p).symm ▸ h i))) 1
    fun _ => 1
  simp only [one_mul, pow_one, Nat.cast_one, (e _).fderiv_eq, fderiv_comp_add_left, add_zero,
    show ∀ i, u i (φ 0) = F i (p + 0) from fun i => (e i).eq_of_nhds] at this
  simp only [parametrized_analytic_family_condition, injective_iff_map_eq_zero, funext_iff (g := (0 : κ → ℂ)), this, Pi.zero_apply]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

abbrev exists_auxiliary_polynomial_degree_bound (F : Fin (N + 1) → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (F i p) fun q => fderiv ℂ (F i) p (Pi.single q 1)

theorem modular_condition_iff_unit {F : Fin (N + 1) → (Fin N → ℂ) → ℂ} {p} : (exists_auxiliary_polynomial_degree_bound F p).det ≠ 0 ↔ analytic_family_at F p := by
  have : ∀ w i, (exists_auxiliary_polynomial_degree_bound F p *ᵥ w) i = w 0 * F i p + fderiv ℂ (F i) p (Fin.tail w) := fun w i => by
    conv_rhs => rw [pi_eq_sum_univ' (Fin.tail w), map_sum]
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, Fin.tail]
  simp only [Ne, ← exists_mulVec_eq_zero_iff, not_exists, not_and, not_imp_not, funext_iff (f := exists_auxiliary_polynomial_degree_bound F p *ᵥ _), this]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

theorem analytic_family_at.cancel_nonzero_differentiable_factor {F : κ → (Fin N → ℂ) → ℂ} {G p} (h : ∀ i, DifferentiableAt ℂ (F i) p) (g : DifferentiableAt ℂ G p)
    (symmetric_shear_conjugation : G p ≠ 0) (n : analytic_family_at (fun i v => F i v * G v) p) : analytic_family_at F p := fun a v e => by
  obtain ⟨b, rfl⟩ := n (a - fderiv ℂ G p v / G p) v fun i => by
    rw [fderiv_fun_mul (h i) g]
    change _ + (F i p * fderiv ℂ G p v + G p * fderiv ℂ (F i) p v) = 0
    linear_combination G p * e i - F i p * div_mul_cancel₀ (fderiv ℂ G p v) symmetric_shear_conjugation
  exact ⟨by simpa using b, rfl⟩

theorem tendsto_fderiv_apply_of_convergence {F : ℕ → (Fin N → ℂ) → ℂ} {G O p} (o : IsOpen O) (m : p ∈ O) (h : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) O)
    (t : TendstoUniformlyOn F G atTop O) (g : DifferentiableAt ℂ G p) (v) :
    Tendsto (fun k => fderiv ℂ (F k) p v) atTop (𝓝 (fderiv ℂ G p v)) := by
  have := ((t.comp fun s : ℂ => p + s • v).tendstoLocallyUniformlyOn.deriv (h.mono fun k a =>
    a.differentiableOn.comp (by fun_prop) fun _ b => b) (o.preimage (by fun_prop))).tendsto_at (a := 0) (by simpa using m)
  rw [← g.lineDeriv_eq_fderiv]
  exact this.congr' (h.mono fun k a => (a p m).differentiableAt.lineDeriv_eq_fderiv)

theorem matrix_mul_action_eq_comp_apply (γ δ : matrix_transformation_group N) (y) : arithmeticAction_1 (γ * δ) y = arithmeticAction_1 γ (arithmeticAction_1 δ y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Int.castRingHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem one_matrix_action (y : complex_coordinate_condition N ℝ) : arithmeticAction_1 1 y = y :=
  (congrArg (· *ᵥ y) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (one_mulVec y)
theorem matrix_action_mem_of_maps_le (lv : F.CanonicalHeights_1) {γ y} (h : γ ∈ D.norm_kronecker_eq_mul M) (hy : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X :=
  (((lv D M).1 γ).1 h).1.2.subset ⟨y, hy, rfl⟩

theorem tripotent_decomposition_congr (lv : F.CanonicalHeights_1) (h : D.OrthogonalTripotentDecomposition M k f) (e : ∀ y ∈ D.X, f' y = f y) : D.OrthogonalTripotentDecomposition M k f' :=
  ⟨⟨h.1.1.imp fun _ a => ⟨a.1, fun y m => (e y m).trans (a.2 y m)⟩, h.1.2.imp fun _ a => a.imp fun _ a y m =>
    e y m ▸ a y m⟩, fun γ a y m => by rw [e y m, e _ (matrix_action_mem_of_maps_le lv a m), h.2 γ a y m]⟩

theorem tripotent_decomposition_mul (s : analytic_matrix_hypothesis) (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k' f') : D.OrthogonalTripotentDecomposition M (k + k') (f * f') :=
  ⟨(s D).1.elim fun _ a => (a _).1 (mul_mem ((a _).2 h.1) ((a _).2 h'.1)), fun γ a y m => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ a y m, h'.2 γ a y m, pow_add, mul_mul_mul_comm]⟩

theorem orthogonal_decomposition_pow (s : analytic_matrix_hypothesis) (h : D.OrthogonalTripotentDecomposition M k f) (n : ℕ) : D.OrthogonalTripotentDecomposition M (n * k) (f ^ n) :=
  ⟨(s D).1.elim fun _ a => (a _).1 (_root_.pow_mem ((a _).2 h.1) n), fun γ a y m => by
    rw [Pi.pow_apply, Pi.pow_apply, h.2 γ a y m, mul_pow, pow_mul']⟩

theorem ex_mem_closed_unit_ball (M0 : 0 < M) {m : ℕ} {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ closedBall (0 : Fin m → ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := h j
    rw [ex, norm_exp, Real.exp_le_one_iff, show (2 * M : ℂ) = (2 * M : ℝ) by simp]
    simp [-ofReal_mul, div_ofReal_im]
    positivity)

theorem fg_adjoin_and_is_transcendence_basis (M0 : 0 < M) {m : ℕ} {η : ℝ} (h : 0 < η) :
    closedBall (0 : Fin m → ℂ) 1 ⊆ Metric.ball 0 (Real.exp (Real.pi * η / M)) :=
  closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))

theorem separating_polynomial_mul (matrix_lattice_of_coprime_level : finite_family_type) (M0 : 0 < M) (h : D.OrthogonalTripotentDecomposition M k f) (h' : SeparatingPolynomialData D k' f') : SeparatingPolynomialData D (k + k') (f * f') := fun a x m j y t => by
  obtain ⟨η, eta_pos, O, -, o, -, H⟩ := matrix_lattice_of_coprime_level D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 m)
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  replace o := o ⟨x, rfl, rfl⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod isCompact_singleton).exists_bound_of_continuousOn
    (a1.continuousOn.mono (Set.prod_mono (fg_adjoin_and_is_transcendence_basis M0 eta_pos) (Set.singleton_subset_iff.2 o)))
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s s0 => ?_) (by
    simpa using (h' a x m j y t).norm.const_mul C)
  have z : ∀ i, 0 ≤ ((Pi.single j (I * s) : _ → ℂ) i).im := fun i => by
    rw [Pi.single_apply]; split_ifs <;> simp [s0]
  rw [Pi.mul_apply, pow_add, mul_div_mul_comm, ← a2 x m o _ _ (fun i => (neg_lt_zero.2 eta_pos).trans_le (z i)) (t s s0),
    norm_mul, ← norm_pow, ← norm_div, mul_div_assoc, norm_mul, norm_div (_ ^ k)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans
    (hC _ ⟨ex_mem_closed_unit_ball M0 z, rfl⟩)) (norm_nonneg _)

theorem mem_derivation_residue_set_top : derivation_residue_set (⊤ : RootCorootAxioms N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)

theorem top_coordinate_bound : exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]⟩)

theorem exists_spanning_field_generators : D.lie_subspace_compatible ⊤ D.y₀ := ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top.ge trivial⟩

theorem projection_mul_vec_idempotent : D.pm D.y₀ * D.pm D.y₀ = D.pm D.y₀ := by
  have h : D.complex_structure_intertwine D.y₀ ^ 3 = -D.complex_structure_intertwine D.y₀ := by
    rw [show D.complex_structure_intertwine D.y₀ = ofRealHom.mapMatrix (ad D.L ℝ D.y₀) from Matrix.ext fun _ _ => by
      simp [IsHypersurfacePresentation.complex_structure_intertwine, ad, block_mem_lie_algebra_iff, Matrix.sum_apply], ← map_pow, D.mem.1, map_neg]
  rw [IsHypersurfacePresentation.pm, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, I_mul_I, smul_mul_assoc, mul_smul_comm,
    (pow_succ _ 2).symm.trans h, (pow_succ' _ 2).symm.trans h, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ _ 3, h,
    neg_mul, ← sq (D.complex_structure_intertwine D.y₀)]
  module

theorem base_dimension_eq_cone_dimension (ch : finite_scale_index.N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (c : holds_after_finite_extension.HomogeneousConePresentation D) : D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = c.N := by
  obtain ⟨a, -, -, b⟩ := ((ch D).1 _ exists_spanning_field_generators.1).2 _ exists_spanning_field_generators.1
  rw [← (count_le_succ_height_mul_pi D _ _ exists_spanning_field_generators).2.2.2.2.2.2.1, ← Module.finrank_fin_fun ℂ (n := c.N),
    ← LinearMap.finrank_range_of_inj (f := c.B.mulVecLin) c.op.2.2.2.1]
  refine congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) (le_antisymm (fun ξ h => ?_) ?_)
  · replace h : D.pm D.y₀ *ᵥ ξ = ξ := h.2.elim fun _ e => e ▸ (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) projection_mul_vec_idempotent)
    obtain ⟨t, ⟨y, m, e⟩, t0⟩ := (((tendsto_nhdsWithin_iff (f := fun t : ℂ => D.co D.y₀ D.y₀ + t • ξ)).2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), .of_forall fun t => by
        rw [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, a, h]⟩).eventually (b _ self_mem_nhdsWithin) |>.and
          self_mem_nhdsWithin).exists
    exact (Submodule.smul_mem_iff _ t0).1 (((LinearMap.range c.B.mulVecLin).add_mem_iff_right
      ⟨_, (c.bij.2 _ exists_spanning_field_generators.1).2.2⟩).1 ⟨_, (c.bij.2 y m).2.2.trans e⟩)
  · rintro _ ⟨v, rfl⟩
    have h : D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := by rw [mulVec_mulVec, c.op.2.2.2.2]
    exact ⟨top_coordinate_bound.ge trivial, _, h⟩

theorem exists_nonsingular_derivative_matrix (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (s : analytic_matrix_hypothesis) (zero_free_polydisc_iff_ring_bifiltration : topological_filter_condition) (c : holds_after_finite_extension.HomogeneousConePresentation D) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) {x} (m : x ∈ D.X) :
    ∀ᶠ k in atTop, ∃ E : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ, (∀ i, D.OrthogonalTripotentDecomposition M k (E i) ∧ has_normalized_inverse_data D k (E i)) ∧
      analytic_family_at (fun i v => E i (c.pt v)) (c.cd x) := by
  obtain ⟨𝓗, h1, -, h2, h3⟩ := local_congruence_of_intertwining D c
  obtain ⟨g, O, o, -, H⟩ := zero_free_polydisc_iff_ring_bifiltration D M M0 lie_word_functional_list x m
  obtain ⟨x1, deformed_anticommutator, -⟩ := c.bij.2 x m
  let G : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ := Fin.cons 1 fun p v => v p
  choose E e1 e2 _ using fun i => H _ ((h1 (G i)).1 (i.cases (one_mem _) h2))
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := _root_.mem_nhds_iff.1 (inter_mem (c.op.1.mem_nhds x1) (tendsto_nhdsWithin_iff.2
    ⟨(c.ana_103.1 _ x1).continuousAt, mem_of_superset (c.op.1.mem_nhds x1) fun v a => (c.bij.1 v a).1⟩ (deformed_anticommutator.symm ▸ o)))
  have j := (h3 _).1 ((s D).2.1 g).1
  have t : ∀ i, TendstoUniformlyOn (fun k v => E i k (c.pt v) * D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt v) ^ k) (G i) atTop U := fun i =>
    (((e2 i).comp c.pt).mono fun v a => (u1 a).2).congr_right fun v a => congrArg (G i) (c.bij.1 v (u1 a).1).2
  have : Tendsto (fun k => exists_auxiliary_polynomial_degree_bound (fun i v => E i k (c.pt v) * D.automorphy_factor_pow_ne_zero_and_continuous g (c.pt v) ^ k) (c.cd x)) atTop (𝓝 (exists_auxiliary_polynomial_degree_bound G (c.cd x))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (Fin.cases ((t i).tendsto_at triple_sub_one_mul_eq_zero) fun q => tendsto_fderiv_apply_of_convergence mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero ((e1 i).mono
      fun k a => (((h3 _).1 a.1.1.1).mul (j.pow k)).mono fun v a => (u1 a).1) (t i)
        (i.cases (differentiableAt_const _) fun p => differentiableAt_apply p _) _)
  filter_upwards [eventually_all.2 e1, ((continuous_id.matrix_det.tendsto _).comp this).eventually_ne (modular_condition_iff_unit.2
    fun a v e => by
      obtain rfl : a = 0 := by simpa [G] using e 0
      exact ⟨rfl, funext fun p => by simpa [G, (hasFDerivAt_apply p _).fderiv] using e p.succ⟩),
    ((t 0).tendsto_at triple_sub_one_mul_eq_zero).eventually_ne one_ne_zero] with k a b n
  exact ⟨fun i => E i k, a, .cancel_nonzero_differentiable_factor (fun i => ((h3 _).1 (a i).1.1.1 _ x1).differentiableAt)
    ((j _ x1).pow k).differentiableAt (right_ne_zero_of_mul n) (modular_condition_iff_unit.1 b)⟩

theorem encard_ge_of_short_vector {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) (com_109 : 0 < k) : ∀ᶠ j in atTop, P (k * j) :=
  (tendsto_id.const_mul_atTop' com_109).eventually h

theorem analytic_estimate_of_homogeneous_cone (ch : finite_scale_index.N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (wo : holds_after_finite_extension.analytic_regularity_3) (s : analytic_matrix_hypothesis) (zero_free_polydisc_iff_ring_bifiltration : topological_filter_condition) (matrix_lattice_of_coprime_level : finite_family_type) (norm_sq_mul_pow_le_sum_of_squares : algebraic_specialization_condition_1) (a0 : analytic_multivariate_polynomial_condition)
    (c : holds_after_finite_extension.HomogeneousConePresentation D) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) : ∃ (k : ℕ) (A : GradedAnalyticSystem D.X c.N), 0 < k ∧
      (∀ x : D.X, ∀ᶠ v in 𝓝 0, (A.φ x v).1 = c.pt (c.cd x + v)) ∧
      ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.OrthogonalTripotentDecomposition M (k * j) f ∧ φ = fun x => f x.1) ∧ (φ ∈ A.J j → ∃ f,
        (∀ γ, real_matrix_condition D.L D.y₀ γ → SeparatingPolynomialData D (k * j) (height_estimate_of_quartic_duplication D γ (k * j) f)) ∧ φ = fun x => f x.1) := by
  classical
  have := a0 D M ⊤ _ M0 lie_word_functional_list exists_spanning_field_generators
  have ir := (count_le_succ_height_mul_pi D _ _ exists_spanning_field_generators).2.2.2.2.2.2.2.1
  rw [show D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (mem_derivation_residue_set_top.ge trivial)] at this ir
  rw [base_dimension_eq_cone_dimension ch count_le_succ_height_mul_pi c] at this
  obtain ⟨k, A, com_109, H⟩ := this
  obtain ⟨φ, ev⟩ : ∃ φ : D.X → (Fin c.N → ℂ) → D.X, ∀ x, ∀ᶠ v in 𝓝 0, (φ x v).1 = c.pt (c.cd x + v) :=
    ⟨fun x v => if h : c.cd x + v ∈ c.Ω then ⟨_, (c.bij.1 _ h).1⟩ else x, fun x => (((continuous_const_add _).tendsto' 0 _
      (add_zero _)).eventually (c.op.1.mem_nhds (c.bij.2 x x.2).1)).mono fun v h => congrArg Subtype.val (dif_pos h)⟩
  have ana_103 : ∀ {w f} (x : D.X), D.OrthogonalTripotentDecomposition M w f → AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd x) := fun x h =>
    ((local_congruence_of_intertwining D c).choose_spec.2.2.2 _).1 h.1.1 _ (c.bij.2 x x.2).1
  have im : ∀ {w} {f : Fin (c.N + 1) → complex_coordinate_condition D.n ℝ → ℂ} (x : D.X), (∀ i, D.OrthogonalTripotentDecomposition M w (f i)) →
      (parametrized_analytic_family_condition (φ x) (fun i y => f i y.1) ↔ analytic_family_at (fun i v => f i (c.pt v)) (c.cd x)) := fun x h =>
    differentiable_transition (fun i => (ana_103 x (h i)).differentiableAt) fun i => (ev x).mono fun _ => congrArg _
  refine ⟨k, ⟨A, φ, ⟨⟨_, exists_spanning_field_generators.1⟩⟩, fun i j => ⟨fun u h => (H j u).1.2 (((H j u).2.1 h).imp fun _ a => ⟨a.1, a.2.2⟩),
    fun u h => ?_⟩, fun x => ⟨Subtype.ext ((ev x).self_of_nhds.trans (by rw [add_zero, (c.bij.2 x x.2).2.1])),
      fun j u h => ?_⟩, fun x => ?_, fun j u h => ?_⟩, com_109, ev, fun j u => ⟨(H j u).1, fun h =>
        ((H j u).2.1 h).imp fun _ a => a.2⟩⟩
  · obtain ⟨f, a, rfl⟩ := (H i u).1.1 h
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · obtain ⟨g, b, rfl⟩ := (H j u).1.1 h
      exact ⟨(H _ _).1.2 ⟨_, mul_add k i j ▸ tripotent_decomposition_mul s a b, rfl⟩, fun e => (ir f g a.1.1 b.1.1 fun y m =>
        congrFun e ⟨y, m⟩).imp (fun z => funext fun x => z x.1 x.2) fun z => funext fun x => z x.1 x.2⟩
    · obtain ⟨g, b, d, rfl⟩ := (H j u).2.1 h
      refine (H _ _).2.2 ⟨_, mul_add k i j ▸ tripotent_decomposition_mul s a b, fun γ t => ?_, rfl⟩
      rw [mul_add, show height_estimate_of_quartic_duplication D γ (k * i + k * j) (f * g) = height_estimate_of_quartic_duplication D γ (k * i) f * height_estimate_of_quartic_duplication D γ (k * j) g from funext fun y => by
        rw [Pi.mul_apply, height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, pow_add, Pi.mul_apply, mul_div_mul_comm]]
      exact separating_polynomial_mul matrix_lattice_of_coprime_level M0 (((s D).2.2 γ _ f t).2.1 M a) (d γ t)
  · obtain ⟨f, a, rfl⟩ := (H j u).1.1 h
    exact ((ana_103 x a).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).congr
      ((ev x).mono fun _ e => congrArg f e.symm)
  · obtain ⟨j, ⟨E, a, n⟩, eventually_eq_of_equal_invariants⟩ := ((encard_ge_of_short_vector (exists_nonsingular_derivative_matrix local_congruence_of_intertwining s zero_free_polydisc_iff_ring_bifiltration c M0 lie_word_functional_list x.2) com_109).and (eventually_gt_atTop 0)).exists
    obtain ⟨i, b⟩ : ∃ i, E i x ≠ 0 := by
      by_contra! z
      exact one_ne_zero (n 1 0 fun i => by simp [(c.bij.2 x x.2).2.1, z]).1
    exact ⟨⟨j, _, (H j _).2.2 ⟨E i, (a i).1, fun γ t => norm_sq_mul_pow_le_sum_of_squares D _ _ (mul_pos com_109 eventually_eq_of_equal_invariants) (((s D).2.2 γ _ _ t).2.2 (a i).2), rfl⟩,
      b⟩, j, _, eventually_eq_of_equal_invariants, fun i => (H j _).1.2 ⟨E i, (a i).1, rfl⟩, (im x fun i => (a i).1).2 n⟩
  · choose f a b using fun i => (H j _).1.1 (h i)
    obtain rfl := funext b
    refine ⟨_, _, (H _ _).1.2 ⟨_, orthogonal_decomposition_pow s (wo D c M _ f a) k, rfl⟩, fun x => ?_⟩
    rw [im x a, ← modular_condition_iff_unit, Pi.pow_apply, pow_ne_zero_iff com_109.ne']
    simp only [exists_auxiliary_polynomial_degree_bound, (c.bij.2 x x.2).2.1]

def exists_homogeneous_polynomial_presentation : Prop := ∀ (D : IsHypersurfacePresentation) (M m : ℕ), 0 < M → 3 ∣ M → 0 < m → ∃ (r : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ), ∃ 𝒯,
  ((∀ T ∈ 𝒯, T.card = 1) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∃ w, m ∣ w ∧ 0 < w ∧ ∀ j f, D.OrthogonalTripotentDecomposition M (w * j) f ↔
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) ∧ D.Base M θ 𝒯

theorem analytic_differentiability_of_auxiliary_bounds (ch : finite_scale_index.N.analytic_matrix_condition_17) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (wo : holds_after_finite_extension.analytic_regularity_3) (s : analytic_matrix_hypothesis) (zero_free_polydisc_iff_ring_bifiltration : topological_filter_condition)
    (matrix_lattice_of_coprime_level : finite_family_type) (norm_sq_mul_pow_le_sum_of_squares : algebraic_specialization_condition_1) (a0 : analytic_multivariate_polynomial_condition) (commuting_span_involution_bound : filter_topology_condition) (fg : exists_projective_image_coordinates) : exists_homogeneous_polynomial_presentation := fun D M μ M0 lie_word_functional_list mu_ne_zero => by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨k, A, com_109, ev, H⟩ := analytic_estimate_of_homogeneous_cone ch count_le_succ_height_mul_pi local_congruence_of_intertwining wo s zero_free_polydisc_iff_ring_bifiltration matrix_lattice_of_coprime_level norm_sq_mul_pow_le_sum_of_squares a0 c M0 lie_word_functional_list
  obtain ⟨e, r, θ, 𝒯, symmetric_shear_conjugation, e0, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := fg _ _ A μ mu_ne_zero
  choose u u1 mem_subfield_of_algebraic_sequence using fun i => (H _ _).1.1 ((g1 1 fun x => θ x i).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun x =>
    (MvPolynomial.eval_X i).symm⟩)
  obtain rfl : θ = fun x i => u i x.1 := funext₂ fun x i => congrFun (mem_subfield_of_algebraic_sequence i) x
  rw [mul_one] at u1
  have wei_121 := mul_pos com_109 e0
  have transform_polynomial_pair : ∀ j f, D.OrthogonalTripotentDecomposition M (k * e * j) f ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧
      ∀ y ∈ D.X, f y = eval (fun i => u i y) P := fun j f => by
    rw [mul_assoc]
    exact ⟨fun h => ((g1 j _).1 ((H _ _).1.2 ⟨f, h, rfl⟩)).imp fun _ a => ⟨a.1, fun y m => a.2 ⟨y, m⟩⟩, fun ⟨P, a, b⟩ =>
      ((H _ _).1.1 ((g1 j fun x => f x.1).2 ⟨P, a, fun x => b x.1 x.2⟩)).elim fun _ h => tripotent_decomposition_congr lv h.1 fun y m =>
        congrFun h.2 ⟨y, m⟩⟩
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => g2.ne ⟨y, m⟩ trivial (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (aeval_smul_of_homogeneous v t h)
  have commute_ad : ∀ a : D.CompactDomainData, ∃ Θ, a.Ext M (fun y i => u i y) 𝒯 Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.PeriodUniformization (a.complex_linear_combination_1 z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x ^ (k * e) = u i y :=
    fun a => by
      obtain ⟨η, eta_pos, O, def_101, ist_100, matrix_criterion_of_valuation_reduction, T⟩ := matrix_lattice_of_coprime_level D M a _ M0 a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
      choose Θ t1 t2 matrix_submodule_bound_combined using fun i => T _ _ (u1 i)
      have exists_subst_hom_preserving_constant := Set.prod_mono (fg_adjoin_and_is_transcendence_basis (m := a.m) M0 eta_pos) ist_100
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (exists_subst_hom_preserving_constant m), fun p m T t z => ?_, η, eta_pos,
        fun x m => ((((ch D).1 _ exists_spanning_field_generators.1).1 x (a.exists_finite_valuation_cover_2.2 m)).eventually (def_101.mem_nhds (ist_100 ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 eta_pos).trans_le (p j)
        (matrix_criterion_of_valuation_reduction x (a.exists_finite_valuation_cover_2.2 m) (ist_100 ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.exists_finite_valuation_cover_2.2 m) (ist_100 ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, rfl, b⟩ := lift_compatibility_of_intertwining T t
      obtain ⟨f, f1, f2⟩ := (H _ _).2 b
      refine (Finset.prod_singleton _ _).trans (matrix_submodule_bound_combined i (fun a x m j y t => (f1 1 (((lv D M).1 1).1 (one_mem _)).1 a x m j y
        t).congr' ((eventually_ge_atTop 0).mono fun l analytic_at_of_local_condition => congrArg (· / _) ?_)) p (exists_subst_hom_preserving_constant m) z)
      obtain ⟨i', n⟩ := Function.ne_iff.1 (g2.ne ⟨_, (t l analytic_at_of_local_condition).1⟩ trivial)
      have := (u1 i').2 1 (one_mem _) _ (t l analytic_at_of_local_condition).1
      rw [one_matrix_action, eq_comm, mul_eq_right₀ n] at this
      rw [height_estimate_of_quartic_duplication, one_matrix_action, show D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D 1) _ ^ _ = 1 from this, div_one]
      exact (congrFun f2 ⟨_, (t l analytic_at_of_local_condition).1⟩).symm
  refine ⟨r, fun y i => u i y, 𝒯, ⟨fun T t => (lift_compatibility_of_intertwining T t).elim fun _ a => a.1 ▸ rfl, symmetric_shear_conjugation.2, _, symmetric_shear_conjugation.1.mul_left k, wei_121, transform_polynomial_pair⟩,
    fun i => (u1 i).1, ⟨_, wei_121, transform_polynomial_pair⟩, ⟨fun y m => g2.ne ⟨y, m⟩ trivial, fun y m =>
    g2.exists_bounded_eliminant_of_invariant_family ⟨y, m⟩ trivial, fun z a b h => (g2.image z a b fun j P p q => h j P p fun y m => q ⟨y, m⟩ trivial).elim
      fun x a => ⟨x.1, x.2, a.2⟩⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (commute_ad a).imp fun _ h => h.1, (commuting_span_involution_bound D M M0 lie_word_functional_list).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (commute_ad a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ y' ≠ y) → ∃ E : ℕ → complex_coordinate_condition D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.OrthogonalTripotentDecomposition M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * sum_100 D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (sum_100 D y' * sum_100 D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := zero_free_polydisc_iff_ring_bifiltration D M M0 lie_word_functional_list y m
      obtain ⟨E, e1, e2, spe_100⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, spe_100 y' m' n⟩
    obtain ⟨E, e1, e2, spe_100⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (encard_ge_of_short_vector ((e1.and d1).and ((spe_100.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) wei_121).exists
    obtain ⟨P, a1, a2⟩ := (transform_polynomial_pair j _).1 a
    obtain ⟨Q, evr_100, blm_100⟩ := (transform_polynomial_pair j _).1 b
    rw [a2 y m, a2 y' m', blm_100 y m, blm_100 y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ evr_100, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have ana_103 := fun i => (((local_congruence_of_intertwining D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    obtain rfl := ((differentiable_transition ana_103 fun i => (ev ⟨_, m⟩).mono fun _ => congrArg (u i)).1 (level_subgroup_of_matrix_and_polynomial ⟨_, m⟩) (-t) v fun i => by
      have := HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 (ana_103 i).hasFDerivAt d
      rw [← (this.congr_of_eventuallyEq (f₁ := fun t => u i (y t)) (n.mono fun t m =>
        congrArg (u i) (c.bij.2 _ m).2.1.symm)).deriv, h i, neg_mul]
      exact neg_add_eq_zero.2 (congrArg (t * u i ·) (c.bij.2 _ m).2.1)).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨bracket_quadratic_form_le, x, x1, rfl⟩ z
    obtain ⟨j, f, eventually_eq_of_equal_invariants, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (transform_polynomial_pair j _).1 (orthogonal_decomposition_pow s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ (k * e)) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 bracket_quadratic_form_le)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨bracket_quadratic_form_le, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y mixed_anticommutator_eq_scaled_delta.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z mixed_anticommutator_eq_scaled_delta) (k * e)
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y mixed_anticommutator_eq_scaled_delta.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ (k * e)] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow eventually_eq_of_equal_invariants.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

theorem exists_valuation_adapted_coordinates (h : exists_homogeneous_polynomial_presentation) : absolute_value_hypothesis := fun D M M0 lie_word_functional_list => Exists₃.imp (fun _ _ _ => And.right) (h D M 1 M0 lie_word_functional_list one_pos)

end finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
