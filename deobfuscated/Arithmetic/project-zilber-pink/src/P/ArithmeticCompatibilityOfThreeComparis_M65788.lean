import P.HomogeneousMemSpanOfDegreeGt_M61545
import P.ExistsFixedTripotentOfIdempotent_M84990
import P.EvalAppendRenameRight_M22530

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.Sc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.ZeroFreePolydisc Set Filter Topology
open is_admissible_matrix (eval_product_coeff_relation exists_nonzero_twisted_power_sum)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ : complex_coordinate_condition n ℂ} {k k' : ℕ} {χ χ' : complex_coordinate_condition n ℚ} {f f' : DifferentialGeneratingSystem D μ₀ → ℂ} {F : complex_coordinate_condition n ℂ → ℂ} {b : transform_compatible n ℝ}
variable (D μ₀) in
def exists_simultaneous_valuation_decomposition : Subalgebra ℂ (transform_compatible n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ‖φ a‖ ≤ C * hom_100 a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * hom_100 a ^ j ≤ |C| * hom_100 a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_homogeneous_vanishing_bound_1 a) l) (pow_nonneg (zero_le_one.trans (one_le_homogeneous_vanishing_bound_1 a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : FilteredRationalSection D μ₀ k χ f) (g : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → (fun a => f (ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B)) ∈ exists_simultaneous_valuation_decomposition D μ₀) : HolomorphicWeightForm D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem holomorphic_weight_form_mul (h : HolomorphicWeightForm D μ₀ k χ f) (h' : HolomorphicWeightForm D μ₀ k' χ' f') : HolomorphicWeightForm D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((rational_section_of_holomorphic h).mul (rational_section_of_holomorphic h')) fun μ B u => (exists_simultaneous_valuation_decomposition D μ₀).mul_mem (h.scaled_span_pow_mul_mem μ B u) (h'.scaled_span_pow_mul_mem μ B u)
theorem holomorphic_weight_form_const (z : ℂ) : HolomorphicWeightForm D μ₀ 0 0 fun _ => z := mk (FilteredRationalSection.c z) fun _ _ _ => (exists_simultaneous_valuation_decomposition D μ₀).algebraMap_mem z
theorem analytic_bounds_add (h : HolomorphicWeightForm D μ₀ k χ f) (h' : HolomorphicWeightForm D μ₀ k χ f') : HolomorphicWeightForm D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (exists_simultaneous_valuation_decomposition D μ₀).add_mem (h.scaled_span_pow_mul_mem μ B u) (h'.scaled_span_pow_mul_mem μ B u)⟩
variable (D μ₀) in
def differential_function_space (k : ℕ) : Submodule ℂ (DifferentialGeneratingSystem D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, HolomorphicWeightForm D μ₀ k χ f}
theorem holomorphic_form_mem (h : HolomorphicWeightForm D μ₀ k χ f) : f ∈ differential_function_space D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem map_mem_differential_space (T : (DifferentialGeneratingSystem D μ₀ → ℂ) →ₗ[ℂ] DifferentialGeneratingSystem D μ₀ → ℂ) (t : ∀ χ f, HolomorphicWeightForm D μ₀ k χ f → T f ∈ differential_function_space D μ₀ k') (h : f ∈ differential_function_space D μ₀ k) :
    T f ∈ differential_function_space D μ₀ k' := (Submodule.span_le (p := (differential_function_space D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem block_diagonal_mul_1 (h : f ∈ differential_function_space D μ₀ k) (h' : f' ∈ differential_function_space D μ₀ k') : f * f' ∈ differential_function_space D μ₀ (k + k') :=
  map_mem_differential_space (LinearMap.mulRight ℂ f') (fun _ f u => map_mem_differential_space (LinearMap.mulLeft ℂ f) (fun _ _ v => holomorphic_form_mem (holomorphic_weight_form_mul u v)) h') h
theorem pow_mem_differential_function_space (h : f ∈ differential_function_space D μ₀ k) (q : ℕ) : f ^ q ∈ differential_function_space D μ₀ (k * q) := by
  induction q with
  | zero => exact holomorphic_form_mem (holomorphic_weight_form_const 1)
  | succ q ih => rw [pow_succ]; exact block_diagonal_mul_1 ih h
theorem exists_weight_form_decomposition (h : f ∈ differential_function_space D μ₀ k) : ∃ (s : Finset (complex_coordinate_condition n ℚ)) (g : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ),
    (∀ χ ∈ s, HolomorphicWeightForm D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := holomorphic_weight_form_mul (holomorphic_weight_form_const z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [analytic_bounds_add (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def arithmetic_compatibility_of_three_comparisons : Subalgebra ℂ (complex_coordinate_condition n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ differential_function_space D μ₀ 0, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (block_diagonal_mul_1 a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, holomorphic_form_mem (holomorphic_weight_form_const c), fun _ _ _ => rfl⟩
theorem holomorphic_weight_form_restrict_box (h : HolomorphicWeightForm D μ₀ k χ f) : HolomorphicWeightForm D.box_parametrization_bot μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem mem_affine_pullback_box (h : F ∈ arithmetic_compatibility_of_three_comparisons D μ₀) : F ∈ affine_pullback_mem D.box_parametrization_bot μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := exists_weight_form_decomposition a
  exact ⟨0, s, g, fun χ o => ⟨holomorphic_weight_form_restrict_box (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem analytic_at_lifted_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → complex_coordinate_condition n ℂ} {L : E → DifferentialGeneratingSystem D μ₀} {v : E} (h : F ∈ arithmetic_compatibility_of_three_comparisons D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, IntegralDifferentialBasis D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := exists_weight_form_decomposition m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | IntegralDifferentialBasis D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : BoundedCoefficientFamily D μ₀)
include c
theorem weight_zero_function_descends (h : f ∈ differential_function_space D μ₀ 0) : ∃ F ∈ arithmetic_compatibility_of_three_comparisons D μ₀, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := exists_weight_form_decomposition h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem holomorphic_weight_form_comp_action (u : real_matrix_condition D μ₀ b) (h : HolomorphicWeightForm D μ₀ k χ f) : HolomorphicWeightForm D μ₀ k χ (f ∘ ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum b)) :=
  mk ⟨(rational_section_of_holomorphic h).holo.comp (fun B _ => (analytic_at_const_mul_vec _ B).analyticWithinAt) fun _ => twisted_matrix_mem_profile u,
    fun B m g d => (congrArg (f · * _) (integral_bound_aeval_compatibility _)).trans ((rational_section_of_holomorphic h).wt _ (twisted_matrix_mem_profile u m) g d), fun s v B m =>
      (congrArg f (by rw [ZeroFreePolydisc.paired_matrix_action_mul, ZeroFreePolydisc.paired_matrix_action_mul, tripotent_commutes_power_sum u v])).trans ((rational_section_of_holomorphic h).index s v _ (twisted_matrix_mem_profile u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.scaled_span_pow_mul_mem μ B m
    refine ⟨|C| * hom_100 b ^ N, N, fun a w => ?_⟩
    show ‖f (ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) (ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B))‖ ≤ _
    rw [ZeroFreePolydisc.paired_matrix_action_mul, ← matrix_projection_mul, mul_assoc, ← mul_pow, mul_comm (hom_100 b)]
    have p := zero_le_one.trans (one_le_homogeneous_vanishing_bound_1 (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (homogeneous_vanishing_bound_mul_1 a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem valuation_space_comp_matrix {Γ : Subgroup (matrix_transformation_group n)} (A : is_arithmetic_subgroup D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ arithmetic_compatibility_of_three_comparisons D μ₀) :
    (fun μ => F (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ)) ∈ arithmetic_compatibility_of_three_comparisons D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, map_mem_differential_space (LinearMap.funLeft ℂ ℂ (ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹)))) (fun _ _ v => holomorphic_form_mem (holomorphic_weight_form_comp_action c a v)) m, fun μ B v => h (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ μ)
    (ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹)) B) (lifted_field_basis_pullback (parabolic_lie_automorphism_transform a.2.1) (twisted_det_ne_zero a) (real_matrix_map_complex γ ▸ mul_vec_mem_substitution_relations_1 (A.1 γ u) v.1) ?_)⟩
  rwa [real_matrix_map_complex, mulVec_mulVec, (lift_mul_inv_and_inv_mul (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (mollify_support_and_fderiv D μ₀)) ℂ} {q : ℕ}
omit c in
def complex_coordinate_components (σ : MvPolynomial (Fin n × Fin (mollify_support_and_fderiv D μ₀)) ℂ) (B : DifferentialGeneratingSystem D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem coordinate_components_invariant (d : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → complex_coordinate_components σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : IntegralDifferentialBasis D μ₀ μ B) :
    complex_coordinate_components σ (ZeroFreePolydisc.aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D s) B) = complex_coordinate_components σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = complex_coordinate_components σ (ZeroFreePolydisc.aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (ZeroFreePolydisc.aeval_preserves_congruence (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [ZeroFreePolydisc.aeval_preserves_congruence, exists_fixed_tripotent_of_idempotent, ad_smul_of_comm_ring, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.lifted_basis_action ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, exp_action_zero, ZeroFreePolydisc.one_action_eq]
theorem weighted_product_mem_weight_zero (d1 : ∀ B g, complex_coordinate_components σ (scaled_observable_preserves_invariant_tensors B g) = g.det ^ q * complex_coordinate_components σ B) (d : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → complex_coordinate_components σ B ≠ 0) (h : f ∈ differential_function_space D μ₀ k) :
    f ^ q * complex_coordinate_components σ ^ k ∈ differential_function_space D μ₀ 0 := by
  refine map_mem_differential_space (LinearMap.mulRight ℂ (complex_coordinate_components σ ^ k)) (fun χ f h => holomorphic_form_mem (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (exists_simultaneous_valuation_decomposition D μ₀).mul_mem (h.scaled_span_pow_mul_mem μ B m) (pow_mem (eval_mem_weight_filtration (R := exists_simultaneous_valuation_decomposition D μ₀)
      (a := fun a (p : Fin n × Fin (mollify_support_and_fderiv D μ₀)) => ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B p.1 p.2) (fun i => ?_) σ) k))) (pow_mem_differential_function_space h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : DifferentialGeneratingSystem D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => analytic_at_matrix_transform B i.1 i.2)
  · show f _ * complex_coordinate_components σ _ ^ k * _ = f B * complex_coordinate_components σ B ^ k
    rw [d1, ← (rational_section_of_holomorphic h).wt B m g z]; ring
  · show f _ * complex_coordinate_components σ _ ^ k = _ * (f B * complex_coordinate_components σ B ^ k)
    rw [coordinate_components_invariant c d v m, (rational_section_of_holomorphic h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : transform_compatible n ℝ => ZeroFreePolydisc.aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B i.1 i.2) = ∑ j, fun a : transform_compatible n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (exists_simultaneous_valuation_decomposition D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((exists_simultaneous_valuation_decomposition D μ₀).algebraMap_mem _)
    simpa using abs_entry_le_vanishing_bound a j i.1
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data)
variable {Γ Λ : Subgroup (matrix_transformation_group n)} {A W : Set (complex_coordinate_condition n ℂ)}
omit c in
theorem translation_domain_of_permutation (a : is_arithmetic_subgroup D μ₀ Γ) (h : translation_domain_condition D W) : translation_domain_condition D (permuted_coordinate_valuation_gap Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← real_matrix_map_complex]
  exact congrArg (· *ᵥ p) (tripotent_commutes_power_sum (a.1 γ v) (mem_invariant_space_of_span u)).symm⟩
omit c in
theorem permuted_tripotent_estimate (m : μ ∈ prime_quotient_substitution_relations D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = twisted_mul_iterate D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [ad_translate_twisted_mul_iterate c u, adjoint_action_expansion a b c, adjoint_action_expansion a b (add_mem u c)]
  abel
theorem exists_bounded_degree_map (d1 : ∀ B g, complex_coordinate_components σ (scaled_observable_preserves_invariant_tensors B g) = g.det ^ q * complex_coordinate_components σ B)
    (d : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → complex_coordinate_components σ B ≠ 0) {s : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ} (h : ∀ χ ∈ s, IsForm_1 D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ arithmetic_compatibility_of_three_comparisons D μ₀, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * complex_coordinate_components σ B ^ k :=
  (weight_zero_function_descends c (weighted_product_mem_weight_zero c d1 d (sum_mem fun χ u => holomorphic_form_mem (holomorphic_of_is_form (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {G : holds_after_finite_extension.TranslatedThresholdFamily} {ν : holds_after_finite_extension.invariant_forms_submodule G → complex_coordinate_condition n ℂ} (k : ArithmeticAnalyticParametrization D μ₀ Γ A (arithmetic_compatibility_of_three_comparisons D μ₀) ν) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
    (q0 : 0 < q) (d1 : ∀ B g, complex_coordinate_components σ (scaled_observable_preserves_invariant_tensors B g) = g.det ^ q * complex_coordinate_components σ B)
    (d : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → complex_coordinate_components σ B ≠ 0) (ne : A.Nonempty) (us : translation_domain_condition D A) (a : is_arithmetic_subgroup D μ₀ Λ) :
    SiegelGeometry.F.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Λ) (is_admissible_matrix.exists_bounded_galois_extension (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (weighted_projectors_mul_inverse n D μ₀ h₀).2.2 Λ Γ a k.ar
  have matrix_reduction_of_auxiliary_bounds := up (fun _ u _ => valuation_space_comp_matrix c a u) a a' (le.trans inf_le_left) 
    (exists_prime_le_of_derivative_det_not_mem (fun _ u _ => valuation_space_comp_matrix c k.ar u) invariant_eq_prod_one_sub_sq zero_free_polydisc_iff_ring_bifiltration h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Λ) Y → ¬ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ arithmetic_compatibility_of_three_comparisons D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, pair_eq_code_of_equality⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (saturation_of_divisor_data.1 y).2 p (k.im.2.2 w) fun i => u ((c.exists_bounded_galois_extension a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := exists_bounded_degree_map c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, pair_eq_code_of_equality μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((saturation_of_divisor_data.1 y).1 i)).2 (map_ring_bifiltration_exp_mul_exp p i)⟩
  rw [quotient_eq_permuted_gap us] at z ⊢
  refine ⟨(c.exists_fixed_parametrization a _).2 ⟨((zero_free_polydisc_iff_ring_bifiltration n D.box_parametrization_bot μ₀ h₀ Λ a).1 _).2 ⟨saturation_of_divisor_data.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ arithmetic_subgroup_preserves_orbit a u (k.im.2.2 w), fun q m y =>
    (matrix_reduction_of_auxiliary_bounds q m y).imp fun F u => ⟨mem_affine_pullback_box u.1, u.2⟩⟩, (quotient_eq_permuted_gap bottom_box_translation_domain).trans permuted_valuation_gap_invariant⟩, (quotient_eq_permuted_gap (translation_domain_of_permutation a us)).trans permuted_valuation_gap_invariant⟩, ne.mono subset_valuation_closure,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', h_loc_4351⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := exists_rescaled_parameter_bounds G.op k.im.1.isPreconnected (k.ana_103 ψ p1) (k.ana_103 ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (subset_valuation_closure (k.im.2.1.le ⟨v, i, rfl⟩))).imp (projection_eq_of_bracket_eq_zero _) (h_loc_4351 _)))
end ArithmeticMatrix.Sc
