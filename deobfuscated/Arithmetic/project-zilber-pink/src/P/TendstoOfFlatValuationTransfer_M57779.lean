import P.TendstoOfFlatValuationTransfer_M73757

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def is_period_function (f : WittCoordinateLift (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ theta_coordinate_value_pow_four_transform g r}
def exists_galois_equivariant_injection (μ : IteratedIdealBounds r ℚ) (S : WittCoordinateLift r) : ℂ := eval_product_coeff_relation (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem lift_character_mul (μ : IteratedIdealBounds r ℚ) (S S' : WittCoordinateLift r) : exists_galois_equivariant_injection μ (S + S') = exists_galois_equivariant_injection μ S * exists_galois_equivariant_injection μ S' := by
  rw [exists_galois_equivariant_injection, Matrix.mul_add, trace_add]; exact scaled_corrections_mem_valuation_subring.determinant_product_equations_add _ _
theorem galois_injection_product_formula (μ μ' : IteratedIdealBounds r ℚ) (S : WittCoordinateLift r) : exists_galois_equivariant_injection (μ + μ') S = exists_galois_equivariant_injection μ S * exists_galois_equivariant_injection μ' S := by
  rw [exists_galois_equivariant_injection, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact scaled_corrections_mem_valuation_subring.determinant_product_equations_add _ _
theorem theta_term_zero (S : WittCoordinateLift r) : exists_galois_equivariant_injection 0 S = 1 := by simp [exists_galois_equivariant_injection, eval_product_coeff_relation]
theorem equivariant_injection_zero (μ : IteratedIdealBounds r ℚ) : exists_galois_equivariant_injection μ 0 = 1 := by simp [exists_galois_equivariant_injection, eval_product_coeff_relation]
theorem norm_fourier_term (μ : IteratedIdealBounds r ℚ) (S : WittCoordinateLift r) : ‖exists_galois_equivariant_injection μ S‖ = Real.exp (-(2 * Real.pi * (exists_positive_trace_ratio μ * S.map im).trace)) := by
  rw [exists_galois_equivariant_injection, eval_product_coeff_relation, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, exists_positive_trace_ratio, im_sum, re_sum]
theorem norm_equivariant_injection_le (μ : IteratedIdealBounds r ℚ) (S : WittCoordinateLift r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖exists_galois_equivariant_injection μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [norm_fourier_term, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure FourierJacobiConditions (M k : ℕ) (μ : IteratedIdealBounds r ℚ) (f : WittCoordinateLift (g + r) → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : is_period_function f
  idx : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ S : WittCoordinateLift r, S.IsSymm → f (T + idempotent_glue_mul g S) = exists_galois_equivariant_injection μ S * f T
  norm_sq_mul_pow_le_sum_of_squares : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ‖f T‖ ≤ C * ‖number_field_evaluation_estimate M (local_component_lifting T)‖ ^ k * ‖exists_galois_equivariant_injection μ (is_semisimple_ad_of_commuting T)‖
variable {M k k' : ℕ} {μ μ' : IteratedIdealBounds r ℚ} {f f' : WittCoordinateLift (g + r) → ℂ} {Q Q' Q'' : Set (IteratedIdealBounds r ℚ)}
theorem FourierJacobiConditions.add (h : FourierJacobiConditions M k μ f) (h' : FourierJacobiConditions M k μ f') : FourierJacobiConditions M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨C', p', b'⟩ := h'.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨h.integral_of_derivation_valuation_bounds.add h'.integral_of_derivation_valuation_bounds, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem FourierJacobiConditions.mul (h : FourierJacobiConditions M k μ f) (h' : FourierJacobiConditions M k' μ' f') : FourierJacobiConditions M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨C', p', b'⟩ := h'.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨h.integral_of_derivation_valuation_bounds.mul h'.integral_of_derivation_valuation_bounds, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, galois_injection_product_formula]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, galois_injection_product_formula, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem FourierJacobiConditions.const (c : ℂ) : FourierJacobiConditions M 0 0 (fun _ : WittCoordinateLift (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [theta_term_zero], ‖c‖, norm_nonneg _, by simp [theta_term_zero]⟩
theorem FourierJacobiConditions.tendsto_of_flat_valuation_transfer : FourierJacobiConditions M 0 0 (1 : WittCoordinateLift (g + r) → ℂ) := FourierJacobiConditions.const 1
theorem FourierJacobiConditions.exists_bounded_local_ideal_expansion : FourierJacobiConditions M k μ (0 : WittCoordinateLift (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem FourierJacobiConditions.smul (c : ℂ) (h : FourierJacobiConditions M k μ f) : FourierJacobiConditions M k μ (c • f) := by
  have := (FourierJacobiConditions.const c).mul h
  rwa [zero_add, zero_add] at this
theorem FourierJacobiConditions.pow (h : FourierJacobiConditions M k μ f) (n : ℕ) : FourierJacobiConditions M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using FourierJacobiConditions.tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem FourierJacobiConditions.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → IteratedIdealBounds r ℚ} {f : ι → WittCoordinateLift (g + r) → ℂ}
    (h : ∀ i, FourierJacobiConditions M (k i) (μ i) (f i)) : FourierJacobiConditions M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FourierJacobiConditions.tendsto_of_flat_valuation_transfer
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def period_function_space_2 (g M k : ℕ) (Q : Set (IteratedIdealBounds r ℚ)) : Submodule ℂ (WittCoordinateLift (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, FourierJacobiConditions M k μ f}
theorem FourierJacobiConditions.analytic_sequence_of_auxiliary_hypotheses (h : FourierJacobiConditions M k μ f) (m : μ ∈ Q) : f ∈ period_function_space_2 g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem map_mem_period_space (φ : (WittCoordinateLift (g + r) → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, FourierJacobiConditions M k μ f → φ f ∈ period_function_space_2 g M k' Q')
    (m : f ∈ period_function_space_2 g M k Q) : φ f ∈ period_function_space_2 g M k' Q' :=
  (Submodule.span_le (p := (period_function_space_2 g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem mul_mem_period_space (h : f ∈ period_function_space_2 g M k Q) (h' : f' ∈ period_function_space_2 g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ period_function_space_2 g M (k + k') Q'' :=
  map_mem_period_space (LinearMap.mulRight ℂ f') (fun μ a f b => map_mem_period_space (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').analytic_sequence_of_auxiliary_hypotheses (q μ a μ' a')) h') h
def MonodromySubspaceConditions (𝒬 : ℕ → Set (IteratedIdealBounds r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem prod_mem_period_space {𝒬 : ℕ → Set (IteratedIdealBounds r ℚ)} (q : MonodromySubspaceConditions 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → WittCoordinateLift (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ period_function_space_2 g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ period_function_space_2 g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FourierJacobiConditions.tendsto_of_flat_valuation_transfer.analytic_sequence_of_auxiliary_hypotheses q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact mul_mem_period_space (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem period_function_pow {𝒬 : ℕ → Set (IteratedIdealBounds r ℚ)} (q : MonodromySubspaceConditions 𝒬) {d : ℕ} (h : f ∈ period_function_space_2 g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ period_function_space_2 g M (n * k) (𝒬 (n * d)) := by
  simpa using prod_mem_period_space q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem homogeneous_eval_family {𝒬 : ℕ → Set (IteratedIdealBounds r ℚ)} (q : MonodromySubspaceConditions 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : WittCoordinateLift (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ period_function_space_2 g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ period_function_space_2 g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact prod_mem_period_space q _ fun i _ => period_function_pow q (h i) _
theorem exists_fourier_jacobi_decomposition (h : f ∈ period_function_space_2 g M k Q) : ∃ c : IteratedIdealBounds r ℚ →₀ (WittCoordinateLift (g + r) → ℂ), (∀ μ, FourierJacobiConditions M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : IteratedIdealBounds r ℚ →₀ (WittCoordinateLift (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, FourierJacobiConditions.exists_bounded_local_ideal_expansion]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => FourierJacobiConditions.exists_bounded_local_ideal_expansion, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def exists_bounded_eliminant_of_invariant_family (μ : IteratedIdealBounds r ℚ) : Multiplicative (WittCoordinateLift r) →* ℂ where
  toFun S := exists_galois_equivariant_injection μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [equivariant_injection_zero]
  map_mul' S S' := by rw [← lift_character_mul, toAdd_mul, transpose_add]; congr 1; abel
theorem symmetric_eq_of_form_eq (h : μ.IsSymm) (h' : μ'.IsSymm) (e : exists_bounded_eliminant_of_invariant_family μ = exists_bounded_eliminant_of_invariant_family μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : IteratedIdealBounds r ℚ, ν.IsSymm → (exists_positive_trace_ratio ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [exists_positive_trace_ratio, s.apply i j, two_mul]
  change ‖exists_galois_equivariant_injection μ _‖ = ‖exists_galois_equivariant_injection μ' _‖ at this
  rw [norm_fourier_term, norm_fourier_term, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def PositiveTraceInvolution (Γ : Subgroup (GermExpressionBound (g + r))) (k : ℕ) (f : WittCoordinateLift (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, f (arithmeticAction_1 γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : WeightedAutomorphyFactor) {Γ : Subgroup (GermExpressionBound (g + r))} (hΓ : ∀ γ ∈ Γ, laurent_series_compatible γ) (h : f ∈ period_function_space_2 g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : PositiveTraceInvolution Γ k f) : ∃ (s : Finset (IteratedIdealBounds r ℚ)) (c : IteratedIdealBounds r ℚ → WittCoordinateLift (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ FourierJacobiConditions M k' μ (c μ) ∧ PositiveTraceInvolution Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := exists_fourier_jacobi_decomposition h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (WittCoordinateLift r)) ℂ).comp (fun ν : c.support => exists_bounded_eliminant_of_invariant_family ν.1)
    fun a b e => Subtype.ext (symmetric_eq_of_form_eq (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (arithmeticAction_1 γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have auxiliary_polynomial_substitution_1 := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.homogeneous_triple_comparison hT auxiliary_polynomial_substitution_1
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.aeval_mem_valuation_subring_2 (hΓ γ hγ) hT) _ auxiliary_polynomial_substitution_1, (w ν).idx _ hT _ auxiliary_polynomial_substitution_1]
  change _ * exists_galois_equivariant_injection _ _ = _
  ring

def height_estimate_of_quartic_duplication (k : ℕ) (γ : GermExpressionBound (g + r)) : (WittCoordinateLift (g + r) → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r) → ℂ where
  toFun f T := f (arithmeticAction_1 γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem FourierJacobiConditions.height_estimate_of_quartic_duplication (H : WeightedAutomorphyFactor) {𝒯} (l : Sig_100 g M 𝒯) {γ : GermExpressionBound (g + r)} (p : laurent_series_compatible γ) (h : FourierJacobiConditions M (2 * k) μ f) :
    FourierJacobiConditions M (2 * k) μ (height_estimate_of_quartic_duplication k γ f) := by
  obtain ⟨C, c0, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨((h.integral_of_derivation_valuation_bounds.comp (differentiable_on_arithmetic_action γ.1 fun T a => H.interpolation_bound_of_height p a) fun T a => H.aeval_mem_valuation_subring_2 p a).mul
    (((differentiable_at_det (A := fun T => den γ.1 (Matrix.of T)) (differentiable_on_affine_matrix_entry _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.interpolation_bound_of_height p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.homogeneous_triple_comparison a s).2.2.2 γ p).1, ((H.homogeneous_triple_comparison a s).2.2.2 γ p).2, h.idx _ (H.aeval_mem_valuation_subring_2 p a) S s, mul_div_assoc]
  · have := b _ (H.aeval_mem_valuation_subring_2 p a)
    rw [H.finite_evaluation_moment_bound l p a, norm_fourier_term, H.im_diagonal_quadratic_form p a, ← norm_fourier_term] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.interpolation_bound_of_height p a)) k)]
    exact this.trans_eq (by ring)

theorem automorphy_bound_of_finite_cosets (H : WeightedAutomorphyFactor) {𝒯} (l : Sig_100 g M 𝒯) {Γ Γ₁ : Subgroup (GermExpressionBound (g + r))} (hΓ : ∀ γ ∈ Γ, laurent_series_compatible γ)
    (group_action_of_lie_data : ∃ G : Set (GermExpressionBound (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (IteratedIdealBounds r ℚ)} (q : MonodromySubspaceConditions 𝒬) {d : ℕ} (h : f ∈ period_function_space_2 g M (2 * k) (𝒬 d)) (i : PositiveTraceInvolution Γ₁ k f) :
    ∃ n, ∃ F ∈ period_function_space_2 g M (2 * (n * k)) (𝒬 (n * d)), PositiveTraceInvolution Γ (n * k) F ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, F T = 0 ↔ ∃ γ ∈ Γ, f (arithmeticAction_1 γ.1 T) = 0 := by
  obtain ⟨G, evaluate_relation_family, group_action_of_lie_data⟩ := group_action_of_lie_data
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((evaluate_relation_family.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := group_action_of_lie_data γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have shifted_commutator_sandwich_eq_zero : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, height_estimate_of_quartic_duplication k δ f (arithmeticAction_1 γ.1 T) = (den γ.1 T).det ^ k * height_estimate_of_quartic_duplication k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.interpolation_bound_of_height (hΓ γ a) t
      rw [H.siegel_arithmetic_action_mul (hΓ γ a) (hΓ δ b) t, H.det_den_mul (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have mul_106 : ∀ γ : Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      height_estimate_of_quartic_duplication k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = height_estimate_of_quartic_duplication k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.interpolation_bound_of_height b (H.aeval_mem_valuation_subring_2 a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.siegel_arithmetic_action_mul a b t, H.det_den_mul a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.aeval_mem_valuation_subring_2 a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, height_estimate_of_quartic_duplication k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := prod_mem_period_space q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      map_mem_period_space (height_estimate_of_quartic_duplication k (x.out : Γ).1⁻¹) (fun μ a f b => (b.height_estimate_of_quartic_duplication H l (hΓ _ (Γ.inv_mem x.out.2))).analytic_sequence_of_auxiliary_hypotheses a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => height_estimate_of_quartic_duplication k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [shifted_commutator_sandwich_eq_zero γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, mul_106 _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, height_estimate_of_quartic_duplication k γ f T = 0 ↔ f (arithmeticAction_1 γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.interpolation_bound_of_height (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [mul_106 _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end is_admissible_matrix.subfield_descent
