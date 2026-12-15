import P.ExistsFixedTripotentOfIdempotent_M84990
import P.ExistsGeometricBoundOfGenerators_M57893
import P.ExistsContinuousPolynomialDividedDiffe_M48218
import P.ExistsChartForParameterFiber_M88500
import P.MatrixBoundsOfEntrywiseApprox_M73508

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ZeroFreePolydisc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Set Filter Topology
open is_admissible_matrix (eval_product_coeff_relation exists_nonzero_twisted_power_sum)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {a b : transform_compatible n ℝ} {s : complex_coordinate_condition n ℂ} {B B' B₀ : DifferentialGeneratingSystem D μ₀} {g : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : complex_coordinate_condition n ℚ} {f f' E : DifferentialGeneratingSystem D μ₀ → ℂ} {Γ : Subgroup (matrix_transformation_group n)} {p p' : ℤ}

theorem power_sum_comparison {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (eq_zero_of_power_sums_eq_of_norm_gt (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem norm_mul_pow_le_of_norm_le {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem auxiliary_height_estimate {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (norm_mul_pow_le_of_norm_le c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact norm_mul_pow_le_of_norm_le c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def AlgebraicCoordinateData (B₀ B : DifferentialGeneratingSystem D μ₀) (a : transform_compatible n ℝ) (s : complex_coordinate_condition n ℂ) (g : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ) : Prop :=
  real_matrix_condition D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = scaled_observable_preserves_invariant_tensors (aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D s) (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)) g
def PadicComplexRealization (B₀ : DifferentialGeneratingSystem D μ₀) (k : ℕ) (χ : complex_coordinate_condition n ℚ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop :=
  FilteredRationalSection D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ ≤ C * hom_100 a ^ N
def polynomial_family_relation (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop := ∀ B ∈ absolute_value_profile_condition D μ₀, f B ≠ 0
structure LocalGeneratingSystemBounds (B₀ : DifferentialGeneratingSystem D μ₀) (k₀ : ℕ) (χ₀ : complex_coordinate_condition n ℚ) (E : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop extends BoundedCoefficientFamily D μ₀ where
  fr : B₀ ∈ absolute_value_profile_condition D μ₀
  loc : ∃ (Ω : Set (complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ)) (fb : _ → DifferentialGeneratingSystem D μ₀) (w : DifferentialGeneratingSystem D μ₀ → _) (d : DifferentialGeneratingSystem D μ₀ → transform_compatible _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (absolute_value_profile_condition D μ₀) ∧ (∀ B ∈ absolute_value_profile_condition D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = scaled_observable_preserves_invariant_tensors (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, AlgebraicCoordinateData B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : FilteredRationalSection D μ₀ k₀ χ₀ E
  ne : polynomial_family_relation E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∃ s ∈ G D ℝ 2, hom_100 (a * exists_fixed_tripotent_of_idempotent D s) * ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ ^ (N + 1) ≤ C ∧
    hom_100 (a * exists_fixed_tripotent_of_idempotent D s)⁻¹ * ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', IntegralDifferentialBasis D μ₀ μ B → IntegralDifferentialBasis D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ exists_fixed_tripotent_of_idempotent D s *ᵥ μ') → ∃ f, PadicComplexRealization B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), PadicComplexRealization B₀ 0 (χ + m • χ₀) f ∧ PadicComplexRealization B₀ 0 (m • χ₀) f' ∧ polynomial_family_relation f ∧ polynomial_family_relation f'
def CompatibleLieEmbedding (D : ApproximateRootTranslations n) (Γ : Subgroup (matrix_transformation_group n)) (𝒳 : Set (complex_coordinate_condition n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, exists_congruent_lift_of_small_coordinates ℝ γ.1 = exists_fixed_tripotent_of_idempotent D s ∧ ∀ χ ∈ 𝒳, eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ block_mem_lie_algebra_iff s) = 1}
  one_mem' := ⟨0, zero_mem _, matrix_lift_one.trans exp_action_zero.symm, fun _ _ => by simp [eval_product_coeff_relation, block_mem_lie_algebra_iff, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (lift_mul_eq_lift_add _ _).trans (by rw [e, e', value_group_bound_mul u u']), fun χ w => by
    rw [show block_mem_lie_algebra_iff (s + s') = block_mem_lie_algebra_iff s + block_mem_lie_algebra_iff s' from funext fun _ => ofReal_add _ _, dotProduct_add, eval_add_eq_mul, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (lift_mul_inv_and_inv_mul γ.1).2 (by rw [e, parameter_mul_neg u]), fun χ w => by
    rw [show block_mem_lie_algebra_iff (-s) = -block_mem_lie_algebra_iff s from funext fun _ => ofReal_neg _, dotProduct_neg, eval_product_coeff_relation, mul_neg, exp_neg, ← eval_product_coeff_relation, v χ w, inv_one]⟩
theorem product_coefficient_eq_one (m : ℤ) : eval_product_coeff_relation m = 1 := by rw [eval_product_coeff_relation, mul_comm, exp_int_mul_two_pi_mul_I]
theorem continuous_homogeneous_vanishing_bound : Continuous (hom_100 : transform_compatible n ℝ → ℝ) := by unfold hom_100; fun_prop
theorem weierstrass_intercept_identity {R : Type} [RCLike R] : Continuous (exists_fixed_tripotent_of_idempotent D : complex_coordinate_condition n R → _) := by unfold exists_fixed_tripotent_of_idempotent ad; fun_prop
theorem exists_positive_bound_on_ball {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem BoundedCoefficientFamily.exists_kernel_vector_or_bounded_multiplier (c : BoundedCoefficientFamily D μ₀) (A : is_arithmetic_subgroup D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : complex_coordinate_condition n ℤ, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, exists_congruent_lift_of_small_coordinates ℝ γ = exists_fixed_tripotent_of_idempotent D ((M : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (exists_fiber_sum_ge_div Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) := by
    ext; simp [ad, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, ad_mul_ad_eq_zero u u, map_zero])
  let ν : matrix_transformation_group n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, exists_congruent_lift_of_small_coordinates ℝ (ν ^ j) = exists_fixed_tripotent_of_idempotent D ((j : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, matrix_lift_one, Nat.cast_zero, zero_smul, exp_action_zero]
    | succ j ih =>
      rw [pow_succ, lift_mul_eq_lift_add, ih, Nat.cast_succ, add_smul, one_smul, ← value_group_bound_mul (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, exists_fixed_tripotent_of_idempotent])
  exact ⟨_, q.2 ν fun j => h _ (show real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ _) from r j ▸ c.algebraic_adjoin_of_dimension_gap (Submodule.smul_mem _ _ u)), r M⟩
theorem BoundedCoefficientFamily.automorphy_factor_action (c : BoundedCoefficientFamily D μ₀) (A : is_arithmetic_subgroup D μ₀ Γ) {𝒳 : Set (complex_coordinate_condition n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ CompatibleLieEmbedding D Γ 𝒳, ∃ r ∈ G D ℝ 2, exists_congruent_lift_of_small_coordinates ℝ γ.1 = exists_fixed_tripotent_of_idempotent D s * exists_fixed_tripotent_of_idempotent D r ∧ hom_100 (exists_fixed_tripotent_of_idempotent D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.exists_kernel_vector_or_bounded_multiplier A
  obtain ⟨F, fixed_subfield, ρ, e⟩ := SiegelGeometry.scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => BinaryPolynomial_1 D ℚ i j) (fun χ => χ.1 ᵥ* BinaryPolynomial_1 D ℚ) p.2
  obtain ⟨C, -, w⟩ := exists_positive_bound_on_ball (continuous_homogeneous_vanishing_bound.comp ((weierstrass_intercept_identity (D := D)).comp
    ((continuous_const (y := BinaryPolynomial_1 D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : complex_coordinate_condition n ℤ, ‖((M * F : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • BinaryPolynomial_1 D ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t := funext fun i => by
    simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • BinaryPolynomial_1 D ℝ *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := by
    rw [e1, ← base_change_binary_polynomial (R := ℝ)]; exact funext fun i => by simp [cartier_operator_of_perfect_field, show minpoly_eq_of_monic_irreducible ℝ (BinaryPolynomial_1 D ℚ) *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = _ from rational_cast_mul_vec _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (dot_product_singleton_words (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg eval_product_coeff_relation ?_) (product_coefficient_eq_one (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, dot_product_singleton_words _, by rw [g2, value_group_bound_mul u (dot_product_singleton_words _), id, mulVec_sub, (exists_evaluation_multiplier u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, derivation_valuation_bound_mono] : ∀ y, block_mem_lie_algebra_iff ((M : ℝ) • cartier_operator_of_perfect_field y) = (M : ℂ) • derivation_valuation_bound_mono ℂ y), dotProduct_smul, complex_cast_dot_product, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.mul_sum, mul_assoc]

def coordinate_field_condition_matrix {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : DifferentialGeneratingSystem D μ₀) : DifferentialGeneratingSystem D μ₀ := aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ q.out.1)) B
def PositiveTraceInvolution (Λ : Subgroup Γ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ absolute_value_profile_condition D μ₀, f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ γ.1)) B) = f B
def has_normalized_inverse_data (E : DifferentialGeneratingSystem D μ₀ → ℂ) (B : DifferentialGeneratingSystem D μ₀) (p : ℤ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, real_matrix_condition D μ₀ a → ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B)‖ ≤ C * ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B)‖ ^ p
def WeightedIrreducibilityBounds (E : DifferentialGeneratingSystem D μ₀ → ℂ) (B : DifferentialGeneratingSystem D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, real_matrix_condition D μ₀ a → ∀ γ : Γ, (‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B)‖ * ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (a * exists_congruent_lift_of_small_coordinates ℝ γ.1)) B)‖) ^ c ≤ u γ
def combined_directional_data (E : DifferentialGeneratingSystem D μ₀ → ℂ) (B₀ : DifferentialGeneratingSystem D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : complex_coordinate_condition n ℚ) : Submodule ℂ (DifferentialGeneratingSystem D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', FilteredRationalSection D μ₀ k χ' f ∧ characters_agree_on_domain D χ' χ ∧ PositiveTraceInvolution Λ f ∧ has_normalized_inverse_data E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (complex_coordinate_condition n ℚ)}
theorem FilteredRationalSection.exi_104 (h : FilteredRationalSection D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : PositiveTraceInvolution (CompatibleLieEmbedding D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ block_mem_lie_algebra_iff s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [eval_product_coeff_relation, derivation_valuation_bound_mono, dotProduct]
    | add χ χ' _ _ u u' => rw [complex_weight_add, add_dotProduct, eval_add_eq_mul, u, u', one_mul]
  rw [e, complexify_tripotent, h.index _ (complexify_mem_graded v) B m, this, one_mul]
theorem PositiveTraceInvolution.coordinate_field_condition_matrix (A : is_arithmetic_subgroup D μ₀ Γ) (h : PositiveTraceInvolution Λ f) (m : B ∈ absolute_value_profile_condition D μ₀) (γ : Γ) : f (coordinate_field_condition_matrix (γ : Γ ⧸ Λ) B) = f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [ZeroFreePolydisc.coordinate_field_condition_matrix, e, Subgroup.coe_mul, lift_mul_eq_lift_add, matrix_projection_mul, ← paired_matrix_action_mul, h _ l.2 _ (twisted_matrix_mem_profile (A.1 _ γ.2) m)]
variable (K : LocalGeneratingSystemBounds B₀ k₀ χ₀ E)
include K
theorem LocalGeneratingSystemBounds.tendsto_of_flat_valuation_transfer : real_matrix_condition D μ₀ 1 := exp_action_zero (D := D) (R := ℝ) ▸ K.algebraic_adjoin_of_dimension_gap (zero_mem _)
theorem LocalGeneratingSystemBounds.localized_indicator_weight_sub_eq (h : B ∈ absolute_value_profile_condition D μ₀) : ∃ a s g, AlgebraicCoordinateData B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero projection_eq_of_bracket_eq_zero v, e.trans (by rw [transpose_mul_form_eq_form_mul]; exact Matrix.mul_assoc _ g _)⟩
theorem LocalGeneratingSystemBounds.val (h : AlgebraicCoordinateData B₀ B a s g) (q : FilteredRationalSection D μ₀ k χ f) (u : real_matrix_condition D μ₀ b) :
    ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B)‖ = ‖eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, rfl⟩ := h
  obtain ⟨μ, m⟩ := twisted_matrix_mem_profile (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.lifted_basis_action p2 m⟩ g projection_eq_of_bracket_eq_zero
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [integral_bound_aeval_compatibility, paired_matrix_action_mul, ← tripotent_commutes_power_sum u p2, ← paired_matrix_action_mul, paired_matrix_action_mul (exists_nonzero_twisted_power_sum a), ← matrix_projection_mul, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ projection_eq_of_bracket_eq_zero, one_pow, mul_one]
theorem LocalGeneratingSystemBounds.f670928 (m : B ∈ absolute_value_profile_condition D μ₀) (u : real_matrix_condition D μ₀ a) : 0 < ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B)‖ := norm_pos_iff.2 (K.ne _ (twisted_matrix_mem_profile u m))
theorem LocalGeneratingSystemBounds.trdeg_of_independent_coordinate_polynomials (m : B ∈ absolute_value_profile_condition D μ₀) : ∃ a, real_matrix_condition D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, FilteredRationalSection D μ₀ k χ f → ∀ b, real_matrix_condition D μ₀ b →
    ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B)‖ = κ * ‖f (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.localized_indicator_weight_sub_eq m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (exists_exponent_sub_ne_zero _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem LocalGeneratingSystemBounds.mono (h : has_normalized_inverse_data E B₀ p f) (u : p' ≤ p) : has_normalized_inverse_data E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.f670928 K.fr v
  have : ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (one_le_homogeneous_vanishing_bound_1 _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem LocalGeneratingSystemBounds.norm_sq_mul_pow_le_sum_of_squares (h : PadicComplexRealization B₀ k χ f) : ∀ᶠ m : ℕ in atTop, has_normalized_inverse_data E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.f670928 K.fr v
  have := h _ (K.grp _ _ v (K.algebraic_adjoin_of_dimension_gap w)).1
  rw [matrix_projection_mul, ← paired_matrix_action_mul, complexify_tripotent, q.index _ (complexify_mem_graded w) _ (twisted_matrix_mem_profile v K.fr), norm_mul, norm_eval_product_coeff_relation_eq_exp,
    show (derivation_valuation_bound_mono ℂ χ ⬝ᵥ block_mem_lie_algebra_iff s).im = 0 by simp [dotProduct, derivation_valuation_bound_mono, block_mem_lie_algebra_iff]] at this
  have z := one_le_homogeneous_vanishing_bound_1 (a * exists_fixed_tripotent_of_idempotent D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem LocalGeneratingSystemBounds.cont_diff_at_smul_fderiv_apply (A : is_arithmetic_subgroup D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ absolute_value_profile_condition D μ₀, WeightedIrreducibilityBounds E B (CompatibleLieEmbedding D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.automorphy_factor_action A h
  obtain ⟨m, hm⟩ := differential_continuity_condition.ClosedProjectiveEmbedding.exists_summable_inverse_power (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => hom_100 (exists_congruent_lift_of_small_coordinates ℝ γ.1)) 1 1
    (fun γ => one_le_homogeneous_vanishing_bound_1 _) fun γ p => by simpa using abs_entry_le_vanishing_bound (exists_congruent_lift_of_small_coordinates ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.trdeg_of_independent_coordinate_polynomials u
  obtain ⟨κ, h_ne_zero_319, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := CompatibleLieEmbedding D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := r _ (add_mem (neg_mem w) w')
  have cm : exists_fixed_tripotent_of_idempotent D s * exists_congruent_lift_of_small_coordinates ℝ γ.1 = exists_congruent_lift_of_small_coordinates ℝ γ.1 * exists_fixed_tripotent_of_idempotent D s := by
    rw [exists_fixed_tripotent_of_idempotent, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : exists_congruent_lift_of_small_coordinates ℝ (γ * l).1 = (a₁ * a * exists_fixed_tripotent_of_idempotent D s)⁻¹ * (a₁ * (a * exists_congruent_lift_of_small_coordinates ℝ γ.1) * exists_fixed_tripotent_of_idempotent D s') * exists_fixed_tripotent_of_idempotent D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * exists_fixed_tripotent_of_idempotent D s) (exists_congruent_lift_of_small_coordinates ℝ (γ * l).1) (K.grp _ _ v1 (K.algebraic_adjoin_of_dimension_gap w)).1.1.isUnit,
      Subgroup.coe_mul, lift_mul_eq_lift_add, exi_119, ← value_group_bound_mul (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (exists_fixed_tripotent_of_idempotent D s), cm]
    simp only [mul_assoc, ← mul_assoc (exists_fixed_tripotent_of_idempotent D s), parameter_mul_neg w, one_mul]
  have z := fun a : transform_compatible n ℝ => zero_le_one.trans (one_le_homogeneous_vanishing_bound_1 a)
  have e1 := e ▸ (homogeneous_vanishing_bound_mul_1 _ _).trans (mul_le_mul (homogeneous_vanishing_bound_mul_1 _ _) exists_affine_fourth_power_repr (z _) (mul_nonneg (z _) (z _)))
  have local_pair_relation := (z _).trans exists_affine_fourth_power_repr
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (one_le_homogeneous_vanishing_bound_1 _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) local_pair_relation))
theorem LocalGeneratingSystemBounds.automorphic_series_summable (A : is_arithmetic_subgroup D μ₀ Γ) (S : WeightedIrreducibilityBounds E B₀ Λ c) (q : FilteredRationalSection D μ₀ k χ f) (i : PositiveTraceInvolution Λ f) (h : has_normalized_inverse_data E B₀ (2 * c) f) :
    IsForm_1 D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (coordinate_field_condition_matrix q B)) ∧ ∀ B ∈ absolute_value_profile_condition D μ₀, Summable fun q : Γ ⧸ Λ => f (coordinate_field_condition_matrix q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, real_matrix_condition D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ * ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (a * exists_congruent_lift_of_small_coordinates ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have exists_uniform_theta_exponent : ∀ {B a s g} {κ r : ℝ}, AlgebraicCoordinateData B₀ B a s g → ‖eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (coordinate_field_condition_matrix q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v tendsto_inv_pow_at_top_zero w t => by
    rw [coordinate_field_condition_matrix, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have exists_injective_matrix_extension : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ absolute_value_profile_condition D μ₀, ∀ g : transform_compatible _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t (scaled_observable_preserves_invariant_tensors B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [coordinate_field_condition_matrix, integral_bound_aeval_compatibility, q.wt _ (twisted_matrix_mem_profile (o t) m) g d, coordinate_field_condition_matrix])
  have F : FilteredRationalSection D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (coordinate_field_condition_matrix q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [coordinate_field_condition_matrix, paired_matrix_action_mul, ← tripotent_commutes_power_sum (o t) v, ← paired_matrix_action_mul, q.index s v _ (twisted_matrix_mem_profile (o t) m), coordinate_field_condition_matrix]).trans tsum_mul_left⟩
  · have exists_uniform_adjoint_residual_bound : ∀ δ : Γ, ∀ B ∈ absolute_value_profile_condition D μ₀, ∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.coordinate_field_condition_matrix A m, smul_eq_mul, Subgroup.coe_mul, lift_mul_eq_lift_add, matrix_projection_mul, ← paired_matrix_action_mul, coordinate_field_condition_matrix]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (coordinate_field_condition_matrix t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← exists_uniform_adjoint_residual_bound ⟨γ, v⟩ B ⟨μ, m⟩, real_matrix_map_complex]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.trdeg_of_independent_coordinate_polynomials ⟨μ, m⟩
      obtain ⟨κ, h_ne_zero_319, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ h_ne_zero_319.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have map_polynomial_family_comp : BddAbove (range fun γ : Γ => ‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum (a * exists_congruent_lift_of_small_coordinates ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.f670928 K.fr (v' 1)).trans_le (le_ciSup map_polynomial_family_comp 1)))
      rw [← exists_uniform_adjoint_residual_bound δ _ (twisted_matrix_mem_profile v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup map_polynomial_family_comp (δ * t.out)
      rw [Subgroup.coe_mul, lift_mul_eq_lift_add, ← mul_assoc] at this
      rw [coordinate_field_condition_matrix, paired_matrix_action_mul (exists_nonzero_twisted_power_sum a), ← matrix_projection_mul, paired_matrix_action_mul, ← matrix_projection_mul]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.localized_indicator_weight_sub_eq m
      exact (exists_injective_matrix_extension _ _).of_norm_bounded (exists_uniform_theta_exponent P le_rfl (K.f670928 K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, prepend_two_weights, mp, l, l'⟩ := K.loc
  have ana_103 : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : complex_coordinate_condition n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (exists_positive_bound_on_ball (φ := fun p : complex_coordinate_condition n ℂ × ℂ => ‖eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold eval_product_coeff_relation dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, evr_100⟩ := b χ k
    obtain ⟨infinite_place_bounds_1, h_ne_zero_319, blm_100⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (prepend_two_weights y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine Sym_100.AnalyticDerivatives_1.analytic_at_tsum_of_summable_bound (fun t => ((q.holo.comp (fun y _ => ((analytic_at_const_mul_vec _ _).comp (prepend_two_weights y)).analyticWithinAt) fun y v =>
      twisted_matrix_mem_profile (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (exists_injective_matrix_extension κ (‖E (fb x)‖ / 2 / infinite_place_bounds_1))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => exists_uniform_theta_exponent P (evr_100 _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.tendsto_of_flat_valuation_transfer
    rw [twisted_power_sum_one, one_action_eq, mul_one] at this
    exact (div_le_iff₀' h_ne_zero_319).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (blm_100 _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (coordinate_field_condition_matrix t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, -⟩ := l B m
    exact (((ana_103 _ exi_119).comp l1).div (exists_square_decomposition_of_quartic.pow k) (pow_ne_zero _ exists_affine_fourth_power_repr)).analyticWithinAt
  · obtain ⟨-, -, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ exists_affine_fourth_power_repr) (by rw [← wt _ (mp exi_119) _ exists_affine_fourth_power_repr, ← count_le_succ_height_mul_pi])
theorem LocalGeneratingSystemBounds.exists_etale_chart_auxiliary (A : is_arithmetic_subgroup D μ₀ Γ) (S : WeightedIrreducibilityBounds E B₀ Λ c) (h : f ∈ combined_directional_data E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ automorphic_subspace D μ₀ Γ k χ, ∀ B ∈ absolute_value_profile_condition D μ₀, HasSum (fun q : Γ ⧸ Λ => f (coordinate_field_condition_matrix q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.automorphic_series_summable A S q i b).1, a⟩, fun B m => ((K.automorphic_series_summable A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem LocalGeneratingSystemBounds.mul_mem_add_grading (h : f ∈ combined_directional_data E B₀ Λ p k χ) (h' : f' ∈ combined_directional_data E B₀ Λ p' k' χ') : f * f' ∈ combined_directional_data E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.f670928 K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem LocalGeneratingSystemBounds.growth_subalgebra_mono (h : f ∈ combined_directional_data E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ combined_directional_data E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem LocalGeneratingSystemBounds.arithmetic_action_one : 1 ∈ combined_directional_data E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem LocalGeneratingSystemBounds.directional_data_pow (h : f ∈ combined_directional_data E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ combined_directional_data E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.arithmetic_action_one
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.mul_mem_add_grading ih h
theorem LocalGeneratingSystemBounds.eventually_mem_directional_data (h : PadicComplexRealization B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : characters_agree_on_domain D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ combined_directional_data E B₀ (CompatibleLieEmbedding D Γ 𝒳) (-m) k χ' := (K.norm_sq_mul_pow_le_sum_of_squares h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.exi_104 u, w⟩
theorem LocalGeneratingSystemBounds.pow_mul_pow_mem (u : χ₀ ∈ 𝒳) (h : f ∈ combined_directional_data E B₀ (CompatibleLieEmbedding D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ combined_directional_data E B₀ (CompatibleLieEmbedding D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.growth_subalgebra_mono (K.directional_data_pow (K.mul_mem_add_grading h (K.directional_data_pow (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.exi_104 (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem LocalGeneratingSystemBounds.backward_orbit_subspace (h : f ∈ combined_directional_data E B₀ Λ p k χ) (m : B ∈ absolute_value_profile_condition D μ₀) : PositiveTraceInvolution Λ f ∧ has_normalized_inverse_data E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.trdeg_of_independent_coordinate_polynomials m
    obtain ⟨κ, h_ne_zero_319, t1⟩ := t k ψ
    obtain ⟨κ', h_mem_1338, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) h_ne_zero_319.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : is_arithmetic_subgroup D μ₀ Γ)
include A
omit K in
theorem exists_transported_lift (y : IntegralDifferentialBasis D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', IntegralDifferentialBasis D μ₀ μ' (coordinate_field_condition_matrix q B) ∧ μ = exists_congruent_lift_of_small_coordinates ℂ q.out.1 *ᵥ μ' ∧ μ' = exists_congruent_lift_of_small_coordinates ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := lifted_field_basis_transform (a := exists_congruent_lift_of_small_coordinates ℝ q.out.1) (A.1 _ q.out.2) y
  rw [real_matrix_map_complex] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (lift_mul_inv_and_inv_mul _).2, one_mulVec]⟩
theorem LocalGeneratingSystemBounds.ofl_100 {W} (h : SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W) (e : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W) :
    SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W := by
  refine differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.2 ⟨(differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, blm_100, def_100⟩ := (differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace blm_100 := mt (q μ B y).2 blm_100
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero blm_100
  obtain ⟨c, S⟩ := K.cont_diff_at_smul_fderiv_apply A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.eventually_mem_directional_data (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨rational_section_of_holomorphic (p χ v).1, (p χ v).1.scaled_span_pow_mul_mem μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.pow_mul_pow_mem (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.exists_etale_chart_auxiliary A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := eq_zero_of_power_sums_eq_of_norm_gt (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.backward_orbit_subspace (G 0) K.fr).1.coordinate_field_condition_matrix A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, matrix_lift_one, twisted_power_sum_one, one_action_eq, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero blm_100 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.filtered_piece_le_homogeneous_image (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := exists_transported_lift A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (def_100 _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [ad_zero_2, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem LocalGeneratingSystemBounds.map_coefficients_of_algebra_compatibility : ∃ 𝒳 : Set (complex_coordinate_condition n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', IntegralDifferentialBasis D μ₀ μ B → IntegralDifferentialBasis D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ combined_directional_data E B₀ (CompatibleLieEmbedding D Γ 𝒳) p 0 χ ∧ R ∈ combined_directional_data E B₀ (CompatibleLieEmbedding D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ polynomial_family_relation R := by
  obtain ⟨M, M0, exists_kernel_vector_or_bounded_multiplier⟩ := K.exists_kernel_vector_or_bounded_multiplier A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, h_loc_14093, h_loc_9111⟩ : ∃ π : transform_compatible n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ exists_fixed_tripotent_of_idempotent D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.eventually_mem_directional_data (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.growth_subalgebra_mono (K.arithmetic_action_one (Λ := CompatibleLieEmbedding D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, eval_product_coeff_relation (derivation_valuation_bound_mono ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : minpoly_eq_of_monic_irreducible ℂ π *ᵥ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)) := mem_rat_span_iff_forall_linear.2 fun φ => map_sum_mul_of_mem_subfield φ π s ▸ h_loc_14093 _
    have e : block_mem_lie_algebra_iff ((M : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) + minpoly_eq_of_monic_irreducible ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have FreeGradedGenerators : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, ← this, derivation_valuation_bound_mono, dotProduct, mulVec, minpoly_eq_of_monic_irreducible, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, FreeGradedGenerators]
    have m : block_mem_lie_algebra_iff ((M : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (mem_invariant_space_of_span u')
    obtain ⟨γ, g1, g2⟩ := exists_kernel_vector_or_bounded_multiplier z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (mem_weight_space_iff.1 m) i
      rw [← map_weight_matrix ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (complexify_mul_vec_1 _ _).symm] at this
      exact this.trans (by simp [block_mem_lie_algebra_iff]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (real_matrix_map_complex γ).symm, g2, complexify_tripotent, ← exists_fixed_tripotent_of_idempotent, value_group_bound_mul m (mem_invariant_space_of_span u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, power_growth_estimate_of_le_pow⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.eventually_mem_directional_data (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, h_loc_9111 x v, sub_self, smul_zero]; rfl).and (K.eventually_mem_directional_data f2 c0 fun _ _ => rfl)).exists
  have z := lifted_field_basis_pullback (tripotent_map_is_lie_automorphism u) (tripotent_map_det_ne_zero u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have tez_100 := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have twm_100 := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at tez_100 twm_100
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), power_growth_estimate_of_le_pow⟩
  rw [tez_100, twm_100, complex_weight_add, add_dotProduct, eval_add_eq_mul] at c
  refine mul_right_cancel₀ (mul_ne_zero (exists_exponent_sub_ne_zero (derivation_valuation_bound_mono ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (power_growth_estimate_of_le_pow B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem LocalGeneratingSystemBounds.top (m : B ∈ absolute_value_profile_condition D μ₀) (S : WeightedIrreducibilityBounds E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (coordinate_field_condition_matrix q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (coordinate_field_condition_matrix q B)‖ ≤ ‖E (coordinate_field_condition_matrix q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.f670928 m K.tendsto_of_flat_valuation_transfer
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (coordinate_field_condition_matrix q B)‖}.Finite := fun r tendsto_inv_pow_at_top_zero =>
    (finite_superlevel_of_summable hu (r := (‖E (aeval_preserves_congruence (exists_nonzero_twisted_power_sum 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.tendsto_of_flat_valuation_transfer q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (coordinate_field_condition_matrix q B)‖) (f ‖E (coordinate_field_condition_matrix ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.f670928 m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (coordinate_field_condition_matrix _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (definable_formula_exists_arrays t) fun v => v.trans bracket_quadratic_form_le⟩
omit K in
theorem exists_inequivalent_translated_bases (y : IntegralDifferentialBasis D μ₀ μ B) (y' : IntegralDifferentialBasis D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', IntegralDifferentialBasis D μ₀ ν (coordinate_field_condition_matrix q B) ∧ IntegralDifferentialBasis D μ₀ ν' (coordinate_field_condition_matrix q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := exists_transported_lift A y q
  obtain ⟨ν', v', -, e'⟩ := exists_transported_lift A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := tripotent_commutes_power_sum (a := exists_congruent_lift_of_small_coordinates ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (mem_invariant_space_of_span u)
  rw [real_matrix_map_complex, exists_fixed_tripotent_of_idempotent] at this
  show μ = (exists_congruent_lift_of_small_coordinates ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [lift_mul_eq_lift_add, lift_mul_eq_lift_add, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem LocalGeneratingSystemBounds.witt_filtration_finset_prod {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → DifferentialGeneratingSystem D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ combined_directional_data E B₀ Λ p 0 χ ∧ R ∈ combined_directional_data E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ polynomial_family_relation R) : ∃ p χ h R, h ∈ combined_directional_data E B₀ Λ p 0 χ ∧ R ∈ combined_directional_data E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ polynomial_family_relation R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.arithmetic_action_one, K.arithmetic_action_one, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', h_loc_21736, h_loc_1158, h2', h_loc_24669, h_loc_2373⟩ := h i
    have a := And.intro (K.mul_mem_add_grading h1 h_loc_21736) (K.mul_mem_add_grading r1 h_loc_1158)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ h_loc_24669, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (h_loc_2373 B m)⟩
theorem LocalGeneratingSystemBounds.exists_separating_automorphic_form (y : IntegralDifferentialBasis D μ₀ μ B) (y' : IntegralDifferentialBasis D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ automorphic_subspace D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, deformed_anticommutator, kl⟩ := K.map_coefficients_of_algebra_compatibility A
  obtain ⟨c, S⟩ := K.cont_diff_at_smul_fderiv_apply A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ CompatibleLieEmbedding D Γ 𝒳, real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ absolute_value_profile_condition D μ₀, ∀ q : Γ ⧸ CompatibleLieEmbedding D Γ 𝒳, E (coordinate_field_condition_matrix q B) ≠ 0 := fun B m q => K.ne _ (twisted_matrix_mem_profile (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.witt_filtration_finset_prod (β := fun q => coordinate_field_condition_matrix q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := exists_inequivalent_translated_bases A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.backward_orbit_subspace (K.growth_subalgebra_mono r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.backward_orbit_subspace (K.growth_subalgebra_mono h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ((auxiliary_height_estimate (x := fun t => R (coordinate_field_condition_matrix t B)) (x' := R (coordinate_field_condition_matrix q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (twisted_matrix_mem_profile (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.exists_etale_chart_auxiliary A (S _ K.fr) (K.pow_mul_pow_mem (m := P + r) deformed_anticommutator r1 (by omega) j)
  choose Ψ evr_100 blm_100 using fun j => K.exists_etale_chart_auxiliary A (S _ K.fr) (K.pow_mul_pow_mem (m := P + r) deformed_anticommutator h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 blm_100
  obtain ⟨j, w⟩ := power_sum_comparison (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => blm_100 j B ⟨_, y⟩) (fun j => blm_100 j B' ⟨_, y'⟩) add_le_mul_add_div
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (evr_100 j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem automorphic_mul_mem (h : f ∈ automorphic_subspace D μ₀ Γ k χ) (h' : f' ∈ automorphic_subspace D μ₀ Γ k' χ') : f * f' ∈ automorphic_subspace D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (rational_section_of_holomorphic (holomorphic_of_is_form q)).mul (rational_section_of_holomorphic (holomorphic_of_is_form q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem LocalGeneratingSystemBounds.closed_or_finite_span_obstruction : (∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W ↔ SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W ∧ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W) ∧
    ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ T ⊆ prime_quotient_substitution_relations D μ₀, T.Finite → μ ∉ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) T → ∃ F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.exists_bounded_galois_extension A h⟩, fun h => K.ofl_100 A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨holomorphic_of_is_form (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ automorphic_subspace D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (FilteredRationalSection.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (FilteredRationalSection.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', evr_100, blm_100, def_100⟩ := K.exists_separating_automorphic_form A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, automorphic_mul_mem a1 evr_100, mul_ne_zero a2 blm_100, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ def_100, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.filtered_piece_le_homogeneous_image a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end ArithmeticMatrix.ZeroFreePolydisc
