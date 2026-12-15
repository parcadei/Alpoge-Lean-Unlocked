import P.WeightedIrreducibilityBounds_M73504
import P.BracketQuadraticFormLe_M42150
import P.ValuationExtensionCondition_M48103

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ZeroFreePolydisc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Set Filter Topology
open is_admissible_matrix (eval_product_coeff_relation exists_nonzero_twisted_power_sum)
section
variable {ι κ κ' h_arg_14523 : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def ReducedPeriodMatrixBounds (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def complex_ideal_zero_locus (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem algebraic_relation_of_cofinite_specializations (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem pointwise_sum_mem {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem ReducedPeriodMatrixBounds.c (A : Matrix κ κ' ℂ) : ReducedPeriodMatrixBounds 𝓡 fun _ => A := fun _ _ => algebraic_relation_of_cofinite_specializations _
theorem complex_ideal_zero_locus.c (A : κ → ℂ) : complex_ideal_zero_locus 𝓡 fun _ => A := fun _ => algebraic_relation_of_cofinite_specializations _
theorem ReducedPeriodMatrixBounds.trdeg_of_independent_coordinate_polynomials (h : ReducedPeriodMatrixBounds 𝓡 M) : ReducedPeriodMatrixBounds 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem ReducedPeriodMatrixBounds.add (h : ReducedPeriodMatrixBounds 𝓡 M) (h' : ReducedPeriodMatrixBounds 𝓡 M') : ReducedPeriodMatrixBounds 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem ReducedPeriodMatrixBounds.cont_diff_at_smul_fderiv_apply (h : ReducedPeriodMatrixBounds 𝓡 M) (c : ℂ) : ReducedPeriodMatrixBounds 𝓡 fun x => c • M x := fun i j => mul_mem (algebraic_relation_of_cofinite_specializations c) (h i j)
theorem complex_ideal_zero_locus.add (h : complex_ideal_zero_locus 𝓡 v) (h' : complex_ideal_zero_locus 𝓡 v') : complex_ideal_zero_locus 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem complex_ideal_zero_locus.fg_adjoin_and_is_transcendence_basis (h : complex_ideal_zero_locus 𝓡 v) (h' : complex_ideal_zero_locus 𝓡 v') : complex_ideal_zero_locus 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem complex_ideal_zero_locus.cont_diff_at_smul_fderiv_apply (h : complex_ideal_zero_locus 𝓡 v) (c : ℂ) : complex_ideal_zero_locus 𝓡 fun x => c • v x := fun i => mul_mem (algebraic_relation_of_cofinite_specializations c) (h i)
theorem complex_ideal_zero_locus.ad {n : ℕ} (L : IntegralLieBracket n) {v : ι → complex_coordinate_condition n ℂ} (h : complex_ideal_zero_locus 𝓡 v) : ReducedPeriodMatrixBounds 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [finite_scale_index.ad, Matrix.sum_apply]; exact pointwise_sum_mem fun l => mul_mem (h l) (algebraic_relation_of_cofinite_specializations _)
variable [Fintype κ']
theorem ReducedPeriodMatrixBounds.mul {N : ι → Matrix κ' h_arg_14523 ℂ} (h : ReducedPeriodMatrixBounds 𝓡 M) (h' : ReducedPeriodMatrixBounds 𝓡 N) : ReducedPeriodMatrixBounds 𝓡 fun x => M x * N x := fun i j => pointwise_sum_mem fun l => mul_mem (h i l) (h' l j)
theorem ReducedPeriodMatrixBounds.aeval_preserves_congruence {u : ι → κ' → ℂ} (h : ReducedPeriodMatrixBounds 𝓡 M) (h' : complex_ideal_zero_locus 𝓡 u) : complex_ideal_zero_locus 𝓡 fun x => M x *ᵥ u x := fun i => pointwise_sum_mem fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem ReducedPeriodMatrixBounds.det (h : ReducedPeriodMatrixBounds 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact pointwise_sum_mem fun σ => mul_mem (algebraic_relation_of_cofinite_specializations _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem ReducedPeriodMatrixBounds.exi_104 (h : ReducedPeriodMatrixBounds 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : ReducedPeriodMatrixBounds 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : ReducedPeriodMatrixBounds 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [algebraic_relation_of_cofinite_specializations _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def ana_103 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def function_subring_on (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem signed_cone_action_of_subset {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ function_subring_on S t :=
  ⟨C, k, p, h⟩
theorem mem_function_subring_of_norm_le {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ function_subring_on S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ function_subring_on S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem polynomial_norm_growth_mem_subring {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : complex_ideal_zero_locus (function_subring_on S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ function_subring_on S t := by
  push_cast
  refine mul_mem (algebraic_relation_of_cofinite_specializations _) (pow_mem (add_mem (algebraic_relation_of_cofinite_specializations _) (mem_function_subring_of_norm_le (pointwise_sum_mem (s := Finset.univ) fun i => mem_function_subring_of_norm_le (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' x y s : complex_coordinate_condition n ℂ} {J : complex_coordinate_condition n ℝ} {a b : transform_compatible n ℝ} {B B' B₁ : DifferentialGeneratingSystem D μ₀} {χ : complex_coordinate_condition n ℚ}
  {A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ}
theorem factorial_mem_prime_of_log_norm_bound {m : ℕ} {N : transform_compatible n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem frobenius_eq_pow_of_root_of_unity (h : IntegralDifferentialBasis D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem adjoint_intertwining_criterion (uniform_submodule_bounds : intermediate_valuation_condition_2) (h : μ ∈ prime_quotient_substitution_relations D μ₀) : prime_quotient_substitution_relations D μ = prime_quotient_substitution_relations D μ₀ ∧ mollify_support_and_fderiv D μ = mollify_support_and_fderiv D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ prime_quotient_substitution_relations D μ₀ → mollify_support_and_fderiv D μ₀ ≤ mollify_support_and_fderiv D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := uniform_submodule_bounds n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (frobenius_eq_pow_of_root_of_unity (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : prime_quotient_substitution_relations D μ = prime_quotient_substitution_relations D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem complex_of_rooted_direction_system (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : zilber_pink_height_bound_13) (h : μ₀ ∈ homogeneous_system_of_integral_extension D) : BoundedCoefficientFamily D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := uniform_submodule_bounds n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => factorial_mem_prime_of_log_norm_bound (x := fun i => B' i j) (frobenius_eq_pow_of_root_of_unity u) (by rw [u.2.2, rank_transpose, ← (adjoint_intertwining_criterion uniform_submodule_bounds u.1).2, mollify_support_and_fderiv])
    (funext fun i => congrFun₂ (frobenius_eq_pow_of_root_of_unity u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem exists_fixed_parametrization (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : zilber_pink_height_bound_13) : finite_matrix_condition_45 := fun _ _ _ h _ W A => (complex_of_rooted_direction_system uniform_submodule_bounds aut h).exists_fixed_parametrization A W
theorem ad_cube_apply_eq_ad_apply (h : PrincipalPartBasis D J) (x) : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x := by
  rw [← exists_approx_of_decomposition_invariant (D := D) x]
  simp only [mulVec_add, ad_translation_complexification h (local_matrix_mul_vec_mem x), (theta_relation_ad_decomposition h (supported_monomial_degree_bound x)).1.2, ad_translation_on_second_grade h (dot_product_singleton_words x), mulVec_neg, neg_neg]
theorem RootEnumerationCertificate (h : PrincipalPartBasis D J) (u : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -x) (v : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [exists_section_derivative_matrix, u, v, ad_neg_2, neg_mulVec, mulVec_neg]; module
  have := ad_cube_apply_eq_ad_apply h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem translation_matrix_mul_coordinates (h : PrincipalPartBasis D J) (u : s ∈ G D ℂ 2) : exists_fixed_tripotent_of_idempotent D s *ᵥ complex_coordinates_of_translations D J = complex_coordinates_of_translations D J + s := by rw [exists_fixed_tripotent_of_idempotent, add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap, ad_translation_on_second_grade h u, neg_neg]
theorem exists_hermitian_quadratic_potential {χ : complex_coordinate_condition n ℝ} (P : GeneratedDegreeBound D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, ScaledAdjointWitness D J x → c * ‖x‖ ^ 2 ≤ -transform_lift_condition_1 D χ x := by
  refine (((isCompact_sphere (0 : complex_coordinate_condition n ℂ) 1).inter_right (t := {x | ScaledAdjointWitness D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -transform_lift_condition_1 D χ x) (Continuous.continuousOn (by
      unfold transform_lift_condition_1 ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.exi_106 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, transform_lift_condition_1]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [transform_smul_eq_norm_sq_mul, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure Dua_101 (J : complex_coordinate_condition n ℝ) (A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (B₁ : DifferentialGeneratingSystem D μ₀) : Prop extends BoundedCoefficientFamily D μ₀ where
  pu : PrincipalPartBasis D J
  fr : IntegralDifferentialBasis D μ₀ (complex_coordinates_of_translations D J) B₁
  hA : ∀ c, ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  lie_bracket_intertwining : ∀ x, ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ absolute_value_profile_condition D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∃ J' ∈ val_166 D J, local_matrix_subgroup D ℂ *ᵥ μ = complex_coordinates_of_translations D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖exists_nonzero_twisted_power_sum a *ᵥ complex_coordinates_of_translations D J‖) ^ N
def bounded_weighted_family_estimate (J : complex_coordinate_condition n ℝ) (A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (B : DifferentialGeneratingSystem D μ₀) : complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ complex_coordinates_of_translations D J
def differential_system_pairing (A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (B : DifferentialGeneratingSystem D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : complex_coordinate_condition n ℝ) (A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (χ : complex_coordinate_condition n ℚ) (B : DifferentialGeneratingSystem D μ₀) : ℂ := eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ BinaryPolynomial_1 D ℂ *ᵥ A *ᵥ bounded_weighted_family_estimate J A B)
theorem transpose_transformed_basis (h : transform_compatible n ℂ) : (of (aeval_preserves_congruence h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem transpose_transformed_matrix (g) : (of (scaled_observable_preserves_invariant_tensors B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem weighted_family_zero_locus {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → DifferentialGeneratingSystem D μ₀} (h : ReducedPeriodMatrixBounds 𝓡 fun x => of (β x)) (d : (fun x => differential_system_pairing A (β x)) ∈ 𝓡) :
    complex_ideal_zero_locus 𝓡 fun x => bounded_weighted_family_estimate J A (β x) := ((h.trdeg_of_independent_coordinate_polynomials.mul (.c A)).exi_104 d).aeval_preserves_congruence (h.trdeg_of_independent_coordinate_polynomials.aeval_preserves_congruence (.c _))
variable (K : Dua_101 J A B₁)
include K
theorem Dua_101.estimate_eq_iff (m : B ∈ absolute_value_profile_condition D μ₀) {c} : bounded_weighted_family_estimate J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ complex_coordinates_of_translations D J :=
  ⟨fun e => by rw [← e, bounded_weighted_family_estimate, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [bounded_weighted_family_estimate, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem Dua_101.gro_100 (u : s ∈ G D ℂ 2) : exists_fixed_tripotent_of_idempotent D s * A = A := matrix_ext_of_eval_eq fun c => by
  rw [← mulVec_mulVec, exists_fixed_tripotent_of_idempotent, add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap, negative_eigenvector_commutes_degree_two K.pu (K.hA c) u, neg_zero, add_zero]
theorem Dua_101.weighted_estimate_invariant (m : B ∈ absolute_value_profile_condition D μ₀) {g} (d : g.det ≠ 0) : bounded_weighted_family_estimate J A (scaled_observable_preserves_invariant_tensors B g) = bounded_weighted_family_estimate J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.estimate_eq_iff ⟨μ, lifted_basis_change d u⟩, transpose_transformed_matrix, ← mulVec_mulVec, ← mulVec_mulVec, (K.estimate_eq_iff ⟨μ, u⟩).1 rfl]
theorem Dua_101.weighted_estimate_affine_action (m : B ∈ absolute_value_profile_condition D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ bounded_weighted_family_estimate J A (aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D s) B) = A *ᵥ bounded_weighted_family_estimate J A B + s := by
  obtain ⟨σ, rfl⟩ := K.lie_bracket_intertwining s (ad_translation_on_second_grade K.pu u)
  rw [← mulVec_add, (K.estimate_eq_iff (m.elim fun _ v => ⟨_, K.lifted_basis_action u v⟩) (c := bounded_weighted_family_estimate J A B + σ)).2]
  rw [transpose_transformed_basis, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.gro_100 u, translation_matrix_mul_coordinates K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.estimate_eq_iff m).1 rfl]
theorem Dua_101.ana_103 (m : B ∈ absolute_value_profile_condition D μ₀) : differential_system_pairing A ∈ ana_103 B ∧ complex_ideal_zero_locus (ana_103 B) (bounded_weighted_family_estimate J A) :=
  have h : ReducedPeriodMatrixBounds (ZeroFreePolydisc.ana_103 B) fun x => of x := analytic_at_matrix_transform B
  have d : differential_system_pairing A ∈ ZeroFreePolydisc.ana_103 B := AnalyticAt.inv (h.trdeg_of_independent_coordinate_polynomials.mul (.c A)).det (K.tr B m)
  ⟨d, weighted_family_zero_locus h d⟩
theorem Dua_101.pairing_is_filtered_rational_section : FilteredRationalSection D μ₀ 1 0 (differential_system_pairing A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.ana_103 m).1, fun B _ g d => by
  rw [differential_system_pairing, transpose_transformed_matrix, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, differential_system_pairing], fun s u B _ => by
  rw [differential_system_pairing, transpose_transformed_basis, Matrix.mul_assoc, K.gro_100 u, differential_system_pairing]; simp [eval_product_coeff_relation, derivation_valuation_bound_mono, dotProduct]⟩
theorem Dua_101.filtered_section_weight_zero (χ) : FilteredRationalSection D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ ZeroFreePolydisc.ana_103 _ from
  pointwise_sum_mem fun i => mul_mem (algebraic_relation_of_cofinite_specializations _) ((ReducedPeriodMatrixBounds.c _).aeval_preserves_congruence ((ReducedPeriodMatrixBounds.c A).aeval_preserves_congruence (K.ana_103 m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.weighted_estimate_invariant m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.weighted_estimate_affine_action m u, mulVec_add, (exists_evaluation_multiplier u).2.2, dotProduct_add, eval_add_eq_mul, mul_comm, ex]⟩
theorem Dua_101.weighted_projectors_mul_inverse (u : real_matrix_condition D μ₀ a) : InvariantTensorStabilizer D a := ⟨u.2.1, fun _ => matrix_fixes_group_element u, by
  obtain ⟨J', -, e⟩ := K.pt _ (mul_vec_mem_substitution_relations_1 u K.fr.1)
  have := congrArg star e
  rw [← complexification_eq_complex_spaces.1, star_real_matrix_mul_vec, star_real_matrix_mul_vec, translation_coordinate_neg_formula, translation_coordinate_neg_formula, complexification_eq_complex_spaces.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem Dua_101.exists_coordinate_slice_degree_lt_three (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x - ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.lie_bracket_intertwining ((2 : ℂ)⁻¹ • (ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x - ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, ad_cube_apply_eq_ad_apply K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem Dua_101.pairing_bound_of_geometric_decay (cone : analytic_on_complex_ball.smooth_continuity_condition_2) : ∃ C : ℝ, ∀ a b, real_matrix_condition D μ₀ a → real_matrix_condition D μ₀ b → a * b = 1 → ∃ J' η, PrincipalPartBasis D J' ∧
    local_matrix_subgroup D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ complex_coordinates_of_translations D J = complex_coordinates_of_translations D J' ∧ ‖differential_system_pairing A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖differential_system_pairing A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖⁻¹ ^ 2 ∧ ScaledAdjointWitness D J η ∧
    (∀ χ, GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (-χ)) → ‖ex J A χ (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖ ≤ Real.exp (transform_lift_condition_1 D (derivation_valuation_bound_mono ℝ (-χ)) η)) ∧
    ad D.L ℂ (complex_coordinates_of_translations D J') *ᵥ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum a *ᵥ derivation_valuation_bound_mono ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := evaluated_matrix_inverse K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (mul_vec_mem_substitution_relations_1 u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.weighted_projectors_mul_inverse u) (K.weighted_projectors_mul_inverse v) e p q
  have curve_point_vanishing_of_fiber_hypotheses := bordered_matrix_identity K.pu (K.weighted_projectors_mul_inverse v)
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := pow_dvd_of_mem_sup_span K.pu (K.weighted_projectors_mul_inverse u) (K.weighted_projectors_mul_inverse v) e (η := -(A *ᵥ bounded_weighted_family_estimate J A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.exists_coordinate_slice_degree_lt_three (exists_nonzero_twisted_power_sum b *ᵥ (complex_coordinates_of_translations D J + -(A *ᵥ bounded_weighted_family_estimate J A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁))))
    rw [mulVec_mulVec _ _ (exists_nonzero_twisted_power_sum b), ← transpose_transformed_basis, mulVec_add (of _)ᵀ, mulVec_neg, (K.estimate_eq_iff (twisted_matrix_mem_profile v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖differential_system_pairing A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖⁻¹ = ‖(1 + ad_eigenvector_blocks D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ * ‖(1 + bracket_quadratic_form_le D J * (exists_nonzero_twisted_power_sum b - 1)).det‖ := by
    rw [differential_system_pairing, norm_inv, inv_inv, ← norm_mul, ← invariant_tensor_determinant_identity K.pu (K.weighted_projectors_mul_inverse v), show ad_eigenvector_blocks D J + bracket_quadratic_form_le D J + BinaryPolynomial_1 D ℂ = A * (of B₁)ᵀ from matrix_ext_of_eval_eq fun x => by
      rw [← mulVec_mulVec, K.exists_coordinate_slice_degree_lt_three]
      conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x]
      simp only [ad_eigenvector_blocks, bracket_quadratic_form_le, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (theta_relation_ad_decomposition K.pu (supported_monomial_degree_bound x)).1.2,
        ad_translation_on_second_grade K.pu (dot_product_singleton_words x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, transpose_transformed_basis, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from matrix_ext_of_eval_eq fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, val_166.integral_factor_of_commuting_transform p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 curve_point_vanishing_of_fiber_hypotheses), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ lift_compatibility_of_intertwining⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) curve_point_vanishing_of_fiber_hypotheses) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show block_mem_lie_algebra_iff (derivation_valuation_bound_mono ℝ (-χ)) = -derivation_valuation_bound_mono ℂ χ from funext fun i => by simp [block_mem_lie_algebra_iff, derivation_valuation_bound_mono], mulVec_neg _ (BinaryPolynomial_1 D ℂ), neg_dotProduct_neg] at this
    rw [ex, norm_eval_product_coeff_relation_eq_exp, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem Dua_101.differential_span_weight_zero (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (P : GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (-χ))) : PadicComplexRealization B₁ 0 χ (ex J A χ) := ⟨K.filtered_section_weight_zero χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.pairing_bound_of_geometric_decay cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem Dua_101.weighted_matrix_product_apply (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (i) : PadicComplexRealization B₁ 0 0 fun B => ((1 - BinaryPolynomial_1 D ℂ) *ᵥ A *ᵥ bounded_weighted_family_estimate J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((ReducedPeriodMatrixBounds.c _).aeval_preserves_congruence ((ReducedPeriodMatrixBounds.c A).aeval_preserves_congruence (K.ana_103 m).2) i), fun B m g d => by
    rw [K.weighted_estimate_invariant m d, pow_zero, mul_one], fun s u B m => by
    rw [K.weighted_estimate_affine_action m u, mulVec_add, sub_mulVec _ _ s, (exists_evaluation_multiplier u).2.2]; simp [eval_product_coeff_relation, derivation_valuation_bound_mono, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.pairing_bound_of_geometric_decay cone
  obtain ⟨C, N, -, q⟩ := (ReducedPeriodMatrixBounds.c (1 - BinaryPolynomial_1 D ℂ)).aeval_preserves_congruence ((ReducedPeriodMatrixBounds.c A).aeval_preserves_congruence (weighted_family_zero_locus (J := J) (A := A) (𝓡 := function_subring_on {a | real_matrix_condition D μ₀ a} hom_100) (β := fun a => aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₁)
    (ReducedPeriodMatrixBounds.mul (ReducedPeriodMatrixBounds.trdeg_of_independent_coordinate_polynomials (M := exists_nonzero_twisted_power_sum) fun i j => signed_cone_action_of_subset 1 1 zero_le_one fun a _ => by simpa [exists_nonzero_twisted_power_sum] using .inr (abs_entry_le_vanishing_bound a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (one_le_homogeneous_vanishing_bound_1 a) ▸ q a v⟩
theorem Dua_101.exists_approx_of_decomposition_invariant (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (P : GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∃ s ∈ G D ℝ 2,
    hom_100 (a * exists_fixed_tripotent_of_idempotent D s) * ‖(differential_system_pairing A * ex J A χ) (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₁)‖ ^ (N + 1) ≤ C ∧ hom_100 (a * exists_fixed_tripotent_of_idempotent D s)⁻¹ * ‖(differential_system_pairing A * ex J A χ) (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.pairing_bound_of_geometric_decay cone
  obtain ⟨κ, h_ne_zero_319, q⟩ := exists_hermitian_quadratic_potential P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation polynomial_reduction_of_finite_count using fun b (v : real_matrix_condition D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : transform_compatible n ℝ → ℝ, ∀ a, ‖(differential_system_pairing A * ex J A χ) (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, real_matrix_condition D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖differential_system_pairing A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (twisted_matrix_mem_profile v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖ := norm_pos_iff.2 (exists_exponent_sub_ne_zero _)
    have x1 := valuation_extension_of_approximation b v χ P
    have deformed_anticommutator := x1.trans (Real.exp_le_one_iff.2 ((curve_point_bound_of_auxiliary_bounds b v).le P))
    have cubic_parameter_bound := curve_point_vanishing_of_fiber_hypotheses b v
    have delta_le_initial_mul_pow_two := (le_inv_mul_iff₀ h_ne_zero_319).2 ((q _ (curve_point_bound_of_auxiliary_bounds b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le cubic_parameter_bound).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ cubic_parameter_bound x0.le deformed_anticommutator, (integer_ring_criterion_of_saturation b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le deformed_anticommutator))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖differential_system_pairing A (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖ * ‖ex J A χ (aeval_preserves_congruence (exists_nonzero_twisted_power_sum b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : complex_ideal_zero_locus (function_subring_on {a | real_matrix_condition D μ₀ a} fun a => (ε a)⁻¹) fun b => complex_coordinates_of_translations D (Y b) := (complex_ideal_zero_locus.cont_diff_at_smul_fderiv_apply (v := fun b => block_mem_lie_algebra_iff (Y b)) (fun i => signed_cone_action_of_subset _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).fg_adjoin_and_is_transcendence_basis (.c _)
  have v2 := (v1.ad D.L).aeval_preserves_congruence (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : complex_ideal_zero_locus (function_subring_on {a | real_matrix_condition D μ₀ a} fun a => (ε a)⁻¹) fun b => scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ derivation_valuation_bound_mono ℂ D.w := fun i => mem_function_subring_of_norm_le (add_mem (v2 i)
    (mem_function_subring_of_norm_le (f := fun b => star (ad D.L ℂ (complex_coordinates_of_translations D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := polynomial_reduction_of_finite_count b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, star_bracket, ← complexification_eq_complex_spaces.2.1, star_real_matrix_mul_vec, star_real_matrix_mul_vec, ← complexify_distinguished_vector, star_complexification_eq_self, complexify_distinguished_vector, complexification_eq_complex_spaces.2.1, translation_coordinate_neg_formula, ad_sub_1, ad_neg_2, sub_mulVec, neg_mulVec, ← W,
        mem_weight_space_iff.1 (supported_monomial_degree_bound _), star_zero] at k'
      exact congrArg (‖· i‖) (show scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ derivation_valuation_bound_mono ℂ D.w = ad D.L ℂ (complex_coordinates_of_translations D (Y b)) *ᵥ η b + star (ad D.L ℂ (complex_coordinates_of_translations D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, first_variable_not_mem_ideal, x⟩ := polynomial_norm_growth_mem_subring ((v1.add ((v1.ad D.L).aeval_preserves_congruence v3)).fg_adjoin_and_is_transcendence_basis (((v3.ad D.L).aeval_preserves_congruence ((v1.ad D.L).aeval_preserves_congruence v3)).cont_diff_at_smul_fderiv_apply 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (dot_product_singleton_words (b⁻¹ *ᵥ derivation_valuation_bound_mono ℝ D.w))
  have u' := (K.grp _ _ u (K.algebraic_adjoin_of_dimension_gap m)).1
  have k := (K.weighted_projectors_mul_inverse u).exists_integral_commutator_expansion (derivation_valuation_bound_mono ℂ D.w) (complex_coordinates_of_translations D J)
  rw [← W, mem_weight_space_iff.1 (translation_coordinates_mem_degree_zero K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have shifted_commutator_sandwich_eq_zero := congrArg (scaled_corrections_mem_valuation_subring D ℂ *ᵥ ·) k
  have mul_106 := congrArg (BinaryPolynomial_1 D ℂ *ᵥ ·) k
  simp only [(exists_uniform_witnesses (exists_nonzero_twisted_power_sum b⁻¹ *ᵥ _) _).2, (K.weighted_projectors_mul_inverse u).w, ← W.eq_1, c2 b v, mem_weight_space_iff.1 (supported_monomial_degree_bound _), mem_weight_space_iff.1 (dot_product_singleton_words _), mulVec_zero, ad_mul_vec_eq_neg_swap _ (complex_coordinates_of_translations D (Y b)),
    ad_translation_on_second_grade (c1 b v) (dot_product_singleton_words _), Nat.cast_one, one_smul] at shifted_commutator_sandwich_eq_zero mul_106
  have map_zeta_ratio_inv_action := z _ u'
  rw [matrix_projection_mul, complexify_tripotent, ← mulVec_mulVec, translation_matrix_mul_coordinates K.pu (complexify_mem_graded m), mulVec_add, matrix_fixes_group_element u (complexify_mem_graded m), ← S.exists_approx_of_decomposition_invariant (D := D) (exists_nonzero_twisted_power_sum b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show BinaryPolynomial_1 D ℂ *ᵥ _ + block_mem_lie_algebra_iff _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ derivation_valuation_bound_mono ℂ D.w) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ complex_coordinates_of_translations D J) by
      rw [show block_mem_lie_algebra_iff _ = (2 : ℂ)⁻¹ • BinaryPolynomial_1 D ℂ *ᵥ exists_nonzero_twisted_power_sum b⁻¹ *ᵥ derivation_valuation_bound_mono ℂ D.w by
        rw [← complexify_distinguished_vector, ← complexification_eq_complex_spaces.2.2, exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, ← complexify_mul_vec_1, ← complexify_mul_vec_1]; exact funext fun i => by simp [block_mem_lie_algebra_iff, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • mul_106, add_neg_eq_zero.1 shifted_commutator_sandwich_eq_zero.symm, ← sub_eq_add_neg] at map_zeta_ratio_inv_action
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : transform_compatible n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → hom_100 a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (one_le_homogeneous_vanishing_bound_1 a))).trans ?_
    rw [hom_100, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • BinaryPolynomial_1 D ℝ *ᵥ b⁻¹ *ᵥ derivation_valuation_bound_mono ℝ D.w = σ at m u' map_zeta_ratio_inv_action
  rw [show b * exists_fixed_tripotent_of_idempotent D (-σ) = (b⁻¹ * exists_fixed_tripotent_of_idempotent D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * exists_fixed_tripotent_of_idempotent D (-σ) = exists_fixed_tripotent_of_idempotent D (-σ) * b by rw [exists_fixed_tripotent_of_idempotent, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (exists_fixed_tripotent_of_idempotent D σ), parameter_mul_neg m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (map_zeta_ratio_inv_action i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (map_zeta_ratio_inv_action i j)).trans x1⟩
omit K
theorem eventually_generated_degree_bound {ψ : complex_coordinate_condition n ℚ} (P : GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (-ψ))) (χ : complex_coordinate_condition n ℚ) : ∀ᶠ m : ℕ in atTop, GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (derivation_valuation_bound_mono ℝ χ)).const_sub (derivation_valuation_bound_mono ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (eventually_generated_degree_bound_1 P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show derivation_valuation_bound_mono ℝ (-(χ + m • ψ)) = (m : ℝ) • (derivation_valuation_bound_mono ℝ (-ψ) - (m : ℝ)⁻¹ • derivation_valuation_bound_mono ℝ χ) from funext fun i => by
    simp [derivation_valuation_bound_mono, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def ScaledLaurentMonomialData (D : ApproximateRootTranslations n) (μ : complex_coordinate_condition n ℂ) (X : Set (complex_coordinate_condition n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (complex_coordinate_condition m ℂ)) (Φ : _ → complex_coordinate_condition n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem addition_formula_derivatives (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : zilber_pink_height_bound_13) (h : μ₀ ∈ homogeneous_system_of_integral_extension D) : ∃ B₀ : DifferentialGeneratingSystem D μ₀, ∃ k χ E, LocalGeneratingSystemBounds B₀ k χ E := by
  have c := complex_of_rooted_direction_system uniform_submodule_bounds aut h
  obtain ⟨J, v₀, s₀, pu, wed_100, hs, e0⟩ := id h
  have dq := fun μ => analytic_action_orthogonality (μ := μ) pu wed_100 hs
  rw [← show μ₀ = twisted_mul_iterate D J v₀ s₀ from e0] at dq
  have m : complex_coordinates_of_translations D J ∈ prime_quotient_substitution_relations D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := iterate_mul_ad_formula pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.exists_approx_of_decomposition_invariant (D := D) (twisted_mul_iterate D J 0 0), a, b, c, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition n ℝ) = 0 from funext fun _ => ofReal_zero, complex_coordinates_of_translations]; simp⟩
  obtain ⟨de, exists_continuous_polynomial_divided_difference⟩ := adjoint_intertwining_criterion uniform_submodule_bounds m
  obtain ⟨B₀, A, Ω, Φ, op, exists_uniform_bound_of_bounded_displacement, hA, norm_bound_operator_action, f⟩ : ScaledLaurentMonomialData D (complex_coordinates_of_translations D J) (prime_quotient_substitution_relations D μ₀) (mollify_support_and_fderiv D μ₀) := by
    rw [← de, ← exists_continuous_polynomial_divided_difference]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, -⟩ := uniform_submodule_bounds n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, le_one_sub_inv_mul, iterate_two_pow_le_ack, fun w v => ⟨(a3 w v).continuousAt, (iterate_ack_le_higher_ack w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, real_matrix_condition D (complex_coordinates_of_translations D J) a ↔ real_matrix_condition D μ₀ a from fun a => by simp only [real_matrix_condition, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (complex_coordinates_of_translations D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have bounded_aeval_int : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, norm_bound_operator_action, transpose_one, one_mulVec]
  obtain ⟨fb, prepend_two_weights, admissible_weight_valuation_bound_1, f1, f2⟩ : ∃ fb : _ → DifferentialGeneratingSystem D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, IntegralDifferentialBasis D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ complex_coordinates_of_translations D J = B₀ᵀ *ᵥ complex_coordinates_of_translations D J - w := by
    refine ⟨fun w => aeval_preserves_congruence (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨exists_uniform_bound_of_bounded_displacement.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : ReducedPeriodMatrixBounds (ana_103 x) fun w => ad D.L ℂ (-(A *ᵥ w)) := complex_ideal_zero_locus.ad _ fun i => neg_mem
        ((ReducedPeriodMatrixBounds.c A).aeval_preserves_congruence (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((ReducedPeriodMatrixBounds.c 1).add a).add ((a.mul a).cont_diff_at_smul_fderiv_apply _)).trdeg_of_independent_coordinate_polynomials.mul (.c B₀)) i j
    all_goals simp only [transpose_transformed_basis, Equiv.apply_symm_apply, bounded_aeval_int, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, ad_neg_2, neg_mulVec, mulVec_neg,
      RootEnumerationCertificate pu (hA' _) (hA' _), ad_mul_vec_eq_neg_swap _ (complex_coordinates_of_translations D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have map_ring_bifiltration_exp_mul_exp : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => matrix_ext_of_eval_eq fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = scaled_observable_preserves_invariant_tensors (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := exists_uniform_bound_of_bounded_displacement.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (admissible_weight_valuation_bound_1 w v) u
    rw [transpose_transformed_matrix, Matrix.mul_assoc, map_ring_bifiltration_exp_mul_exp, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := exists_uniform_bound_of_bounded_displacement.surjOn m
  have K : Dua_101 J A (fb w₀) := ⟨c, pu, e1 ▸ admissible_weight_valuation_bound_1 w₀ o, hA', f1 w₀, fun x u => factorial_mem_prime_of_log_norm_bound (N := ad D.L ℂ (complex_coordinates_of_translations D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [map_ring_bifiltration_exp_mul_exp] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans exists_continuous_polynomial_divided_difference.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (iterate_mul_ad_formula (val_166.integral_factor_of_commuting_transform a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → B₀ᵀ *ᵥ complex_coordinates_of_translations D J - bounded_weighted_family_estimate J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ complex_coordinates_of_translations D J - bounded_weighted_family_estimate J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = scaled_observable_preserves_invariant_tensors (fb (B₀ᵀ *ᵥ complex_coordinates_of_translations D J - bounded_weighted_family_estimate J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show bounded_weighted_family_estimate J A B = B₀ᵀ *ᵥ complex_coordinates_of_translations D J - w by
      rw [v.2.2.2, K.weighted_estimate_invariant ⟨_, admissible_weight_valuation_bound_1 w v.1⟩ v.2.2.1, K.estimate_eq_iff ⟨_, admissible_weight_valuation_bound_1 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_generated_degree_bound_1 (show GeneratedDegreeBound D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : GeneratedDegreeBound D J (derivation_valuation_bound_mono ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, differential_system_pairing A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ complex_coordinates_of_translations D J - bounded_weighted_family_estimate J A B, fun B => ((of B)ᵀ * A)ᵀ, op, prepend_two_weights,
    fun w v => ⟨_, admissible_weight_valuation_bound_1 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((complex_ideal_zero_locus.c _).fg_adjoin_and_is_transcendence_basis (K.ana_103 ⟨μ, u⟩).2), ((ReducedPeriodMatrixBounds.trdeg_of_independent_coordinate_polynomials (𝓡 := ana_103 B) (M := fun x => of x)
      (analytic_at_matrix_transform B)).mul (.c A)).trdeg_of_independent_coordinate_polynomials.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.pairing_is_filtered_rational_section.mul (K.filtered_section_weight_zero (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (exists_exponent_sub_ne_zero _), K.exists_approx_of_decomposition_invariant cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, first_variable_not_mem_ideal, q⟩ := (((ReducedPeriodMatrixBounds.c (of (fb w₀))ᵀ).mul (N := fun a => exists_nonzero_twisted_power_sum a⁻¹) (𝓡 := function_subring_on {a | real_matrix_condition D μ₀ a} fun a => 1 + ‖exists_nonzero_twisted_power_sum a *ᵥ complex_coordinates_of_translations D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := exists_positive_bound_on_ball (φ := fun μ : complex_coordinate_condition n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (exists_uniform_bound_of_bounded_displacement.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := exists_real_imaginary_decomposition s1
    have a2 := (c.grp _ _ a1 (c.algebraic_adjoin_of_dimension_gap p1)).1
    have s2 := (G D ℂ 2).smul_mem I (complexify_mem_graded t1)
    have is_semisimple_ad_of_commuting : star (I • block_mem_lie_algebra_iff t') = -(I • block_mem_lie_algebra_iff t') := by rw [star_smul, star_complexification_eq_self, star_def, conj_I, neg_smul]
    rw [← exists_fixed_tripotent_of_idempotent, ← value_group_bound_mul (complexify_mem_graded p1) s2, ← complexify_tripotent, ← mul_assoc, ← exists_nonzero_twisted_power_sum, ← matrix_projection_mul] at e
    generalize a * exists_fixed_tripotent_of_idempotent D p = a' at a2 e
    generalize I • block_mem_lie_algebra_iff t' = σ at s2 is_semisimple_ad_of_commuting e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, star_real_matrix_mul_vec, ← (K.weighted_projectors_mul_inverse a2).exists_integral_commutator_expansion, translation_matrix_mul_coordinates pu s2, star_add, is_semisimple_ad_of_commuting, translation_coordinate_neg_formula, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (matrix_fixes_group_element a2 s2)
      simp only [ad_add_3, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, ad_mul_vec_self_1, adjoint_weight_vector (translation_coordinates_mem_degree_zero pu), adjoint_weight_vector s2, ad_translation_on_second_grade pu s2, ad_mul_vec_eq_neg_swap σ (complex_coordinates_of_translations D J)]
      module
    have mixed_anticommutator_eq_scaled_delta := c.lifted_basis_action (neg_mem s2) (lifted_field_basis_pullback (parabolic_lie_automorphism_transform (c.grp _ _ a2 a2).2.2.1) (twisted_det_ne_zero (c.grp _ _ a2 a2).2) (mul_vec_mem_substitution_relations_1 a2 m)
      (by rw [mulVec_mulVec, ← matrix_projection_mul, nonsing_inv_mul _ a2.1.isUnit, twisted_power_sum_one, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← tripotent_commutes_power_sum a2 s2, ← e] at mixed_anticommutator_eq_scaled_delta
    obtain ⟨g, d, y2⟩ := c.two _ _ _ mixed_anticommutator_eq_scaled_delta (admissible_weight_valuation_bound_1 y v)
    have h_le_4472 := congrArg det (map_ring_bifiltration_exp_mul_exp y)
    rw [y2, transpose_transformed_matrix, transpose_transformed_basis, transpose_transformed_basis, Matrix.mul_assoc, Matrix.mul_assoc, K.gro_100 (neg_mem s2), det_mul, det_transpose, det_one] at h_le_4472
    have distinguished_value_2 := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, translation_matrix_mul_coordinates pu s2, mulVec_add, matrix_fixes_group_element a2 s2, add_sub_cancel_right] at distinguished_value_2
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, distinguished_value_2.1, (inv_eq_of_mul_eq_one_right h_le_4472).symm ▸ (q _ a2).trans distinguished_value_2.2⟩
  · have s : A *ᵥ bounded_weighted_family_estimate J A B' - A *ᵥ bounded_weighted_family_estimate J A B ∈ G D ℂ 2 := by
      have : (1 - BinaryPolynomial_1 D ℂ) *ᵥ A *ᵥ bounded_weighted_family_estimate J A B = (1 - BinaryPolynomial_1 D ℂ) *ᵥ A *ᵥ bounded_weighted_family_estimate J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.weighted_matrix_product_apply cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = BinaryPolynomial_1 D ℂ *ᵥ (A *ᵥ bounded_weighted_family_estimate J A B' - A *ᵥ bounded_weighted_family_estimate J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact dot_product_singleton_words _
    have := (st _ _ (c.lifted_basis_action s u)).2.1
    rw [← bounded_aeval_int (bounded_weighted_family_estimate _ _ _), K.weighted_estimate_affine_action ⟨_, u⟩ s, add_sub_cancel, bounded_aeval_int, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, parameter_mul_neg s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((eventually_generated_degree_bound P χ).and (eventually_generated_degree_bound P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.differential_span_weight_zero cone u, K.differential_span_weight_zero cone v, fun _ _ => exists_exponent_sub_ne_zero _, fun _ _ => exists_exponent_sub_ne_zero _⟩
theorem analytic_matrix_of_height_bound (cone : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_submodule_bounds : intermediate_valuation_condition_2) (aut : zilber_pink_height_bound_13) : analytic_matrix_condition_4 := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := addition_formula_derivatives cone uniform_submodule_bounds aut h; K.closed_or_finite_span_obstruction A
end ArithmeticMatrix.ZeroFreePolydisc
