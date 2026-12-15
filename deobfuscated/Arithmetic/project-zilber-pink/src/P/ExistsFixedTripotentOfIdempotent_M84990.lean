import P.LinearFactorPowDvdOfWeightGap_M27517
import P.EmbeddingWeightHypotheses_M35156
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ZeroFreePolydisc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S Set Filter Topology
open is_admissible_matrix (eval_product_coeff_relation exists_nonzero_twisted_power_sum)

theorem weighted_series_limit {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem finite_superlevel_of_summable {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem eq_zero_of_power_sums_eq_of_norm_gt {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, dot_product_singleton_words⟩ := exists_max_image _ (fun i => ‖z i‖) (finite_superlevel_of_summable hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := weighted_series_limit (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (dot_product_singleton_words k) fun u => u.trans m1
  obtain ⟨evr_100, blm_100⟩ := weighted_series_limit (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (evr_100 j N).tsum_add (evr_100 (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) blm_100
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem exists_fiber_sum_ge_div {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ}
theorem eval_add_eq_mul (x y : ℂ) : eval_product_coeff_relation (x + y) = eval_product_coeff_relation x * eval_product_coeff_relation y := by rw [eval_product_coeff_relation, mul_add, exp_add]; rfl
theorem exists_exponent_sub_ne_zero (x : ℂ) : eval_product_coeff_relation x ≠ 0 := exp_ne_zero _
theorem norm_eval_product_coeff_relation_eq_exp (x : ℂ) : ‖eval_product_coeff_relation x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [eval_product_coeff_relation, norm_exp]
theorem complex_weight_add (χ χ' : complex_coordinate_condition n ℚ) : derivation_valuation_bound_mono ℂ (χ + χ') = derivation_valuation_bound_mono ℂ χ + derivation_valuation_bound_mono ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : complex_coordinate_condition n R}
def exists_fixed_tripotent_of_idempotent (D : ApproximateRootTranslations n) (s : complex_coordinate_condition n R) : transform_compatible n R := 1 + ad D.L R s
theorem abs_add_abs_le_pow_succ (h : s ∈ G D R 2) (v : complex_coordinate_condition n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← exists_approx_of_decomposition_invariant (D := D) v, mulVec_add, mulVec_add, adjoint_mul_vec_zero h (supported_monomial_degree_bound v), ad_mul_vec_eq_zero_of_grade_two h (dot_product_singleton_words v), add_zero, add_zero]; exact ad_mem_add_grade h (local_matrix_mul_vec_mem v)
theorem ad_mul_ad_eq_zero (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, ad_mul_vec_eq_zero_of_grade_two h (abs_add_abs_le_pow_succ h' v), zero_mulVec]
theorem value_group_bound_mul (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : exists_fixed_tripotent_of_idempotent D s * exists_fixed_tripotent_of_idempotent D s' = exists_fixed_tripotent_of_idempotent D (s + s') := by
  simp only [exists_fixed_tripotent_of_idempotent, ad_add_3, mul_add, add_mul, ad_mul_ad_eq_zero h h', one_mul, mul_one, add_zero, add_assoc]
theorem exp_action_zero : exists_fixed_tripotent_of_idempotent D (0 : complex_coordinate_condition n R) = 1 := by rw [exists_fixed_tripotent_of_idempotent, ad_zero_2, add_zero]
theorem parameter_mul_neg (h : s ∈ G D R 2) : exists_fixed_tripotent_of_idempotent D s * exists_fixed_tripotent_of_idempotent D (-s) = 1 := by rw [value_group_bound_mul h (neg_mem h), add_neg_cancel, exp_action_zero]
theorem tripotent_map_det_ne_zero (h : s ∈ G D R 2) : (exists_fixed_tripotent_of_idempotent D s).det ≠ 0 := (isUnit_det_of_right_inverse (parameter_mul_neg h)).ne_zero
theorem tripotent_map_is_lie_automorphism (h : s ∈ G D R 2) : SurjectiveParabolicLieEndomorphism D.L (exists_fixed_tripotent_of_idempotent D s) := fun x => by
  rw [exists_fixed_tripotent_of_idempotent, add_mulVec, one_mulVec, ad_add_3, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero (abs_add_abs_le_pow_succ h x) h, ad_mul_vec_eq_commutator]
  noncomm_ring
end
theorem matrix_projection_mul (a b : transform_compatible n ℝ) : exists_nonzero_twisted_power_sum (a * b) = exists_nonzero_twisted_power_sum a * exists_nonzero_twisted_power_sum b := Matrix.map_mul (f := ofRealHom)
theorem twisted_power_sum_one : exists_nonzero_twisted_power_sum (1 : transform_compatible n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem complexify_tripotent (s : complex_coordinate_condition n ℝ) : exists_nonzero_twisted_power_sum (exists_fixed_tripotent_of_idempotent D s) = exists_fixed_tripotent_of_idempotent D (block_mem_lie_algebra_iff s) := by
  rw [exists_fixed_tripotent_of_idempotent, exists_fixed_tripotent_of_idempotent, ad_complexification, ← twisted_power_sum_one]; exact Matrix.map_add _ ofReal_add _ _
theorem real_matrix_map_complex (γ : matrix_transformation_group n) : exists_nonzero_twisted_power_sum (exists_congruent_lift_of_small_coordinates ℝ γ) = exists_congruent_lift_of_small_coordinates ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem fixed_real_and_imag (x : complex_coordinate_condition n ℂ) : x = block_mem_lie_algebra_iff (re ∘ x) + I • block_mem_lie_algebra_iff (im ∘ x) := funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]
theorem parabolic_lie_automorphism_transform {m : ℕ} {L : IntegralLieBracket m} {a : transform_compatible m ℝ} (h : SurjectiveParabolicLieEndomorphism L a) : SurjectiveParabolicLieEndomorphism L (exists_nonzero_twisted_power_sum a) := fun x => by
  have e : ∀ u, exists_nonzero_twisted_power_sum a * ad L ℂ (block_mem_lie_algebra_iff u) = ad L ℂ (exists_nonzero_twisted_power_sum a *ᵥ block_mem_lie_algebra_iff u) * exists_nonzero_twisted_power_sum a := fun u => by
    rw [exists_nonzero_twisted_power_sum, ← complexify_mul_vec_1, ad_complexification, ad_complexification]; exact (matrix_projection_mul _ _).symm.trans ((congrArg exists_nonzero_twisted_power_sum (h u)).trans (matrix_projection_mul _ _))
  rw [fixed_real_and_imag x, mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem complexify_mem_graded {k : ℕ} {v : complex_coordinate_condition n ℝ} (h : v ∈ G D ℝ k) : block_mem_lie_algebra_iff v ∈ G D ℂ k := map_mem_generated_group ofRealHom h
variable {a b : transform_compatible n ℝ} {s : complex_coordinate_condition n ℂ} {B B₀ : DifferentialGeneratingSystem D μ₀} {g : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ}
theorem matrix_fixes_group_element (h : real_matrix_condition D μ₀ a) (u : s ∈ G D ℂ 2) : exists_nonzero_twisted_power_sum a *ᵥ s = s := by
  rw [← (exists_evaluation_multiplier u).2.2, mulVec_mulVec, ← map_binary_polynomial ofRealHom]
  exact congrArg (· *ᵥ s) ((matrix_projection_mul _ _).symm.trans (congrArg exists_nonzero_twisted_power_sum (matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (dot_product_singleton_words v)])))
theorem tripotent_commutes_power_sum (h : real_matrix_condition D μ₀ a) (u : s ∈ G D ℂ 2) : exists_nonzero_twisted_power_sum a * exists_fixed_tripotent_of_idempotent D s = exists_fixed_tripotent_of_idempotent D s * exists_nonzero_twisted_power_sum a := by
  rw [exists_fixed_tripotent_of_idempotent, mul_add, add_mul, parabolic_lie_automorphism_transform h.2.1, matrix_fixes_group_element h u, mul_one, one_mul]
theorem twisted_det_ne_zero (h : real_matrix_condition D μ₀ a) : (exists_nonzero_twisted_power_sum a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem mul_vec_mem_substitution_relations_1 (h : real_matrix_condition D μ₀ a) (u : μ ∈ prime_quotient_substitution_relations D μ₀) : exists_nonzero_twisted_power_sum a *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def aeval_preserves_congruence (h : transform_compatible n ℂ) (B : DifferentialGeneratingSystem D μ₀) : DifferentialGeneratingSystem D μ₀ := (hᵀ * of B :)
def scaled_observable_preserves_invariant_tensors (B : DifferentialGeneratingSystem D μ₀) (g : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ) : DifferentialGeneratingSystem D μ₀ := (of B * g :)
def absolute_value_profile_condition (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) : Set (DifferentialGeneratingSystem D μ₀) := {B | ∃ μ, IntegralDifferentialBasis D μ₀ μ B}
def hom_100 (a : transform_compatible n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem paired_matrix_action_mul (h h' : transform_compatible n ℂ) : aeval_preserves_congruence h' (aeval_preserves_congruence h B) = aeval_preserves_congruence (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem one_action_eq : aeval_preserves_congruence 1 B = B := show (1 : transform_compatible n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem integral_bound_aeval_compatibility (h : transform_compatible n ℂ) : aeval_preserves_congruence h (scaled_observable_preserves_invariant_tensors B g) = scaled_observable_preserves_invariant_tensors (aeval_preserves_congruence h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem lifted_field_basis_pullback {h : transform_compatible n ℂ} (m : SurjectiveParabolicLieEndomorphism D.L h) (d : h.det ≠ 0) (u : μ ∈ prime_quotient_substitution_relations D μ₀) (f : IntegralDifferentialBasis D μ₀ (h *ᵥ μ) B) : IntegralDifferentialBasis D μ₀ μ (aeval_preserves_congruence h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem lifted_basis_change (d : g.det ≠ 0) (f : IntegralDifferentialBasis D μ₀ μ B) : IntegralDifferentialBasis D μ₀ μ (scaled_observable_preserves_invariant_tensors B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem lifted_field_basis_transform (h : real_matrix_condition D μ₀ a) (f : IntegralDifferentialBasis D μ₀ μ B) : ∃ μ', μ = exists_nonzero_twisted_power_sum a *ᵥ μ' ∧ IntegralDifferentialBasis D μ₀ μ' (aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, lifted_field_basis_pullback (parabolic_lie_automorphism_transform h.2.1) (twisted_det_ne_zero h) u f⟩
theorem twisted_matrix_mem_profile (h : real_matrix_condition D μ₀ a) (f : B ∈ absolute_value_profile_condition D μ₀) : aeval_preserves_congruence (exists_nonzero_twisted_power_sum a) B ∈ absolute_value_profile_condition D μ₀ := let ⟨_, f⟩ := f; (lifted_field_basis_transform h f).imp fun _ u => u.2
theorem analytic_at_matrix_transform (B : DifferentialGeneratingSystem D μ₀) (i j) : AnalyticAt ℂ (fun x : DifferentialGeneratingSystem D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem analytic_at_const_mul_vec (h : transform_compatible n ℂ) (B : DifferentialGeneratingSystem D μ₀) : AnalyticAt ℂ (aeval_preserves_congruence h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : DifferentialGeneratingSystem D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analytic_at_matrix_transform B k j)
theorem one_le_homogeneous_vanishing_bound_1 (a : transform_compatible n ℝ) : 1 ≤ hom_100 a := le_add_of_nonneg_right (by positivity)
theorem abs_entry_le_vanishing_bound (a : transform_compatible n ℝ) (i j) : |a i j| ≤ hom_100 a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [hom_100]; linarith
theorem homogeneous_vanishing_bound_mul_1 (a b : transform_compatible n ℝ) : hom_100 (a * b) ≤ hom_100 a * hom_100 b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := one_le_homogeneous_vanishing_bound_1 a
  have q := one_le_homogeneous_vanishing_bound_1 b
  simp only [hom_100] at *
  nlinarith

structure FilteredRationalSection (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (k : ℕ) (χ : complex_coordinate_condition n ℚ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (absolute_value_profile_condition D μ₀)
  wt : ∀ B ∈ absolute_value_profile_condition D μ₀, ∀ g, g.det ≠ 0 → f (scaled_observable_preserves_invariant_tensors B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ absolute_value_profile_condition D μ₀, f (aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D s) B) = eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : complex_coordinate_condition n ℚ} {f f' : DifferentialGeneratingSystem D μ₀ → ℂ} {Γ : Subgroup (matrix_transformation_group n)}
theorem rational_section_of_holomorphic (h : HolomorphicWeightForm D μ₀ k χ f) : FilteredRationalSection D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem holomorphic_of_is_form (h : IsForm_1 D μ₀ Γ k χ f) : HolomorphicWeightForm D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem FilteredRationalSection.c (z : ℂ) : FilteredRationalSection D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [derivation_valuation_bound_mono, eval_product_coeff_relation, dotProduct]⟩
theorem FilteredRationalSection.mul (h : FilteredRationalSection D μ₀ k χ f) (h' : FilteredRationalSection D μ₀ k' χ' f') : FilteredRationalSection D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, complex_weight_add, add_dotProduct, eval_add_eq_mul]; ring⟩
theorem is_form_linear_combination (h : IsForm_1 D μ₀ Γ k χ f) (h' : IsForm_1 D μ₀ Γ k χ f') (c c' : ℂ) : IsForm_1 D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def characters_agree_on_domain (D : ApproximateRootTranslations n) (χ χ' : complex_coordinate_condition n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem mem_invariant_space_of_span (u : s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => map_mem_generated_group (Rat.castHom ℂ) (D.low v)) u
theorem complex_cast_dot_product (χ x : complex_coordinate_condition n ℚ) : derivation_valuation_bound_mono ℂ χ ⬝ᵥ derivation_valuation_bound_mono ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [derivation_valuation_bound_mono, dotProduct]
theorem characters_agree_on_domain.c (h : characters_agree_on_domain D χ χ') (u : s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))) : derivation_valuation_bound_mono ℂ χ ⬝ᵥ s = derivation_valuation_bound_mono ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (derivation_valuation_bound_mono ℂ χ)) (g := dotProductBilin ℂ ℂ (derivation_valuation_bound_mono ℂ χ'))
    (forall_mem_image.2 fun x v => (complex_cast_dot_product χ x).trans ((congrArg _ (h x v)).trans (complex_cast_dot_product χ' x).symm)) u
def automorphic_subspace (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (Γ : Subgroup (matrix_transformation_group n)) (k : ℕ) (χ : complex_coordinate_condition n ℚ) : Submodule ℂ (DifferentialGeneratingSystem D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', IsForm_1 D μ₀ Γ k χ' F ∧ characters_agree_on_domain D χ' χ}
structure BoundedCoefficientFamily (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) : Prop where
  grp : ∀ a b, real_matrix_condition D μ₀ a → real_matrix_condition D μ₀ b → real_matrix_condition D μ₀ (a * b) ∧ real_matrix_condition D μ₀ a⁻¹
  relations_stable_under_action : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ s ∈ G D ℂ 2, exists_fixed_tripotent_of_idempotent D s *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀
  ex : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∃ B, IntegralDifferentialBasis D μ₀ μ B
  two : ∀ μ B B', IntegralDifferentialBasis D μ₀ μ B → IntegralDifferentialBasis D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = scaled_observable_preserves_invariant_tensors B g
variable (c : BoundedCoefficientFamily D μ₀)
include c
theorem BoundedCoefficientFamily.lifted_basis_action (u : s ∈ G D ℂ 2) (f : IntegralDifferentialBasis D μ₀ μ B) : IntegralDifferentialBasis D μ₀ (exists_fixed_tripotent_of_idempotent D (-s) *ᵥ μ) (aeval_preserves_congruence (exists_fixed_tripotent_of_idempotent D s) B) :=
  lifted_field_basis_pullback (tripotent_map_is_lie_automorphism u) (tripotent_map_det_ne_zero u) (c.relations_stable_under_action μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, parameter_mul_neg u, one_mulVec])
theorem BoundedCoefficientFamily.algebraic_adjoin_of_dimension_gap {s : complex_coordinate_condition n ℝ} (u : s ∈ G D ℝ 2) : real_matrix_condition D μ₀ (exists_fixed_tripotent_of_idempotent D s) := by
  refine ⟨tripotent_map_det_ne_zero u, tripotent_map_is_lie_automorphism u, fun t v => by rw [exists_fixed_tripotent_of_idempotent, add_mulVec, one_mulVec, ad_mul_vec_eq_zero_of_grade_two u v, add_zero], ?_⟩
  rw [show (exists_fixed_tripotent_of_idempotent D s).map ofReal = _ from complexify_tripotent s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.relations_stable_under_action μ m _ (complexify_mem_graded u)) fun μ m =>
    ⟨_, c.relations_stable_under_action μ m _ (neg_mem (complexify_mem_graded u)), by simp only [mulVec_mulVec, parameter_mul_neg (complexify_mem_graded u), one_mulVec]⟩
theorem BoundedCoefficientFamily.filtered_piece_le_homogeneous_image {F} (h : F ∈ automorphic_subspace D μ₀ Γ k χ) : ∃ Φ ∈ filtered_piece_le_homogeneous_image D μ₀ Γ, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (complex_coordinate_condition n ℚ)) (f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ), (∀ χ' ∈ s, IsForm_1 D μ₀ Γ k χ' (f χ') ∧ characters_agree_on_domain D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using is_form_linear_combination (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using is_form_linear_combination (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ((if ∀ B, IntegralDifferentialBasis D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem BoundedCoefficientFamily.exists_bounded_galois_extension (A : is_arithmetic_subgroup D μ₀ Γ) {W} (h : SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) W) : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : matrix_transformation_group n).1.map _ = _ from matrix_lift_one, ad_zero_2, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : real_matrix_condition D μ₀ (exists_congruent_lift_of_small_coordinates ℝ γ) := A.1 γ v
  have m := c.relations_stable_under_action μ u.1 s (mem_invariant_space_of_span w)
  have m' := mul_vec_mem_substitution_relations_1 a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (real_matrix_map_complex γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have map_zeta_ratio_inv_action := lifted_field_basis_pullback (parabolic_lie_automorphism_transform a.2.1) (twisted_det_ne_zero a) m z
  have := (q μ _ (lifted_field_basis_pullback (tripotent_map_is_lie_automorphism (mem_invariant_space_of_span w)) (tripotent_map_det_ne_zero (mem_invariant_space_of_span w)) u.1 map_zeta_ratio_inv_action)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(rational_section_of_holomorphic (holomorphic_of_is_form (p χ o').1)).index s (mem_invariant_space_of_span w) _ ⟨_, map_zeta_ratio_inv_action⟩, characters_agree_on_domain.c ((p χ o').2 χ₁ o) w, real_matrix_map_complex]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (exists_exponent_sub_ne_zero _)
omit c in
theorem characters_agree_of_dot_product (h : ∀ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) = eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ' ⬝ᵥ s)) : characters_agree_on_domain D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • derivation_valuation_bound_mono ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, complex_cast_dot_product, complex_cast_dot_product, eval_product_coeff_relation, eval_product_coeff_relation, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem BoundedCoefficientFamily.split {W : Set (complex_coordinate_condition n ℂ)} (w : W ⊆ prime_quotient_substitution_relations D μ₀) (e : is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W) {σ : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, IsForm_1 D μ₀ Γ k χ (f χ)) (y : IntegralDifferentialBasis D μ₀ μ B) (blm_100 : ∑ χ ∈ σ, f χ B ≠ 0)
    (def_100 : ∀ μ ∈ W, ∀ B, IntegralDifferentialBasis D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : complex_coordinate_condition n ℚ → Multiplicative (is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ))) →* ℂ, ∀ χ s, ψ χ s = eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s.toAdd.1), by simp [eval_product_coeff_relation]⟩, fun s t => by simp [eval_add_eq_mul]⟩, fun _ _ => rfl⟩
  have cont_diff_at_smul_fderiv_apply := fun φ : complex_coordinate_condition n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← cont_diff_at_smul_fderiv_apply] at blm_100
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero blm_100
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.filtered_piece_le_homogeneous_image (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, characters_agree_of_dot_product fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := def_100 _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : matrix_transformation_group n).1.map _ = _ from matrix_lift_one, one_mul, exists_fixed_tripotent_of_idempotent]⟩) _ (c.lifted_basis_action (mem_invariant_space_of_span s.toAdd.2) y')
  rw [← cont_diff_at_smul_fderiv_apply] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (mem_invariant_space_of_span s.toAdd.2) _ _ y').symm
theorem BoundedCoefficientFamily.exists_fixed_parametrization (A : is_arithmetic_subgroup D μ₀ Γ) (W) : SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) W ↔
    SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ) W ∧ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.exists_bounded_galois_extension A h⟩, fun ⟨h, e⟩ => differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.2 ⟨(differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, blm_100, def_100⟩ := (differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 blm_100) fun μ v B y => (q μ B y).1 (def_100 μ v)
end ArithmeticMatrix.ZeroFreePolydisc
