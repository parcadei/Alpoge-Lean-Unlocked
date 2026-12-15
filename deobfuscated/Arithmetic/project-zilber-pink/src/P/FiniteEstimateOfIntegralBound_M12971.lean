import P.MemDomainOfThetaLevel_M10274
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M34438
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open scoped BoundedContinuousFunction
theorem finite_estimate_of_integral_bound : analytic_on_complex_ball.smooth_continuity_condition_2 → polynomial_differentiation_condition_1.polynomial_restriction_condition_1 → matrix_column_independence → matrix_submodule_condition → differentiable_function_integral_estimate → matrix_row_independence := by
  intro h_loc_18719 h_loc_4534 h_arg_11518 h_le_2504 h_arg_14266 η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨isa_101, tau_pow_mem, -, hA⟩ := h_arg_11518 η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨extension_set_of_finset, h_loc_14616, -, hL⟩ := h_le_2504 D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨scaled_observable_family, hM⟩ := h_loc_4534 D₀ h_loc_11894.exists_limit_polynomial_system.1 n
  obtain ⟨c, h_loc_24499, extension_size_le, hc⟩ := PolynomialMethods.FiniteVariableFamily.annihilation_scalar_extension <| show ∃ c : ℕ, isa_101 ≤ c ∧ extension_set_of_finset ≤ c ∧ 3 * (isa_101 + (extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) +
      2 * (5 ^ isa_101 * 3 ^ ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) * ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101 + 1).factorial) + 1 ≤ c from
    ⟨3 * (isa_101 + (extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) + 2 * (5 ^ isa_101 * 3 ^ ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101) *
      ((extension_set_of_finset + (scaled_observable_family + n + 1)) * isa_101 + 1).factorial) + 1 + isa_101 + extension_set_of_finset, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ N z f hk hk₀ hB h_arg_14177 hf
  have hΓ : Γ ≤ D.norm_kronecker_eq_mul 3 := h_arg_1258.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_loc_18719 D
  have h_loc_3952 : ∀ y ∈ D.X, 0 < sum_100 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have det_eq_weight_two_minor : 2 ≤ X + Y + 2 := by omega
  have h_lt_1297 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_loc_8274 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left det_eq_weight_two_minor c
  have h_le_4167 : isa_101 ≤ k₀ := by omega
  have h_le_3510 : (X + 2) ^ extension_set_of_finset ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) extension_set_of_finset) (Nat.pow_le_pow_right (by omega) extension_size_le)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_arg_13883, h_arg_6352, h_arg_2006⟩ := hL D ι X t h_arg_6818 hn hBC h_loc_4299 B k₀ h_le_3510
  have h_loc_17717 : FilteredRationalSection D Γ 1 k₀ u₀ := filtered_section_subgroup h_arg_13883.1 hΓ
  have hde : differential_anticommutes_with_action D ≤ n := by
    unfold differential_anticommutes_with_action mollify_support_and_fderiv
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ scaled_observable_family * Y * (k₀ + k + 1) ^ differential_anticommutes_with_action D := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hd₀
  have h_le_7251 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (scaled_observable_family + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ scaled_observable_family ≤ (X + Y + k + k₀ + 2) ^ scaled_observable_family := Nat.pow_le_pow_left (by omega) scaled_observable_family
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ differential_anticommutes_with_action D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ scaled_observable_family * Y * (k₀ + k + 1) ^ differential_anticommutes_with_action D ≤ (X + Y + k + k₀ + 2) ^ scaled_observable_family * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (scaled_observable_family + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ extension_set_of_finset := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hP
  have h_loc_7847 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_le_6383 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hκ
  have h_le_1469 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_loc_17468 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ extension_set_of_finset + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_le_6383)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ isa_101 ≤ B := by
    have := exponential_parameter_bound (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y isa_101 extension_set_of_finset (scaled_observable_family + n + 1) c (by omega) (by omega) (by omega)
      h_le_7251 (by omega) hc hB h_loc_17468
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_arg_6818 hn hBC h_arg_1258 h1 h2
  have h_mem_1604 : ∀ a, ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ c) k (complex_linear_combination f a) := fun a => lattice_embedding_linear_combination (fun j => (hf j).1) a
  have h_loc_9968 : ∀ a, ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ isa_101) k (complex_linear_combination f a) :=
    fun a => lattice_embedding_antitone (h_mem_1604 a) (Nat.pow_le_pow_right hB1 h_loc_24499)
  have h_loc_16413 : ∀ j i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold differential_bound box_parametrization_principle at this; exact this
  have h_le_7829 : ∀ a i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (complex_linear_combination f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => weighted_norm_sum_le a (fun j => f j i l) y (fun j => h_loc_16413 j i l hl y hy)
  have h_mem_1790 : ∀ a i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → FilteredRationalSection D Γ l k (complex_linear_combination f a i l) := by
    intro a i l y hl hy
    have h := h_mem_1604 a
    unfold ProjectiveLatticeEmbedding box_parametrization_principle at h
    unfold FilteredRationalSection
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conjugate_eq_of_commute hcomm] at e
  have hei_109 : ∀ a i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → ∀ M : ℝ,
      (∀ y' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * complex_linear_combination f a i l) y' ≤ M) →
        isi_100 D k (complex_linear_combination f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have eva_108 : (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_le_7829 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_arg_2006 Γ Y k (complex_linear_combination f a i l) _ i l h_arg_1258 hl (h_mem_1790 a i l y hl hy)).2 hk
      (isLUB_csSup eva_108 hbdd)
    calc isi_100 D k (complex_linear_combination f a i l) y ≤ sSup (isi_100 D k (complex_linear_combination f a i l) '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : bounded_transform_pair_data D t B), ‖complex_coordinate_value (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_coordinate_eq_integral_test]
    show isi_100 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [weighted_norm_mul]
    have a1 := h_arg_6352 _ (mem_domain_of_theta_level p.2.2)
    have a2 := h_loc_16413 j _ _ p.2.1 _ p.2.2
    have a3 := integral_test_nonneg D k (f j p.1.1 p.1.2.1) p.1.2.2
    have le_one_sub_inv_mul := integral_test_nonneg D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (bounded_transform_pair_data D t B →ᵇ ℂ),
      g = fun j => bounded_coordinate_function (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_loc_1094 : ∀ (a : Fin (N + 1) → ℂ) (p : bounded_transform_pair_data D t B),
      (∑ j, a j • g j) p = complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, coordinate_value_eq, complex_coordinate_value, complex_linear_combination, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (bounded_transform_pair_data D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', filtered_section_add hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold complex_coordinate_value; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, filtered_section_zero_1, fun p => by simp [complex_coordinate_value]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, filtered_section_smul_2 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold complex_coordinate_value; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_mem_705 : ∀ φ, φ ∈ V ↔ ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_loc_22982 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, FilteredRationalSection D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : bounded_transform_pair_data D t B →ᵇ ℂ) p = complex_coordinate_value (k₀ + k) (fun _ _ => w) p := fun φ => (h_mem_705 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : bounded_transform_pair_data D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(sum_100 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold complex_coordinate_value; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_domain_of_theta_level p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_arg_14177.2 _ (hW φ).1
    choose b hb using hb
    have h_linIndep_5 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_linIndep_5.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (bounded_transform_pair_data D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_loc_466 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_measurable_43 : ∀ i l y, AffineLieMorphism D B (t i) l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → isi_100 D k (complex_linear_combination f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply hei_109 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (theta_level_transform_data i l y' hl hy')
      rw [h_loc_1094, norm_coordinate_eq_integral_test] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_le_888 : ∀ i l, complex_linear_combination f a i l = (m : ℂ) • complex_linear_combination f a' i l := by
      intro i l; funext y
      have h_loc_5390 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [complex_linear_combination, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_lt_825 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_loc_11600 : differential_bound D t B k (complex_linear_combination f a') 1 := by
      unfold differential_bound box_parametrization_principle; intro i l hl y hy
      have h1 := h_measurable_43 i l y hl hy
      rw [h_le_888, weighted_norm_smul, h_lt_825] at h1
      nlinarith [integral_test_nonneg D k (complex_linear_combination f a' i l) y]
    obtain ⟨v', hv', h_arg_13070⟩ := hA D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ κ (complex_linear_combination f a') u₀ h_le_4167 hBA (h_loc_9968 a')
      h_loc_11600 h_loc_17717 h_arg_6352
    unfold differential_bound box_parametrization_principle at h_arg_13070
    have h_loc_8836 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p -
        complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_le_888 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p - complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a' i l - v') p := by
        unfold complex_coordinate_value
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(sum_100 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_lt_825, norm_coordinate_eq_integral_test]
      exact mul_le_mul_of_nonneg_left (h_arg_13070 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : bounded_transform_pair_data D t B, ‖complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_loc_1094] at h2
      have h3 := norm_sub_norm_le (complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p)
        (complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (complex_coordinate_value (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (complex_coordinate_value (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_mem_705 _).mpr ⟨(m : ℂ) • v', filtered_section_smul_2 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, coordinate_value_eq, h_loc_1094]
      exact hdiff p
    have h_loc_1758 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have has_deriv_at_linear_mul_difference : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_le_6272 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log has_deriv_at_linear_mul_difference, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - bounded_coordinate_function (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_loc_1758 hnorm (norm_nonneg _) has_deriv_at_linear_mul_difference.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_le_6272 has_deriv_at_linear_mul_difference.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ has_deriv_at_linear_mul_difference.ne', one_mul]
  have h_loc_3192 := h_arg_14266 (bounded_transform_pair_data D t B →ᵇ ℂ) U V (min N d₀) h_loc_22982 h_loc_466
  have h_linIndep_45 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_linIndep_29 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_linIndep_29.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_loc_3192
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold box_parametrization_principle
  intro i l hl y hy
  have house_zero_2 : ∀ y' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * complex_linear_combination f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (theta_level_transform_data i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_loc_1094] at h1
    have h2 := norm_coordinate_eq_integral_test (k₀ + k) (fun i l => u₀ * complex_linear_combination f a i l) (theta_level_transform_data i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := hei_109 a i l y hl hy 0 house_zero_2
  rw [mul_zero] at h1
  have h2 : isi_100 D k (complex_linear_combination f a i l) y = 0 := le_antisymm h1 (integral_test_nonneg _ _ _ _)
  unfold isi_100 at h2
  have hsq : 0 < √(sum_100 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_loc_3952 y (mem_domain_of_theta_level hy)) k)
  have h3 : ‖complex_linear_combination f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [complex_linear_combination, Finset.sum_apply] using h3
end finite_scale_index.is_adjoint_weight_basis
