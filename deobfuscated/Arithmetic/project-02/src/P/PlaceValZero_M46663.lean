import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.IsAlgebraicOfMemAdjoin_M49428
import P.ResiduePointMul_M01207
import P.AddLeSubThetaSq_M98376

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit weighted_monomial_index is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace matrix_subgroup_condition

private theorem generator_label_unique {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b₀ = l ∧ G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀ = 0 ∧ ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem weighted_monomial_index_eq_1 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (weighted_monomial_index (n := n) o i : Fin n → ℝ≥0) = transition_weight ⟨o, ho⟩ i := by
  funext j
  unfold weighted_monomial_index transition_weight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : MaskedCoefficientBounds} {n : ℕ}

private theorem has_value_at_add (K : BlockMatrixModel A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [BlockMatrixModel.val, add_mul, Finset.sum_add_distrib]

private theorem place_val_zero (K : BlockMatrixModel A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [BlockMatrixModel.val]

private theorem sea_100 (K : BlockMatrixModel A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.Pol_101) := by
  simp [BlockMatrixModel.val, Pi.single_apply, K.mon_empty]

private theorem block_evaluation_uniqueness {ι : Type} [DecidableEq ι] (K : BlockMatrixModel A n) {dep : ι → ℕ} {l : ι}
    {b₀ : FilteredNilpotentGenerators dep} (hb₀ : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain b₀ = l) (huniq : ∀ β : FilteredNilpotentGenerators dep, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.Pol_101) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (com_102 : K.val (z' l) = K.val (z l) + c) :
    weighted_incidence_operator (fun _ : Unit => ((b₀, false) : NormalizedWeightCoordinates dep)) (fun _ => (b₀, true)) (fun _ => c)
      (normalized_weight_polynomial K dep z) = normalized_weight_polynomial K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [weighted_incidence_operator, normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [weighted_incidence_operator, normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, hb₀, com_102, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h => hβ (huniq β h)
      have eva_108 : ((b₀, false) : NormalizedWeightCoordinates dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [weighted_incidence_operator, normalized_weight_polynomial, G.exists_fraction_of_adjoin_eq, eva_108, hoff _ hl]

private theorem relative_measure_le_one (X Y : A.M.Sub Unit) : Con_101.rel X Y ≤ 1 := by
  have mass : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have h₁ := CompleteValuedLattice.val_le_total X
  have h₂ := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (X ⊓ Y)
  rw [Con_101.rel]
  linarith

private theorem value_complexity_le (house : log_residue_norm_and_arithmetic_bounds) (K : BlockMatrixModel A n) (hN : K.ScaleSeparationBounds_1) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.exists_common_exceptional_integer I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.exists_common_exceptional_integer I)) :
    lie_hom_of_commutator (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have h_loc_10616 : 0 ≤ K.J / K.Q := div_nonneg hN.scale_j_pos.le hN.re_quadratic_form_pos.le
  have h_loc_24386 : 0 ≤ X := by linarith [hX ∅, (hN.exceptional_integer_bounds ∅).1]
  have h_loc_5629 : ∀ I, lie_hom_of_commutator ((c I : A.Pol_101) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.Pol_101) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 (c I) (X - K.exists_common_exceptional_integer I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.Pol_101) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.Pol_101) * K.mon I)
    (X + K.J / K.Q) (add_nonneg h_loc_24386 h_loc_10616) h_loc_5629).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have ten_101 : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 ten_101
    have hr := hN.field.2.1
    linarith
  simp only [BlockMatrixModel.val]
  linarith

private theorem length_le_three_mul_scale {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {len G root_system_element r : ℝ}
    (hlen : len ≤ G * root_system_element * r) (hne_106 : 0 ≤ G) (h_loc_5163 : G ≤ K.Q * K.lam) (h_le_2543 : 0 ≤ root_system_element)
    (hlu : root_system_element ≤ K.prime_parameter_2) (hr : r ≤ 1) : len ≤ 3 * K.eval_append_rename_right 2 * K.J := by
  have h_loc_7132 := hN.scale_j_pos
  have h_loc_16777 : K.prime_parameter_2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.bounded_complexity_polynomial_locus.2.1, hN.bounded_complexity_polynomial_locus.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.eval_append_rename_right 59 * K.J := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    have := (hN.prime_pow_pos 59).ne'
    field_simp
  have h₁ : G * root_system_element * r ≤ G * K.prime_parameter_2 := by
    have := mul_le_mul_of_nonneg_left hlu hne_106
    have h0 : 0 ≤ G * root_system_element := mul_nonneg hne_106 h_le_2543
    nlinarith
  have h₂ : G * K.prime_parameter_2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul h_loc_5163 h_loc_16777 (by linarith [hN.bounded_complexity_polynomial_locus.1]) (mul_nonneg hN.re_quadratic_form_pos.le hN.eventually_lambda_pos.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.weighted_valuation_bound (i := 2) (j := 59) (by norm_num)) h_loc_7132.le
  have h₄ := mul_pos (hN.scale_function_pos 2) h_loc_7132
  linarith

private theorem scale_separation_estimate_2 {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {mid Lw transform_bivariate HasBoundedRelationComplexity hg scaled_observable_preserves_invariant_tensors : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.eval_append_rename_right 4 ≤ Lw)
    (extension_size_le : Lw * mid ≤ K.k * transform_bivariate - HasBoundedRelationComplexity + scaled_observable_preserves_invariant_tensors) (hHL : K.k * (hg - 3 * K.eval_append_rename_right 9 * K.lam * K.J) ≤ HasBoundedRelationComplexity)
    (hne_103 : transform_bivariate ≤ hg + K.eval_append_rename_right 60 * K.lam * K.J) (exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors ≤ K.J) : mid ≤ 5 * K.eval_append_rename_right 5 * K.J := by
  have h_loc_23798 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have h_loc_7132 := hN.scale_j_pos
  have height_bound_prod : K.eval_append_rename_right 4 * K.eval_append_rename_right 5 = K.eval_append_rename_right 9 * K.lam := BlockMatrixModel.ScaleSeparationBounds_1.scale_product_identity 4 5
  have h_lt_92 : K.J ≤ K.k * K.eval_append_rename_right 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.eval_append_rename_right 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.one_le_eval_append_rename_right_of_le_sixty (by norm_num))) hN.eventually_one_le_scale_1
    exact le_mul_of_one_le_left h_loc_7132.le h₂
  have h_le_2297 : (K.k : ℝ) * (K.eval_append_rename_right 60 * K.lam * K.J) ≤ K.k * (K.eval_append_rename_right 9 * K.lam * K.J) := by
    have h₁ := hN.weighted_valuation_bound (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.eventually_lambda_pos.le) h_loc_7132.le
    exact mul_le_mul_of_nonneg_left h₂ h_loc_23798.le
  have h_loc_18474 := mul_le_mul_of_nonneg_left hne_103 h_loc_23798.le
  have h_le_5674 : (K.k : ℝ) * K.eval_append_rename_right 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.eval_append_rename_right 4 * mid ≤ (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) := by
    have e : (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) = 5 * (K.k * K.eval_append_rename_right 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.eval_append_rename_right 4 * (5 * K.eval_append_rename_right 5 * K.J) = 5 * (K.k * (K.eval_append_rename_right 4 * K.eval_append_rename_right 5) * K.J) by
        ring, height_bound_prod]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos h_loc_23798 (hN.scale_function_pos 4))

private theorem two_block_scale_estimate {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1)
    {h_loc_5373 h_arg_5174 h_arg_929 h_arg_794 h_arg_10479 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : h_loc_5373 ≤ h_arg_5174 + h_arg_929) (t₂ : h_arg_929 ≤ h_arg_794 + h_arg_10479)
    (l₁ : h_arg_5174 ≤ G * r₁) (l₂ : h_arg_10479 ≤ G * r₂) (hmid : h_arg_794 ≤ 5 * K.eval_append_rename_right 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.eval_append_rename_right 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (h_le_1636 : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.eval_append_rename_right 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : h_loc_5373 ≤ 3 * K.eval_append_rename_right 2 * K.J := by
  have h_loc_7132 := hN.scale_j_pos
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_div_pow_le (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.scaled_div_pow_le (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.prime_pow_pos 4).ne'
  have hlo_200 := hN.eventually_lambda_pos.ne'
  have hr₁' : 2 * (2 * K.eval_append_rename_right 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.eval_append_rename_right 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at h_le_1636
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have h_le_6143 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.re_quadratic_form_pos
    have := hN.eventually_lambda_pos
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) h_le_6143
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.eval_append_rename_right 3 * K.J := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    have := (hN.prime_pow_pos 3).ne'
    field_simp
    ring
  have hfin : 90 * K.eval_append_rename_right 3 * K.J + 5 * K.eval_append_rename_right 5 * K.J ≤ 3 * K.eval_append_rename_right 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 2) (j := 3) (by norm_num)) h_loc_7132.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_later_le_earlier (i := 2) (j := 5) (by norm_num)) h_loc_7132.le
    have h₄ := mul_pos (hN.scale_function_pos 2) h_loc_7132
    linarith
  linarith

end matrix_subgroup_condition

theorem core_conclusion_holds : core_conclusion_3 := by
  intro house nnreal_estimate measure_independence_eq finite_family_eq_1 finite_set_identity number_field_nnreal_spec nnreal_real_spec residue_finset_identity nat_bound_1 number_field_card_bound_1 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz h_linIndep_45 wed_100 hu h_arg_1683 h_loc_7537 hG₁ hG₂ hs
  obtain ⟨b₀, h_arg_6904, h_arg_11123, h_arg_11717⟩ := matrix_subgroup_condition.generator_label_unique h_linIndep_45
  have qua_113 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_arg_6904]
    · have h_integrable_5 : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ≠ l := fun h => hβ (h_arg_11717 β h)
      simp [hβ, h_integrable_5]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [qua_113 β]
    constructor
    · split_ifs <;> simp
    · simp
  have h_loc_15215 : is_profile_comparison s (0 : FilteredNilpotentGenerators dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [qua_113 b₀]; simp)⟩
  have mk := nnreal_estimate K hN
  obtain ⟨-, hframe⟩ := finite_family_eq_1 K
  have exists_bihomogeneous_coordinates := K.S.exists_bihomogeneous_coordinates
  obtain ⟨h_loc_4630, h_arg_3790, hne_103, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, Ari_102.PrimeLocalAnalysis.Loc (a.F α) := a.finite_index_condition_3.1
  have h_lt_421 := hN.re_quadratic_form_pos
  have h_loc_7132 := hN.scale_j_pos
  have valuation_condition_of_analytic_hypotheses : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.mul_pow_le_geometric_moment (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have h_lt_380 : 0 < K.k := by omega
  have h_loc_23798 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_380
  have h_loc_25069 : (K.k : ℝ) ≤ Real.exp K.prime_parameter_2 := hN.nodes.2.2.2.2.1
  have h_le_7718 : K.prime_parameter_2 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left h_loc_7132.le (hN.prime_pow_pos 12)
      (hN.base_pow_mono (i := 12) (j := 60) (by norm_num))
    linarith [hN.bounded_complexity_polynomial_locus.2.1, hN.bounded_complexity_polynomial_locus.2.2.1]
  have h_le_1139 : K.sig ≤ K.lam := by linarith [hN.sigma_bounds_in_terms_of_lambda.2, hN.eventually_lambda_pos]
  have h_loc_4117 := hN.one_le_signature
  have h_loc_5163 : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul h_loc_7537 h_le_1139 h_loc_4117.le h_lt_421.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact wed_100 (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have h_loc_13840 := exists_bihomogeneous_coordinates.len.le a.q (u ^ G₀)
  have h_loc_815 : ∀ X Y : A.M.Sub Unit,
      A.B.prime_pair_weight_2 a.q (u ^ G₀) X Y ≤ G₀ * log_residue_norm u * Con_101.rel X Y := by
    intro X Y
    rw [← h_arg_1683]
    exact (h_loc_13840 X Y huG).2
  have h_loc_4516 : ∀ z' : ι → K.C → ℤ, a.SmallRangeSequence z' → embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have h_le_2543 : 0 ≤ log_residue_norm u := (house u 0).1
  have h_mem_1226 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_loc_12155 : 3 * K.x ≤ a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply wed_100
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos h_mem_1226 (a.InvolutionPreservingRepresentation l)), Real.log_pow] at h₁
      exact hN.int_eq_zero_of_exp_bound hlt (by norm_num) h₁
    rw [h0]
    exact matrix_subgroup_condition.place_val_zero K
  have h_loc_9117 : K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [BlockMatrixModel.log_terms_le_fractional_powers, if_pos h_loc_12155, BlockMatrixModel.exists_common_exceptional_integer, if_pos rfl, sub_zero]
  let mixed_monomial_coordinate : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let padic_matrix_condition : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have lie_103 : ∀ v, padic_matrix_condition v ≠ 0 := fun v => by simp only [padic_matrix_condition]; omega
  by_cases ind_103 : ∃ v, -K.val (z l) = ((padic_matrix_condition v : ℤ) : A.Pol_101)
  ·
    obtain ⟨v, hv'⟩ := ind_103
    have h_loc_15598 : K.val (z l) = ((-(padic_matrix_condition v) : ℤ) : A.Pol_101) := by rw [Int.cast_neg, ← hv', neg_neg]
    have h_loc_18716 : log_residue_norm u ≤ K.prime_parameter_2 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 wed_100 hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 (-(padic_matrix_condition v)) K.prime_parameter_2 (by linarith [hN.bounded_complexity_polynomial_locus.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [padic_matrix_condition]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [h_loc_15598] at h₁ h₂
      linarith
    exact matrix_subgroup_condition.length_le_three_mul_scale hN (h_loc_815 _ _) (Nat.cast_nonneg G₀) h_loc_5163 h_le_2543 h_loc_18716
      (matrix_subgroup_condition.relative_measure_le_one _ _)
  simp only [not_exists] at ind_103
  have bounded_specialize_integer_variables : ∀ v, embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 2 (mixed_monomial_coordinate v) := by
    intro v l' I
    have h₁ := hz l' I
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.prime_parameter_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h_le_7718
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have h_loc_6107 : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l' * Real.exp (K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [h_loc_9117]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((mixed_monomial_coordinate v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [mixed_monomial_coordinate, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l' * Real.exp (K.log_terms_le_fractional_powers (a.InvolutionPreservingRepresentation l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have h_loc_20850 : ∀ v, K.val (mixed_monomial_coordinate v l) = K.val (z l) + ((padic_matrix_condition v : ℤ) : A.Pol_101) := by
    intro v
    simp only [mixed_monomial_coordinate, padic_matrix_condition, Pi.add_apply, Pi.single_eq_same]
    rw [matrix_subgroup_condition.has_value_at_add, matrix_subgroup_condition.sea_100]
  have positive_matrix_family_data : ∀ v, uniform_polynomial_criterion (permute_configuration (a.mv (mixed_monomial_coordinate v)) a.F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep (mixed_monomial_coordinate v)) a.F) K.π ∧
      weight_map_compatible (weight_coordinate_operator K dep (mixed_monomial_coordinate v)) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
        (weighted_incidence_operator (fun _ : Unit => ((b₀, false) : NormalizedWeightCoordinates dep)) (fun _ => (b₀, true))
          (fun _ => ((padic_matrix_condition v : ℤ) : A.Pol_101)) (normalized_weight_polynomial K dep z)) := by
    intro v
    refine ⟨a.polynomial_comparison_5 _ (bounded_specialize_integer_variables v), ?_⟩
    have hp := (hframe dep (mixed_monomial_coordinate v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [matrix_subgroup_condition.block_evaluation_uniqueness K h_arg_6904 h_arg_11717 z (mixed_monomial_coordinate v) _ (fun l' hl' => by
      simp [mixed_monomial_coordinate, Pi.single_eq_of_ne hl']) (h_loc_20850 v)]
  have intermediate_valuation_condition_holds_2 : weight_vector_condition (fun j : Fin n => G.wt dep s 0 (((b₀, false) : NormalizedWeightCoordinates dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : NormalizedWeightCoordinates dep), j)) := by
    have ho : G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀ < n := by rw [h_arg_11123]; exact hN.cast_index_pos
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : NormalizedWeightCoordinates dep), j)) =
        weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀) (0 + 1) := by
      funext j
      simp [G.wt, weighted_monomial_index, h_arg_11123, qua_113]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : NormalizedWeightCoordinates dep), j)) =
        weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension b₀) 0 := by
      funext j
      simp [G.wt, weighted_monomial_index, h_arg_11123]
    rw [e₁, e₀, matrix_subgroup_condition.weighted_monomial_index_eq_1 ho, matrix_subgroup_condition.weighted_monomial_index_eq_1 ho]
    exact transition_weight_succ_1 _ 0
  obtain ⟨C, hCD, h_arg_10977⟩ := number_field_nnreal_spec K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (normalized_weight_polynomial K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) padic_matrix_condition (fun v => a.mv (mixed_monomial_coordinate v)) (fun v => weight_coordinate_operator K dep (mixed_monomial_coordinate v))
    hloc (by simp) intermediate_valuation_condition_holds_2 (fun v w h => by simpa [padic_matrix_condition, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [padic_matrix_condition]
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_loc_4630 h_arg_3790 (fun P => (hframe dep z z).2.2.2.2.1 P) positive_matrix_family_data
  have h_loc_1131 : lie_hom_of_commutator (0 : A.Pol_101) ≤ 3 * K.J := by
    have := (house (0 : A.Pol_101) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have h_loc_2094 : ∀ v, (0 : A.Pol_101) ≠ ((padic_matrix_condition v : ℤ) : A.Pol_101) := fun v h => by
    have h' : ((padic_matrix_condition v : ℤ) : A.Pol_101) = 0 := h.symm
    exact lie_103 v (by exact_mod_cast h')
  have h_loc_3603 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_le_4085 : lie_hom_of_commutator (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.InvolutionPreservingRepresentation l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I :=
      fun I => by linarith [(hN.exceptional_integer_bounds I).2, hN.bounded_complexity_polynomial_locus.2.2.2.2.2, div_pos h_loc_7132 (hN.prime_pow_pos 12)]
    have hb := matrix_subgroup_condition.value_complexity_le house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [BlockMatrixModel.log_terms_le_fractional_powers, if_pos h_loc_12155] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos h_mem_1226 _)])
    have h₁ := (a.homogeneous_relation_matrix l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left h_loc_7132.le (by norm_num) hN.hundred_le_scale_1
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left h_loc_7132.le h_lt_421
        (by simpa using hN.base_pow_mono (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.scale_power_mul_succ_le
      have := hN.mul_pow_le_of_mul_le (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.hundred_le_scale_1]
    linarith
  have h_loc_5751 : log_residue_norm u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 wed_100 hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have h_loc_13689 := matrix_subgroup_condition.block_evaluation_uniqueness K h_arg_6904 h_arg_11717 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have h_loc_10136 := matrix_subgroup_condition.block_evaluation_uniqueness K h_arg_6904 h_arg_11717 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, matrix_subgroup_condition.place_val_zero, add_neg_cancel])
  have hlhs : lie_hom_of_commutator (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact h_le_4085
  have h_loc_6408 := h_arg_10977 0 h_loc_1131 h_loc_2094
  rw [h_loc_13689] at h_loc_6408
  have h_loc_6780 := h_arg_10977 (-K.val (z l)) hlhs ind_103
  rw [h_loc_10136] at h_loc_6780
  have h_exists_120 : ∀ β, s β ≤ (0 : FilteredNilpotentGenerators dep → ℝ≥0) β ∨
      Function.update z l 0 (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = (0 : ι → K.C → ℤ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) := by
    intro β
    by_cases hβ : G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have h_loc_5881 := finite_set_identity K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ h_exists_120 h_loc_6780
  have rk := measure_independence_eq K hN a.F (normalized_weight_polynomial K dep z)
  have submodule_dimension := measure_independence_eq K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have finite_evaluation_comparison := measure_independence_eq K hN a.F (normalized_weight_polynomial K dep 0)
  have h_loc_17370 := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at h_loc_17370
  have hlo_120 := rk.back (weight_coordinate_operator K dep z) (weight_coordinate_operator K dep (-z)) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.polynomial_comparison_5 z (h_loc_4516 z hz)) ((hframe dep z z).2.2.1) h_loc_17370 h_loc_6408
  have h_loc_16069 : (K.k : ℝ) * (2 * K.eval_append_rename_right 60) ≤ K.k * K.eval_append_rename_right 50 := by
    have h₁ := hN.hundred_mul_later_le_earlier (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.scale_function_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_loc_23798.le
  have h_loc_6346 : (K.k : ℝ) * (2 * K.eval_append_rename_right 60) ≤ K.k * K.eval_append_rename_right 52 := by
    have h₁ := hN.hundred_mul_later_le_earlier (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.scale_function_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_loc_23798.le
  have h_le_5239 : 2 ≤ K.Q ^ 10 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := nnreal_real_spec a hN shape K.k s 0 ((a.mv z)⁻¹ • C.exi_113 0) h_lt_380 hwk
    (submodule_dimension.mono _ _ _ _ _ _ _ _ hlo_120 h_loc_16069 (by norm_num) h_le_5239)
  rw [(mk.mv (a.mv z)⁻¹ (C.exi_113 0) h_loc_6408.1.1).1] at hHL
  have hce := hN.ceiling_scale_bounds
  obtain ⟨c, hc₁, hc₂, extension_size_le⟩ := exists_bihomogeneous_coordinates.has_100.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.eval_append_rename_right 4⌉₊)
    ((K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b - ((K.k * ⌈K.eval_append_rename_right 4⌉₊ : ℕ) : ℤ)) valuation_condition_of_analytic_hypotheses (neg_ne_zero.2 wed_100)
    (dvd_neg.2 hu) lie_103 ind_103 (Nat.mul_pos h_lt_380 hce.2.2.1)
  have h_loc_22266 : ∑ v, A.D (a.mv (mixed_monomial_coordinate v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [h_loc_22266] at extension_size_le
  have h_loc_10947 : (K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b - (K.k : ℤ) * (⌈K.eval_append_rename_right 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_le_3537 : c ≤ (K.k : ℤ) * V.norm_kronecker_eq_mul s 0 b := by
    push_cast at hc₂
    linarith
  have h_loc_21856 : (K.k : ℝ) * (V.norm_kronecker_eq_mul s 0 b : ℝ) - (K.k : ℝ) * (⌈K.eval_append_rename_right 4⌉₊ : ℝ) < c := by
    exact_mod_cast h_loc_10947
  have h_loc_19822 : (c : ℝ) ≤ (K.k : ℝ) * (V.norm_kronecker_eq_mul s 0 b : ℝ) := by exact_mod_cast h_le_3537
  have h_loc_17574 : -(⌈K.eval_append_rename_right 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b ∧
      (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b = ((c : ℝ) - K.k * V.norm_kronecker_eq_mul s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_loc_23798]
      linarith
    · rw [div_le_iff₀ h_loc_23798]
      linarith
  have h_loc_4863 : |(c : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 b| ≤ 2 * K.eval_append_rename_right 4 := by
    rw [abs_le]
    constructor <;> linarith [h_loc_17574.1, h_loc_17574.2, hce.2.1]
  have hw₁ := V.exists_group_factorization s 0 b
  have hw₂ := V.exists_group_factorization s 0 (b - g)
  have h_loc_7655 : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have h_loc_24425 : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.norm_kronecker_eq_mul s 0 (b - g)| ≤
      5 * K.eval_append_rename_right 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [h_loc_7655]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.one_le_eval_append_rename_right_of_le_sixty (i := 4) (by norm_num)
    constructor <;> linarith [h_loc_17574.1, h_loc_17574.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := residue_finset_identity a hN shape K.k 2 z s 0 (C.exi_113 0) c (V.norm_kronecker_eq_mul s 0 b) (2 * K.eval_append_rename_right 4) h_lt_380 h_loc_15215
    (rk.mono _ _ _ _ _ _ _ _ h_loc_6408 h_loc_6346 (by norm_num) le_rfl) h_loc_4863
  have ts₂ := residue_finset_identity a hN shape K.k 2 0 s 0 (C.exi_113 (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.norm_kronecker_eq_mul s 0 (b - g)) (5 * K.eval_append_rename_right 4) h_lt_380 h_loc_15215
    (finite_evaluation_comparison.mono _ _ _ _ _ _ _ _ h_loc_5881 h_loc_6346 (by norm_num) le_rfl) h_loc_24425
  rw [h_loc_7655] at ts₂
  have h_loc_20785 : a.SmallRangeSequence 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_loc_17037 := ((number_field_card_bound_1 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_loc_15215⟩).1
  have h_loc_9901 := ((number_field_card_bound_1 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_loc_20785, h_loc_15215⟩).1
  have h_le_8759 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.mul_pow_le_geometric_moment (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (nat_bound_1 a hN shape).2 _ _ _ _ _ _ _ h_loc_17037 ts₁ h_le_8759.1
  have h_le_1636 := (nat_bound_1 a hN shape).2 _ _ _ _ _ _ _ ts₂ h_loc_9901 h_le_8759.2
  have hmid := matrix_subgroup_condition.scale_separation_estimate_2 hN (by exact_mod_cast h_lt_380) (h_loc_13840 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 h_loc_23798.le) extension_size_le hHL hne_103
    hN.nodes.2.2.2.2.2.1
  have h_loc_14529 : (G₀ : ℝ) * log_residue_norm u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul h_loc_5163 h_loc_5751 h_le_2543 (mul_nonneg h_lt_421.le hN.eventually_lambda_pos.le)
  have hd₁ := Con_101.rel_le_controlled_product (V.val ⟨z, s, 0, b⟩) ((C.exi_113 0).step c)
  have hd₂ := Con_101.rel_le_controlled_product ((C.exi_113 (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact matrix_subgroup_condition.two_block_scale_estimate hN (exists_bihomogeneous_coordinates.len.exi_200 _ _ _ _ _ huG) (exists_bihomogeneous_coordinates.len.exi_200 _ _ _ _ _ huG)
    (h_loc_815 _ _) (h_loc_815 _ _) hmid h_loc_14529 (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _) hd₁ hd₂
    dA h_le_1636

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
