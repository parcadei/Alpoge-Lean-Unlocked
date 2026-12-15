module

public import P.PolynomialBackwardOrbitOfMatrix_M06294
public import P.FixedPairPhaseEstimate_M53358
public import P.RankSubadditive_M40615
public import P.MonomialMatrixApply_M34345
public import P.PairStepEqStepCeil_M56539
public import P.MonomialImageLeSupStep_M81807
public import P.MonomialImageLeStep_M79461

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1.IntegralIndexCriteria

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem le_nat_cast_iff_ceil_le (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem le_int_cast_iff_ceil_le (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem step_eq_sum_threshold_indicators (q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (0 : M.F) q).step a = deriv_eq_sum_of_weighted_sum fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [subspace_complexity_filtration, coordinate_filtration, IsCompleteFiltration.step_eq_1, Mri_100.shift_step, Mri_100.zero_step, sub_nonpos]

theorem zero_filtration_step_ceil (q : ℕ) (a : ℝ) :
    (subspace_complexity_filtration (0 : M.F) q).step a = (subspace_complexity_filtration (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_eq_sum_threshold_indicators, step_eq_sum_threshold_indicators]
  simp only [le_nat_cast_iff_ceil_le a]

theorem floor_pair_threshold_bound (κ : ℝ) (b local_pair_relation : ℕ) (θ x : ℝ) :
    matrix_polynomial_weight κ b local_pair_relation θ x = (((b : ℤ) * ⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold matrix_polynomial_weight
  push_cast
  ring

theorem complexity_step_eq_isup (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step a = ⨆ t ∈ {t | a ≤ matrix_polynomial_weight κ b local_pair_relation θ t}, (c.step t).exists_glued_residue_data g q := by
  simp only [level_polynomial_substitution, Mri_100.comp_step, FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1]

theorem substitution_step_ceiling (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step a = (level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [complexity_step_eq_isup, complexity_step_eq_isup]
  simp only [Set.mem_setOf_eq, floor_pair_threshold_bound, le_int_cast_iff_ceil_le a]

theorem filtration_step_ceiling (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b local_pair_relation : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step a = (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  IntegralStepSum.pair_step_eq_step_ceil (zero_filtration_step_ceil q) (substitution_step_ceiling c hg hκ b local_pair_relation θ q) a

theorem pair_decomposition_polynomial_estimate (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * local_pair_relation ≤ n) (hnq : n ≤ q) :
    pair_subspace_projection q local_pair_relation (n - 2 * local_pair_relation) (paired_model_subobject g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ)))) ≤
      (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
  have h_loc_8506 : κ ≠ 0 := hκ.ne'
  have h_lt_1018 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ matrix_polynomial_weight κ b local_pair_relation θ t → (c.step t).exists_glued_residue_data g q ≤ (level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step x := by
    intro t x hx
    rw [complexity_step_eq_isup]
    exact le_iSup₂_of_le t hx le_rfl
  have h_loc_14158 : ∀ x : ℝ, x < 0 → (level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h_loc_11137 := (c.exists_glued_residue_data g hg q).top
    simp only [FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1] at h_loc_11137
    rw [← h_loc_11137]
    exact iSup_le fun t => hxi t x (hx.le.trans (polynomial_matrix_weight_nonneg κ b local_pair_relation θ t))
  have h_loc_9611 : ∀ i ∈ pair_prime_index_set local_pair_relation b, i ≤ 2 * local_pair_relation ∧ matrix_polynomial_weight κ b local_pair_relation θ (κ * ((i : ℝ) - local_pair_relation - θ)) = i := by
    intro i hi
    simp only [pair_prime_index_set, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, valuation_condition_of_analytic_hypotheses⟩, rfl⟩ := hi
    have residue_matrix_finset_property : k * b ≤ 2 * local_pair_relation :=
      calc k * b ≤ (2 * local_pair_relation / b) * b := Nat.mul_le_mul_right _ valuation_condition_of_analytic_hypotheses
        _ ≤ 2 * local_pair_relation := Nat.div_mul_le_self _ _
    refine ⟨residue_matrix_finset_property, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (local_pair_relation : ℝ) := by exact_mod_cast residue_matrix_finset_property
    unfold matrix_polynomial_weight
    rw [mul_div_cancel_left₀ _ h_loc_8506]
    have h0 : ((k * b : ℕ) : ℝ) - local_pair_relation - θ + local_pair_relation + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff h_lt_1018.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ≤ (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
    show _ ≤ (subspace_complexity_filtration (0 : M.F) q ⊞₂ level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step (n : ℝ)
    rw [Mri_100.sum_step_eq_finset_sup]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_loc_14158 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ pair_prime_index_set local_pair_relation b, ((c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g i).map
      (rectangular_polynomial_matrix ((X : K[X]) ^ (n - i)) i q) ≤ (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_inv_two_mul_i_le_one, hri⟩ := h_loc_9611 i hi
    have combine_arithmetic_bounds : i ≤ n := norm_inv_two_mul_i_le_one.trans hn
    have blo_104 := FiltrationSubspaces.monomial_image_le_sup_step (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) hg combine_arithmetic_bounds hnq
    have hC := FilteredPolynomialMatrices.monomial_image_le_step ((c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g i) (n - i) q
    have h_ne_zero_1173 : (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ≤ (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (subspace_complexity_filtration (0 : M.F) q).anti (by push_cast [combine_arithmetic_bounds]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q ⊓ (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ) := by
      show _ ≤ (subspace_complexity_filtration (0 : M.F) q ⊞₂ level_polynomial_substitution c g hg hκ b local_pair_relation θ q).step (n : ℝ)
      rw [Mri_100.sum_step_eq_finset_sup]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [combine_arithmetic_bounds]
      linarith
    calc _ ≤ ((subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q) ⊓
          (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (blo_104.trans (le_of_eq (sup_comm _ _))) hC
      _ = (subspace_complexity_filtration (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))).exists_glued_residue_data g q ⊓
          (subspace_complexity_filtration (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ h_ne_zero_1173
      _ ≤ _ := sup_le hU hJC
  unfold pair_subspace_projection
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [int_102.Sub.map_le_iff_le_comap_1]
  unfold paired_model_subobject
  refine iSup₂_le fun i hi => ?_
  have norm_inv_two_mul_i_le_one := (h_loc_9611 i hi).1
  rw [← int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.ring_map_comp_compatible,
    PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * local_pair_relation + (2 * local_pair_relation - i) = n - i by omega]
  exact hV i hi


theorem valuation_sub_inf_le {L : Type*} [CompleteValuedLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ Con_101.is_term_conditional_prod Z Y := by
  have m := Con_101.sym_101 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := Con_101.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := Con_101.strict.monotone inf_le_left
  unfold Con_101.is_term_conditional_prod
  linarith

theorem eq_of_mem_unit_intervals {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1.IntegralIndexCriteria

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone MeasureTheory ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial.ArithmeticHypotheses

variable {K : Type} [Field K] {M : Fin_101.{0} K}

open IntegralIndexCriteria in
theorem fixed_pair_estimate (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    {z : M.F} (hz : is_bounded_integral_filtration z local_pair_relation) {q : ℕ} (hq : 2 * local_pair_relation ≤ q) :
    ((q : ℝ) - (2 * local_pair_relation : ℕ)) * model_sequence_weight_1 g local_pair_relation b (satisfying_model_sequence c κ local_pair_relation θ) z ≤
      √(q : ℝ) * dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q) := by
  show ((q : ℝ) - (2 * local_pair_relation : ℕ)) * model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤ _
  classical
  have h_loc_9611 : ∀ n : ℕ, 2 * local_pair_relation ≤ n → n ≤ q →
      model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := valuation_sub_inf_le (Z := (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ))
      (pair_decomposition_polynomial_estimate c hg hκ hb θ hn hnq)
    rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier] at h
    have hc := local_pair_rank_difference (M := M) (k := n - 2 * local_pair_relation) (q := q) (by omega)
      (paired_model_subobject g local_pair_relation b fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (exists_common_integral_basis z local_pair_relation)
    rw [← local_pair_basis_comparison hz hn hnq] at hc
    unfold model_sequence_weight_1
    linarith
  have hint := Mri_100.integrable_step_distance_bound (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step a) =
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [shifted_filtration_step_ceil hz q a, filtration_step_ceiling c hg hκ b local_pair_relation θ q a, hc, Int.cast_natCast]
  have h_loc_8839 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step a) =
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step a) :=
    fun a => sub_nonneg.2 (Con_101.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * local_pair_relation) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (eq_of_mem_unit_intervals ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * local_pair_relation) q,
      Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ)) ≤
        ∫ a, Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step a) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_loc_8839 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * local_pair_relation) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * local_pair_relation : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hei_109 : ((q : ℝ) - (2 * local_pair_relation : ℕ)) * model_sequence_weight_1 g local_pair_relation b (fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * local_pair_relation) q,
        Con_101.is_term_conditional_prod ((subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q).step (n : ℝ)) ((matrix_submodule_filtration c g hg hκ b local_pair_relation θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_loc_9611 n (by omega) hn.2
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (M.Sub (Fin q)) = q := by
    rw [Fin_101.paired_diagonal_sub_eq, hM]
    simp
  calc _ ≤ _ := hei_109
    _ ≤ _ := hsum
    _ ≤ √(Ari_102.paired_integrals_eq_diagonal (M.Sub (Fin q))) * dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (matrix_submodule_filtration c g hg hκ b local_pair_relation θ q) := hint.2
    _ = _ := by rw [h_loc_18941]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1
