module

public import P.BilinearOperationBound_M26065
public import P.LatticePointHeightEstimate_M82320
public import P.ProjectiveValueComparison_M47090
public import P.PairingResidueWeights_M05742
public import P.FiniteIndexBoundsMono_M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private lemma interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → a ≤ b := by
    intro a b ha hb
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_condition.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.inv_sq_pos.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma ball_weight_sequence_of_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀)
    (j : ℕ) : ball_weight_sequence g f j μ = if j < f i₀ then 1 else 0 := by
  unfold ball_weight_sequence
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i := fun h => eva_108 (interval_index_unique_1 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma ball_weight_sequence_of_not_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (j : ℕ) :
    ball_weight_sequence g f j μ = 0 := by
  unfold ball_weight_sequence
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma ball_scale_eq_of_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    ball_scale_bound_1 g f μ = f i₀ := by
  unfold ball_scale_bound_1
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i := fun h => eva_108 (interval_index_unique_1 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma ball_scale_zero_of_not_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ball_scale_bound_1 g f μ = 0 := by
  unfold ball_scale_bound_1
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma ball_scale_transform_eq_weight (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : IsSaturated_1.algebraic_independent_of_adjoin_eq_top (ball_scale_bound_1 g f) = ball_weight_sequence g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [ball_weight_sequence_of_mem hi₀ hμ, IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_eq_of_mem hi₀ hμ]
  · push Not at h
    rw [ball_weight_sequence_of_not_mem h, IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_zero_of_not_mem h]
    simp

private lemma ball_weight_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : ball_weight_sequence g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [ball_weight_sequence_of_mem hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
    rw [ball_weight_sequence_of_not_mem h]
    exact zero_le_one

private lemma nonnegative_ball_weight_sequence (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : nonnegative_function_family_bound n (ball_weight_sequence g f) := by
  refine ⟨fun j => ?_, ⟨1, ball_weight_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ball_weight_sequence
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.tendsto_centered_value_log i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold ball_weight_sequence
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold ball_weight_sequence
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma prime_power_uniformization_bound {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : RationalUltrascale} {τ' : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp h_arg_1564 : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : siegel_scale_estimate sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E → c • yp P E = h_arg_1564 P E) :
    siegel_scale_estimate sc τ' (Inv_100.smul c y) h_arg_1564 e' := by
  intro X hX
  have hM := h X hX
  unfold indexed_polynomial_family_parameter_condition.hol_101 at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.map_105 P (c • y.Y X)) ((w.core P).exi_102 (c • yp P E)) ≤ e'
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Core.map_nnreal_smul, MetricCone.dist_smul_smul]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma neg_mul_error_step_le {sc : RationalUltrascale} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 17 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with h_arg_1444
  have hx0 : 0 < x := Real.rpow_pos_of_pos adj_101 _
  have h_loc_6446 : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow adj_101.le (by norm_num)
  have abv_100 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg adj_101.le, h_arg_1444]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, h_arg_1444, ← Real.rpow_mul_natCast adj_101.le]
    norm_num
  rw [h5, abv_100]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [h_loc_6446] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have h_le_4468 : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left h_le_4468 hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma int_cast_ne_of_small_diff {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have eva_108 : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd eva_108 ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma three_residues_injective {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine int_cast_ne_of_small_diff hP (zero_one_two_injective.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma uniform_ball_weight_estimate {w : com_125.FlatUltrafilterModel} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ)
    (pairing_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (complex_period_condition.extended_residue_parameter (w := w) P n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) (fun i => marked_fiber_weight_1 k (marked_fiber_triple i))
          (fun _ _ => ball_weight_sequence g f) E) (complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0))) = ultrafilter_prime_weight (w := w) n ϖ m k g f P E := by
  have int_109 : siegel_uniformization_1 (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (uniform_fibers_of_equiv e)
  have outside_exceptional_primes : ∀ i : Fin 3, complex_period_condition.extended_residue_parameter (w := w) P n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i))
      (fun i => marked_fiber_weight_1 k (marked_fiber_triple i)) (fun _ _ => ball_weight_sequence g f) E
        (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      optional_residue_weight (w.sys P hP) n ((ϖ * bounded_weighted_family_estimate (marked_fiber_triple i)) • complex_period_condition.sign_order_of_weights (marked_fiber_weight_1 k (marked_fiber_triple i)) (fun _ => ball_weight_sequence g f) ())
        (fun o l => E o ((), l)) (marked_fiber_triple i) := by
    intro i
    have hex : ∃ j, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold complex_period_condition.extended_residue_parameter
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [three_residues_injective hP _ _ hex.choose_spec]
    unfold complex_period_condition.marked_fiber_observable
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, finset_sum_character_singleton]
    have hT : sign_order_condition_1 n (complex_period_condition.sign_order_of_weights (marked_fiber_weight_1 k (marked_fiber_triple i)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) ()) :=
      fun l => family_bound_smul_of_le (nonnegative_ball_weight_sequence g pairing_neg_left) _
    rw [PrimeMeasureTheory.optional_residue_weight_smul (w.sys P hP) hT _ int_109]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold ultrafilter_prime_weight
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold IsSaturated_1.exists_congruent_factor
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have h_loc_4613 : (Finset.univ.image fun i : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, Fin.exists_fin_succ, eq_comm]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0) = OnePoint.infty := by simp [complex_period_condition.projective_reduction_1]
  have hn3 : IsSaturated_1.projective_residue_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [IsSaturated_1.projective_residue_finset, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h0 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  rw [h_loc_4613, exists_ad_nilpotent_eigenvector_of_row_pairings, hn3, h0]
  refine complex_period_condition.projective_value_comparison (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) none := OnePoint.coe_ne_infty _
    have power_growth_estimate_of_le_pow : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact int_cast_ne_of_small_diff hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, outside_exceptional_primes 2]
    simp only [IsSaturated_1.theta_triple_profile, n1, power_growth_estimate_of_le_pow, ↓reduceIte]
    have h_loc_11017 : (ϖ * bounded_weighted_family_estimate (marked_fiber_triple 2)) • complex_period_condition.sign_order_of_weights (marked_fiber_weight_1 k (marked_fiber_triple 2)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) () =
        ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (ball_scale_bound_1 g f) := by
      funext l j μ
      simp [complex_period_condition.sign_order_of_weights, IsSaturated_1.sign_order_data_of_coefficients, ball_scale_transform_eq_weight, marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_loc_11017 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    have n1 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (-2)) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) none := OnePoint.coe_ne_infty _
    have power_growth_estimate_of_le_pow : ((-2 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (-2)) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rw [e1, outside_exceptional_primes 1]
    simp only [IsSaturated_1.theta_triple_profile, n1, power_growth_estimate_of_le_pow, ↓reduceIte]
    have h_loc_11017 : (ϖ * bounded_weighted_family_estimate (marked_fiber_triple 1)) • complex_period_condition.sign_order_of_weights (marked_fiber_weight_1 k (marked_fiber_triple 1)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) () =
        ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (ball_scale_bound_1 g f) := by
      funext l j μ
      simp [complex_period_condition.sign_order_of_weights, IsSaturated_1.sign_order_data_of_coefficients, ball_scale_transform_eq_weight, marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_loc_11017 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rw [e0, outside_exceptional_primes 0]
    simp only [IsSaturated_1.theta_triple_profile, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, ↓reduceIte]
    have h_loc_11017 : (ϖ * bounded_weighted_family_estimate (marked_fiber_triple 0)) • complex_period_condition.sign_order_of_weights (marked_fiber_weight_1 k (marked_fiber_triple 0)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) () =
        ϖ • IsSaturated_1.sign_order_data_of_coefficients (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (ball_scale_bound_1 g f) := by
      funext l j μ
      simp [complex_period_condition.sign_order_of_weights, IsSaturated_1.sign_order_data_of_coefficients, ball_scale_transform_eq_weight, marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_loc_11017 ▸ rfl

theorem exists_scale_exponent_1 : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.InvariantPairApproximation sc q (ball_weight_sequence g f),
      siegel_scale_estimate sc (sc.τ / sc.T) (modular_invariant_family m k J q' ϖ R) (ultrafilter_prime_weight sc.n ϖ m k g f) (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_loc_2635 h_mem_1191 aev_102 h_le_4697 Θ r m k hm uniform_intermediate_valuation_condition_1 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_mem_2083 hη ϖ i₀ hi₀ hϖ f pairing_neg_left hf R h_loc_5993 h_loc_19021
    q q' _ _ hlo_172 exh_100 hq' J
  obtain ⟨-, hK, h_le_5467, h_loc_22088, -⟩ := h_loc_2635
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_5806 (by norm_num)
        _ ≤ sc.T := theta_pow_le_scale_1
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_loc_13302 : (m : ℝ) + k = r := by exact_mod_cast uniform_intermediate_valuation_condition_1
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 (by norm_num)) h_loc_22088
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_le_2881 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_condition.le h_le_5400
  have h_le_3822 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have h_loc_10516 : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have h_lt_46 : (0 : ℝ) < ϖ := by linarith
  have h_loc_8597 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have h_le_7712 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_loc_8597 g.inv_sq_pos.le)) h_le_5467
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left h_le_7712 g.beta_condition.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_loc_8098 (by norm_num)
      _ ≤ sc.G := h_mem_1191
  have h_le_7745 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_lt_46]
    linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) h_le_4697
  have h_loc_16964 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_loc_16964
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr h_loc_16964 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hlo_172
  have h_loc_3603 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) + m + marked_fiber_weight_1 k (marked_fiber_triple i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), marked_fiber_triple i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [marked_fiber_triple] at h <;> subst h <;> norm_num
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have log_height_le_of_size_bound : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (m + 1) => q') (marked_fiber_triple i)
      (marked_fiber_weight_1 k (marked_fiber_triple i)) (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (m + 1) => q) (marked_fiber_weight_1 k (marked_fiber_triple i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun i =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate aev_102 (marked_fiber_triple i) (hnd i) (marked_fiber_weight_1 k (marked_fiber_triple i)) (bounded_weighted_family_estimate (marked_fiber_triple i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => exh_100) hnm) h_le_7745
  have h5 := complex_period_condition.lattice_point_height_estimate (w := w) (Φ := Unit) (r := m) aev_102 zero_one_two_injective (by norm_num) h3s exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound ϖ h_le_3822 h_loc_12198
    R h_loc_19021 hΛ marked_fiber_triple hnd (fun i => bounded_weighted_family_estimate (marked_fiber_triple i)) (fun i => marked_fiber_weight_1 k (marked_fiber_triple i)) hc
    (g := fun _ _ => ball_weight_sequence g f) (fun _ _ => nonnegative_ball_weight_sequence g pairing_neg_left) (fun _ _ => ball_weight_le_one g f) hnm
    (Q := fun _ _ => q) (fun _ _ => h_loc_3603) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have abv_100 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧ 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; constructor <;> positivity
  refine prime_power_uniformization_bound 3 h5 (by norm_num) (by linarith [abv_100.1, abv_100.2]) ?_ ?_
  · have := neg_mul_error_step_le aev_102.1
    push_cast
    linarith [abv_100.1]
  · intro P h_loc_14536 E hE
    exact uniform_ball_weight_estimate sc.n ϖ m k g f pairing_neg_left P (sc.ω.seven_le_mem P h_loc_14536) E hE

end ExtendedRiemannHypothesis_1.Full_1
