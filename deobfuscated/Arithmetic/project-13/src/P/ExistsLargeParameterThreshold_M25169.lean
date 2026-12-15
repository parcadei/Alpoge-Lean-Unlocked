import P.FiniteIndexData_M35784
import P.PlaceFactorEqCountPow_M59749

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module w_arith.translated_modular_norm w_arith.arithmetic_scheme_condition_1 w_arith.arithmetic_scheme_condition_1.LieWeightReduction
open scoped nonZeroDivisors

namespace finite_family_of_ideal_estimate

variable {F : Type} {ζ : Type} [Fintype ζ]

def exists_large_parameter_threshold (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem one_le_prod_max_abs (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem one_le_height_factor (f : F → ℝ) (z : ζ → F) : 1 ≤ exists_large_parameter_threshold f z := one_le_prod_max_abs _ f z

theorem parameter_threshold_pos (f : F → ℝ) (z : ζ → F) : 0 < exists_large_parameter_threshold f z := one_pos.trans_le (one_le_height_factor f z)

theorem coordinate_le_threshold (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ exists_large_parameter_threshold f z := by
  classical
  rw [exists_large_parameter_threshold, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (one_le_prod_max_abs _ f z)

theorem height_factor_eq_one_of_le_one {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : exists_large_parameter_threshold f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_threshold_eq_sum (f : F → ℝ) (z : ζ → F) : Real.log (exists_large_parameter_threshold f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem positive_log_eq_log_max {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def place_degree_bound (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem pow_to_nat_eq_max {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem place_power_eq_height_factor (z : ζ → F) (v : FinitePlace F) :
    finite_place_weight_1 v ^ place_degree_bound z v = exists_large_parameter_threshold v z := by
  rw [place_degree_bound, ← Finset.prod_pow_eq_pow_sum, exists_large_parameter_threshold]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [pow_to_nat_eq_max (fractional_ideal_norm_formula.one_lt_finite_place_weight v), ← fractional_ideal_norm_formula.place_factor_eq_count_pow v hz]

theorem place_degree_eq_zero_of_threshold_eq_one {z : ζ → F} {v : FinitePlace F} (h : exists_large_parameter_threshold v z = 1) :
    place_degree_bound z v = 0 := by
  by_contra eva_108
  have := one_lt_pow₀ (fractional_ideal_norm_formula.one_lt_finite_place_weight v) eva_108
  rw [place_power_eq_height_factor, h] at this
  exact lt_irrefl _ this

theorem exists_local_integral_chart (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v wed_100 => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at wed_100
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v wed_100 => ne_of_gt wed_100
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v wed_100 i => ?_⟩
  by_contra h
  exact wed_100 ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem exists_pos_nat_norm_ne_one_and_log_eq {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [fractional_ideal_norm_formula.ideal_count_le_principal_count one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have wed_100 := h (FinitePlace.mk v)
    rw [fractional_ideal_norm_formula.place_factor_eq_count_pow _ hx, FinitePlace.maximalIdeal_mk] at wed_100
    by_contra hlt
    have := one_lt_zpow₀ (fractional_ideal_norm_formula.one_lt_finite_place_weight (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem norm_embedding_le_mul_height_of_ne_zero {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_bound_of_power_estimate {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    lie_hom_of_commutator x ≤ ν := by
  rw [lie_hom_of_commutator, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (norm_embedding_le_mul_height_of_ne_zero (Real.exp_pos ν).le h))

theorem uni_100 {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * exists_large_parameter_threshold v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * exists_large_parameter_threshold w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ lie_hom_of_commutator n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        lie_hom_of_commutator (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (one_le_height_factor v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := exists_pos_nat_norm_ne_one_and_log_eq hfin
  have h_loc_13710 : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (coordinate_le_threshold v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => exists_pos_nat_norm_ne_one_and_log_eq (h_loc_13710 i)
  refine ⟨n, m, ?_, hn, log_bound_of_power_estimate hν fun w => ?_, fun i => ⟨by rw [hm, hn], log_bound_of_power_estimate hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (one_le_height_factor w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (coordinate_le_threshold w z i) (by positivity)).trans (hw w)

theorem exists_bounded_principal_multiple (hB : integral_basis_linear_independence_condition) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      degree_exponential_bound F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * degree_exponential_bound F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem ne_zero_of_positive_place_bounds {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem height_sum_bound (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (exists_large_parameter_threshold w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (exists_large_parameter_threshold w z) := by
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← h_loc_2456, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem mul_threshold_le_exp {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (exists_large_parameter_threshold w z))) (hc : c ≤ ν - Real.log M) : x * exists_large_parameter_threshold w z ≤
        Real.exp ν := by
  have he := parameter_threshold_pos w z
  calc x * exists_large_parameter_threshold w z ≤ M * Real.exp (c - Real.log (exists_large_parameter_threshold w z)) * exists_large_parameter_threshold w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem log_discriminant_nonneg_3 : 0 ≤ log_discriminant F := by
  rw [log_discriminant]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_six_le_three_log_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem degree_exponential_bound_pos_1 : 0 < degree_exponential_bound F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [degree_exponential_bound]
  positivity

theorem logarithmic_degree_growth_bound : Real.log (3 * degree_exponential_bound F) ≤ 2 * logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := log_discriminant_nonneg_3 (F := F)
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * degree_exponential_bound F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + log_discriminant F := by
    rw [degree_exponential_bound, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 has_matrix_derivative_at_ratio),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, logarithmic_field_height]
  nlinarith [log_six_le_three_log_two, mul_nonneg hl hr]

end finite_family_of_ideal_estimate

open finite_family_of_ideal_estimate in
theorem finite_family_of_ideal_bound : finite_family_of_ideal_estimate := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := exists_local_integral_chart z
  have h_loc_16384 : ∀ v ∉ T, exists_large_parameter_threshold (⇑v) z = 1 := fun v wed_100 => height_factor_eq_one_of_le_one (hT v wed_100)
  have hsupp : (Function.support fun v : FinitePlace F => (place_degree_bound z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v wed_100 => ?_
    by_contra h
    exact wed_100 (by simp [place_degree_eq_zero_of_threshold_eq_one (h_loc_16384 v h)])
  obtain ⟨I, h_iff_25, h_arg_13787⟩ := fractional_ideal_norm_eq_product F (fun v => (place_degree_bound z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * exists_large_parameter_threshold v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ finite_place_weight_1 v ^ (-(place_degree_bound z v : ℤ)) := (h_iff_25 a).1 ha v
    rw [zpow_neg, zpow_natCast, place_power_eq_height_factor] at h
    calc v a * exists_large_parameter_threshold v z ≤ (exists_large_parameter_threshold v z)⁻¹ * exists_large_parameter_threshold v z :=
          mul_le_mul_of_nonneg_right h (parameter_threshold_pos _ _).le
      _ = 1 := inv_mul_cancel₀ (parameter_threshold_pos _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have h_ne_zero_861 : 0 < A := by rw [hA, h_arg_13787]; exact Real.exp_pos _
  have h_le_7367 : Real.log A = ∑ v ∈ T, Real.log (exists_large_parameter_threshold v z) := by
    rw [hA, h_arg_13787, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, place_power_eq_height_factor]
    · intro v wed_100
      by_contra h
      exact wed_100 (by simp [place_degree_eq_zero_of_threshold_eq_one (h_loc_16384 v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (exists_large_parameter_threshold w z) :=
      ⟨_, rfl⟩
  have h_le_2133 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [h_le_7367, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => positive_log_eq_log_max (by positivity)
      · intro v wed_100
        by_contra h
        exact wed_100 (by
          show (v (z i)).posLog = 0
          rw [positive_log_eq_log_max (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [positive_log_eq_log_max (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_threshold_eq_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < degree_exponential_bound F := degree_exponential_bound_pos_1
  have h3μ : 0 < 3 * degree_exponential_bound F := by positivity
  have hcov := logarithmic_degree_growth_bound (F := F)
  have h_loc_6093 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * degree_exponential_bound F)) := by
    rw [← h_le_2133]
    have hsum : ∑ i, AbcStatement_1.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcStatement_1.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * degree_exponential_bound F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have h_loc_5653 : 0 ≤ ν := by
    have hfe : 0 ≤ logarithmic_field_height F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [logarithmic_field_height]
      linarith [log_discriminant_nonneg_3 (F := F)]
    have h_loc_19600 : 0 ≤ ∑ i, AbcStatement_1.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have h_le_4773 : c₀ ≤ ν - Real.log (3 * degree_exponential_bound F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have h_loc_11045 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (exists_large_parameter_threshold w z)) = Real.log A := by
    rw [height_sum_bound, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, h_arg_11670, h_mem_1062⟩ := exists_bounded_principal_multiple hB I (fun w => c₀ - Real.log (exists_large_parameter_threshold w z))
    (by rw [← hA, h_loc_11045, Real.exp_log h_ne_zero_861])
  have h_ne_zero_1074 : u₀ ≠ 0 := ne_zero_of_positive_place_bounds (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (h_mem_1062 w).1
  obtain ⟨n₀, m₀, h_arg_14184, hn₀, hl₀, hm₀⟩ := uni_100 hmem h_arg_11670 h_ne_zero_1074 h_loc_5653 fun w =>
    mul_threshold_le_exp h3μ (h_mem_1062 w).2 h_le_4773
  obtain ⟨u₁, h_arg_5658, hu₁⟩ := exists_bounded_principal_multiple hB I
      (fun w => ν - Real.log (3 * degree_exponential_bound F) - Real.log (exists_large_parameter_threshold w z))
    (by
      rw [← hA, height_sum_bound, ← hP, ← Real.exp_log h_ne_zero_861]
      exact Real.exp_le_exp.2 (by linarith))
  have h_ne_zero_345 : u₁ ≠ 0 := ne_zero_of_positive_place_bounds (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, h_lt_113, hn₁, hl₁, hm₁⟩ := uni_100 hmem h_arg_5658 h_ne_zero_345 h_loc_5653 fun w =>
    mul_threshold_le_exp h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨h_arg_14184, hl₀, hm₀⟩
    · exact ⟨h_lt_113, hl₁, hm₁⟩
  · intro v wed_100
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [height_factor_eq_one_of_le_one wed_100, Real.log_one, sub_zero] at h
    have hpos : 0 < degree_exponential_bound F * Real.exp (ν - Real.log (3 * degree_exponential_bound F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have exh_100 := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at exh_100
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        log_six_le_three_log_two
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr h_ne_zero_1074
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport h_ne_zero_1074).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v wed_100; simp [wed_100]
    have hTU : T ⊆ U := by rw [hU]; intro v wed_100; simp [wed_100]
    have height_bound_prod : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one h_ne_zero_1074
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v wed_100 => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 wed_100)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_ne_zero_1074).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_ne_zero_1074).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have h_mem_1310 : ∑ v ∈ U, Real.log (exists_large_parameter_threshold v z) = Real.log A := by
      rw [h_le_7367]
      refine (Finset.sum_subset hTU fun v _ wed_100 => ?_).symm
      rw [h_loc_16384 v wed_100, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * degree_exponential_bound F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * degree_exponential_bound F) + c₀) - Real.log (exists_large_parameter_threshold w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (h_mem_1062 w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr h_ne_zero_1074) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * degree_exponential_bound F) + Real.log A := by
            rw [height_sum_bound, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * exists_large_parameter_threshold v z) := by
          refine Finset.sum_congr rfl fun v wed_100 => ?_
          rw [height_factor_eq_one_of_le_one (hS v wed_100), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * exists_large_parameter_threshold v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (parameter_threshold_pos _ _)).le
              (hmem u₀ h_arg_11670 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (exists_large_parameter_threshold v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (parameter_threshold_pos _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * logarithmic_field_height F) := by
          rw [height_bound_prod, h_mem_1310, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end w_arith.AllDegreesForm_1.height_bound_with_error
