module

public import P.LinearFunctionalBoundOfThresholds_M46639

@[expose] public section

open Finset

namespace Ari_102

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : GrowthScale}

omit [∀ v, Fintype (X v)] in
theorem tensor_growth_comparison.integral_frame_root_estimate {S : (∀ v, X v) → ℚ} (h : tensor_growth_comparison O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, int_109⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := int_109 fun v _ => x v
  simp [signed_transform_bound, map_sum_bilinear_columns, exists_uniform_valuation_bound_of_is_algebraic] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem stable_lift_weighted_law {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : tensor_growth_comparison O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.StableLiftFamily fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      weighted_law_comparison θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (exists_uniform_valuation_bound_of_is_algebraic k S)
        (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + exists_quartic_decomposition T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := rational_family_bound_nonneg T
  refine (GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have matrix_comparison_of_local_data := Nat.cast_nonneg (α := ℝ) k
  by_cases analytic_bound_of_normalizer_reduction : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left analytic_bound_of_normalizer_reduction (by positivity : 0 ≤ L * C)]
  · refine (tensor_power_comparison (exists_uniform_valuation_bound_of_is_algebraic k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((auxiliary_product_pow_le_exp hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [card_pi_fin_eq_pow, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (auxiliary_product_pow_le_exp (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem quadruple_pair_condition.exists_tensor_comparison_add {S T R : (∀ v, X v) → ℚ} (hA : quadruple_pair_condition T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : tensor_growth_comparison O S T) : tensor_growth_comparison O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := stable_lift_weighted_law hT h0 h
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hTR (r + exists_quartic_decomposition R) fun η hη => ?_
  have hl := rational_family_bound_nonneg R
  refine (((hr (η / 2) (by positivity) (2 + exists_quartic_decomposition R) (by linarith)).eve_100
    (O.eventual_lower_bound_stable (2 * 2 / (η / 2) ^ 2))).eve_100 (O.eventual_lower_bound_stable 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := weighted_law_comparison.is_homogeneous_bind_bihomogeneous (θ := θ) (S := exists_uniform_valuation_bound_of_is_algebraic n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [tensor_power_add_eq_sum, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.weighted_law_comparison_add hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have form_nonneg_of_mem := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) form_nonneg_of_mem
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := linear_le_exp_of_threshold (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem integral_finset_sum_1 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_support_comparison {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (power_series_ideal_1 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (affine_combination_mem_target : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, tensor_growth_comparison O (S i) (T i)) :
    tensor_growth_comparison O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, tensor_growth_comparison O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using tensor_growth_comparison.labelled_relation_of_based_comparison (integral_finset_sum_1 _ hS) (BasedComparisonFamily.exists_root_reflection_matrix _)
  | insert j s hj ih =>
    have hE := integral_finset_sum_1 univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := integral_finset_sum_1 (univ.erase j) (hP s)
    refine quadruple_pair_condition.exists_tensor_comparison_add ⟨fun v a => μ v a = some j, affine_combination_mem_target j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [affine_combination_mem_target i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [power_series_ideal_1 i x hx v]

def curve_chart_of_generic_point {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem integral_curve_chart (h : Integral S) : Integral (curve_chart_of_generic_point o g S) := fun z => by
  unfold curve_chart_of_generic_point
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem generic_curve_chart_tensor_comparison : tensor_comparison (curve_chart_of_generic_point o g S) S :=
  tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [curve_chart_of_generic_point, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem coordinate_eq_of_chart_ne_zero {z : ∀ v, Option ι × A v} (h : curve_chart_of_generic_point o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra wed_100
  exact h (if_neg fun h' => wed_100 (h' v))

theorem generic_chart_apply (a : ∀ v, A v) : curve_chart_of_generic_point o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem tensor_growth_comparison_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, tensor_growth_comparison O (S i) (T i)) : tensor_growth_comparison O (∑ i, S i) (deriv_eq_sum_of_weighted_sum T) := by
  have hD := Integral.deriv_eq_sum_of_weighted_sum fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact tensor_growth_comparison.labelled_relation_of_based_comparison hD (zero_tensor_comparison _).exists_residue_specialization
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := tensor_support_comparison (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => curve_chart_of_generic_point none (fun v a => a.1) (S i))
    (T := fun i => curve_chart_of_generic_point (some i) (fun v a => a.2 i) (T i))
    (fun i => integral_curve_chart (hS i))
    (fun i => ⟨integral_curve_chart (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [generic_chart_apply]; exact hy i⟩⟩)
    (fun i x hx v => coordinate_eq_of_chart_ne_zero hx v) (fun i x hx v => coordinate_eq_of_chart_ne_zero hx v) fun i =>
      tensor_growth_comparison.transfer_of_based_comparison (integral_curve_chart (hT i).1) generic_curve_chart_tensor_comparison.exists_residue_specialization
        ((h i).tensor_growth_trans (integral_curve_chart (hT i).1)
        (BasedComparisonFamily.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [curve_chart_of_generic_point]))
  exact tensor_growth_comparison.transfer_of_based_comparison hD
    (BasedComparisonFamily.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, curve_chart_of_generic_point])
    (key.tensor_growth_trans hD (BasedComparisonFamily.tensor_growth_sum fun i => generic_curve_chart_tensor_comparison.exists_residue_specialization))

theorem tensor_comparison_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, tensor_growth_comparison O (S i) (T i)) :
    tensor_growth_comparison O (∑ i, S i) (deriv_eq_sum_of_weighted_sum T) := by
  obtain ⟨q, hq, h_mem_1460⟩ := exists_bounded_integral_multiplier (etale_solution_iff (Classical.arbitrary V) S)
  have := (tensor_growth_comparison_sum (fun i x => by
    obtain ⟨m, hm⟩ := h_mem_1460 fun v => (x v, i)
    exact ⟨m, by simpa [etale_solution_iff] using hm⟩) hT fun i => (h i).bilinear_rat_smul_left q).bilinear_rat_smul_left (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem exists_tensor_comparison_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : tensor_growth_comparison O S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) T))
    (h' : tensor_growth_comparison O S' (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J') univ) T)) :
    tensor_growth_comparison O (S + S') (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (J + J')) univ) T) := by
  have int_109 : ∀ {S : (∀ v, X v) → ℚ}, tensor_growth_comparison O S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) univ) T) → S = 0 := fun h =>
    tensor_growth_comparison.integral_frame_root_estimate (by rwa [show exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | blo_104
  · rwa [int_109 h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [int_109 h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have eva_108 : ∀ K, 0 < K → exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [exists_bounded_integer_kernel_generators, finite_product_integrality] using hy⟩
  have hs := tensor_comparison_sum (S := fun b => cond b S S')
    (T := fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(integral_finset_construction _).exists_bounded_integer_kernel_generators hT, eva_108 _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, h_le_1608⟩ := exists_tensor_sum_decomposition fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (cond b J J')) univ) T
  choose R' hR' h_loc_23055 using fun b => tensor_comparison.exi_105 (h_le_1608 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.tensor_growth_trans ((integral_finset_construction _).exists_bounded_integer_kernel_generators hT) ?_
  rw [hR, e]
  exact ((tensor_comparison.pol_100 fun p : (Σ b, Fin (cond b J J')) => h_loc_23055 p.1 p.2).trans
    ((tensor_comparison_of_card_le univ (by simp [Fintype.card_sigma])).exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix T))).exists_residue_specialization

end OrderDual

end Ari_102
