module

public import P.LinearFunctionalBoundOfThresholds_M46639

@[expose] public section

open Finset

namespace Ari_102

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O : GrowthScale}

omit [∀ v, Fintype (X v)] in
theorem tensor_growth_comparison.integral_frame_root_estimate {S : (∀ v, X v) → ℚ} (h : tensor_growth_comparison O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx' : (S x : ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, int_109⟩ := hf 1 le_rfl (n + 1) (hn.trans (by simp)) (1 / 2 / (S x : ℝ) ^ (n + 1))
  have hlo_148 : exists_uniform_valuation_bound_of_is_algebraic (n + 1) (0 : (∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic]
  have hz := int_109 fun v _ => x v
  have he : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) < 1 / 2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [hlo_148] at hz
  simp only [signed_transform_bound, map_sum_bilinear_columns, mul_zero, exists_uniform_valuation_bound_of_is_algebraic, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁' : (Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v : ℤ) : ℝ) < 1 by linarith)
  have h₂' : 0 < Z fun v _ => x v := by exact_mod_cast (show (0 : ℝ) < (Z fun v _ => x v : ℤ) by linarith)
  omega

namespace OrderDual

variable [Nonempty V]

theorem stable_lift_weighted_law {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : tensor_growth_comparison O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.StableLiftFamily fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      weighted_law_comparison θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := rational_family_bound_nonneg T
  refine ⟨r + exists_quartic_decomposition T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set K := 1 + c / η with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n : ℝ) (K * k) with hn | hn
  · have hn' : (n : ℝ) ≤ K * L * k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L * C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (tensor_power_comparison _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((auxiliary_product_pow_le_exp ht k).trans (by gcongr; linarith))
    rw [card_pi_fin_eq_pow, Nat.cast_pow]
    refine (auxiliary_product_pow_le_exp hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2 : η * (K * k) = η * k + c * k := by rw [hK]; field_simp
    nlinarith

theorem quadruple_pair_condition.exists_tensor_comparison_add {S T R : (∀ v, X v) → ℚ} (hA : quadruple_pair_condition T R) (hT : Integral T) (h0 : T ≠ 0) (hR : Integral R)
    (hTR : Integral (T + R)) (h : tensor_growth_comparison O S T) : tensor_growth_comparison O (S + R) (T + R) := by
  obtain ⟨r, h⟩ := stable_lift_weighted_law hT h0 h
  have hρ := rational_family_bound_nonneg R
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hTR (r + exists_quartic_decomposition R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2 + exists_quartic_decomposition R) (by linarith)).eve_100
    ((O.eventual_lower_bound_stable 1).eve_100 (O.eventual_lower_bound_stable (2 * 2 / (η / 2) ^ 2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := weighted_law_comparison.is_homogeneous_bind_bihomogeneous (θ := θ) (acc := 0) (S := exists_uniform_valuation_bound_of_is_algebraic n (S + R)) (W := 0) (S' := fun k : Fin (n + 1) => linear_functional_bound_of_thresholds n k S R)
    (c := fun _ => θ) (fun x => by simp [tensor_power_add_eq_sum, mul_sum])
    fun k => hA.weighted_law_comparison_add hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1 : (n : ℝ) + 1 ≤ Real.exp (η / 2 * n) := le_trans (by linarith) (linear_le_exp_of_threshold (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem integral_finset_sum_1 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_support_comparison {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι) (hS : ∀ i, Integral (S i))
    (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (power_series_ideal_1 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (affine_combination_mem_target : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, tensor_growth_comparison O (S i) (T i)) :
    tensor_growth_comparison O (∑ i, S i) (∑ i, T i) := by
  have hint : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key : ∀ s : Finset ι, tensor_growth_comparison O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact tensor_growth_comparison.labelled_relation_of_based_comparison (integral_finset_sum_1 _ (hint _)) (by simpa using BasedComparisonFamily.exists_root_reflection_matrix _)
    | insert j s hj ih =>
      refine ih.trans (integral_finset_sum_1 _ (hint _)) ?_
      have h_mem_588 : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := integral_finset_sum_1 univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_mem_588] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, h_mem_588,
        piecewise_eq_of_notMem _ _ _ hj]
      refine quadruple_pair_condition.exists_tensor_comparison_add ⟨fun v x => μ v x = some j, affine_combination_mem_target j, fun x hx v wed_100 => ?_⟩ (hT j).1 (hT j).2
        (integral_finset_sum_1 _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((affine_combination_mem_target i x hx v).symm.trans wed_100))
      · exact Option.some_ne_none j (wed_100.symm.trans (power_series_ideal_1 i x hx v))
  simpa using key univ

def curve_chart_of_generic_point {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ) (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v} {S : (∀ v, X v) → ℚ}

theorem generic_curve_chart_tensor_comparison : tensor_comparison (curve_chart_of_generic_point o g S) S :=
  tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [curve_chart_of_generic_point, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem coordinate_eq_of_chart_ne_zero {z : ∀ v, Option ι × A v} (h : curve_chart_of_generic_point o g S z ≠ 0) (v : V) : (z v).1 = o :=
  by_contra fun wed_100 => h (ite_eq_right fun szp_100 => wed_100 (szp_100 v))

theorem generic_chart_apply (a : ∀ v, A v) : curve_chart_of_generic_point o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end

theorem tensor_growth_comparison_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, tensor_growth_comparison O (S i) (T i)) : tensor_growth_comparison O (∑ i, S i) (deriv_eq_sum_of_weighted_sum T) := by
  have hD : Integral (deriv_eq_sum_of_weighted_sum T) := Integral.deriv_eq_sum_of_weighted_sum fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact tensor_growth_comparison.labelled_relation_of_based_comparison hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => curve_chart_of_generic_point none (fun _ a => a.1) (S i)
  let T' : ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => curve_chart_of_generic_point (some i) (fun _ a => a.2 i) (T i)
  have hT' : ∀ i, Integral (T' i) := fun i => generic_curve_chart_tensor_comparison.finite_monomial_family_bound (hT i).1
  have back : ∀ i, BasedComparisonFamily (T i) (T' i) := fun i =>
    BasedComparisonFamily.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', generic_chart_apply, Function.update_self]
  have main : tensor_growth_comparison O (∑ i, S' i) (∑ i, T' i) :=
    tensor_support_comparison (fun _ z => z.1) (fun i => generic_curve_chart_tensor_comparison.finite_monomial_family_bound (hS i))
      (fun i => ⟨hT' i, (back i).local_factor_congruence (hT i).2⟩) (fun _ _ => coordinate_eq_of_chart_ne_zero) (fun _ _ => coordinate_eq_of_chart_ne_zero)
      fun i => ((h i).tensor_growth_trans (hT' i) (back i)).transfer_of_based_comparison (hT' i) generic_curve_chart_tensor_comparison.exists_residue_specialization
  refine (main.tensor_growth_trans hD (BasedComparisonFamily.tensor_growth_sum fun i => generic_curve_chart_tensor_comparison.exists_residue_specialization)).transfer_of_based_comparison hD ?_
  refine BasedComparisonFamily.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', generic_chart_apply]

theorem tensor_comparison_sum {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, tensor_growth_comparison O (S i) (T i)) :
    tensor_growth_comparison O (∑ i, S i) (deriv_eq_sum_of_weighted_sum T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := exists_bounded_integral_multiplier (etale_solution_iff u S)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have := (tensor_growth_comparison_sum (S := fun i => (q : ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).bilinear_rat_smul_left q).bilinear_rat_smul_left (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this

theorem exists_tensor_comparison_add {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T) (h0 : T ≠ 0)
    (h : tensor_growth_comparison O S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) T)) (h' : tensor_growth_comparison O S' (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J') univ) T)) :
    tensor_growth_comparison O (S + S') (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin (J + J')) univ) T) := by
  have zero : ∀ {R : (∀ v, X v) → ℚ}, tensor_growth_comparison O R (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) univ) T) → R = 0 := fun hR =>
    tensor_growth_comparison.integral_frame_root_estimate (Subsingleton.elim (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A : Bool → Type := fun b => Fin (cond b J J' + 1)
  have hsum := tensor_comparison_sum (S := fun b => cond b S S') (T := fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := A b) univ) T)
    (fun b => ⟨(integral_finset_construction _).exists_bounded_integer_kernel_generators hT, siegel_product_ne_zero (finite_assignment_bound _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.tensor_growth_trans ((integral_finset_construction _).exists_bounded_integer_kernel_generators hT) (tensor_comparison.exists_residue_specialization ?_)
  obtain ⟨D, hD, hres⟩ := exists_tensor_sum_decomposition fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := A b) (univ : Finset V)) T
  choose R hR hRT using fun b => (hres b).exi_105
  have hsplit : deriv_eq_sum_of_weighted_sum (fun b => exists_bounded_integer_kernel_generators (finite_product_integrality (A := A b) (univ : Finset V)) T) = ∑ p : Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (tensor_comparison.pol_100 fun p : Σ b, A b => hRT p.1 p.2).trans ((tensor_comparison_of_card_le univ (by simp [A])).exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix T))

end OrderDual

end Ari_102
