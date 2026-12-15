module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Filter w_arith.V.weighted_order_bound

namespace prime_abs_condition

theorem etale_solution_extension_eq (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (N : ℝ) (w : Option Nat.Primes) :
    etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N = w.elim N fun _ => 1 := by
  obtain ⟨com_102, hna, -⟩ := exists_finsupp_finite_place_exponents
  cases w with
  | some q => simp [etale_solution_of_coarsening, hna q]
  | none =>
    unfold etale_solution_of_coarsening
    split_ifs with h
    · have h2 := h 1 1
      simp only [com_102, rational_place_norm, Option.elim] at h2
      norm_num at h2
    · rfl

theorem bound_pos_1 (𝒮 : SmoothHomogeneousPresentation) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem log_mul_le_of_factorial_bound (𝒮 : SmoothHomogeneousPresentation) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem sum_log_block_bounds_le (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (𝒮 : SmoothHomogeneousPresentation) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ rational_place_norm w z * a w ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have h_loc_7789 := exists_finsupp_finite_place_exponents
  obtain ⟨com_102, -, height_bound_prod⟩ := exists_finsupp_finite_place_exponents
  obtain ⟨coordinate_height_bound_one, hz2, -⟩ := height_bound_prod z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ coordinate_height_bound_one.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have mul_vec_eq_zero_of_det_ne_zero : coordinate_height_bound_one.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have spe_100 : ∑ w ∈ S, Real.log (rational_place_norm w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub coordinate_height_bound_one).trans (Finset.coe_subset.2 mul_vec_eq_zero_of_det_ne_zero))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have finite_prime_condition_of_max_valuation_diff : ∑ w ∈ S, Real.log (etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [etale_solution_extension_eq h_loc_7789]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [etale_solution_extension_eq h_loc_7789]
  have integral_polynomial_hypothesis_of_aux_conditions : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_mul_le_of_factorial_bound]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_mul_le_of_factorial_bound]
  have loc : ∀ w, Real.log (rational_place_norm w z) + Real.log (a w) ≤
      Real.log (etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < rational_place_norm w z := by rw [← com_102]; exact (exists_alg_closed_valuation_extension w).pos hz
    have hb := bound_pos_1 𝒮 μ i w
    have hl : 0 < rational_place_norm w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions] at hsum
  rw [e1, e2]
  linarith

end prime_abs_condition

open prime_abs_condition in
theorem prime_absolute_value_condition_holds_2 : prime_abs_of_extension_laws := by
  intro values exists_finsupp_finite_place_exponents 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have eva_108 := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have blo_104 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, eva_108, blo_104] with i ⟨h1, h2, h3⟩ hi hJi
    have := sum_log_block_bounds_le exists_finsupp_finite_place_exponents 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
