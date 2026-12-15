module
public import P.DerivationExtensionCriterion_M12791
import P.SumLogBlockBoundsLe_M75074

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.is_surjective_mod_prime

private theorem bound_pos_2 (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem log_bound_eq_option_elim (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem log_sum_comparison (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      rational_place_norm w z * a w ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have h_loc_7789 := exists_finsupp_finite_place_exponents
  obtain ⟨com_102, -, height_bound_prod⟩ := exists_finsupp_finite_place_exponents
  obtain ⟨coordinate_height_bound_one, hz2, -⟩ := height_bound_prod z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ coordinate_height_bound_one.toFinset) with hS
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
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub coordinate_height_bound_one).trans (Finset.coe_subset.2 mul_vec_eq_zero_of_det_ne_zero))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have finite_prime_condition_of_max_valuation_diff : ∑ w ∈ S, Real.log (etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [prime_abs_condition.etale_solution_extension_eq h_loc_7789]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [prime_abs_condition.etale_solution_extension_eq h_loc_7789]
  have integral_polynomial_hypothesis_of_aux_conditions : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_bound_eq_option_elim]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_bound_eq_option_elim]
  have loc : ∀ w, Real.log (rational_place_norm w z) + Real.log (a w) ≤
      Real.log (etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < rational_place_norm w z := by rw [← com_102]; exact (exists_alg_closed_valuation_extension w).pos hz
    have hb := bound_pos_2 Λ w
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

theorem prime_abs_of_integrality_and_extension_laws : prime_abs_of_extension_laws := by
  intro exists_finsupp_finite_place_exponents a a' Λ N n y hy ha ha' h
  have key := log_sum_comparison exists_finsupp_finite_place_exponents a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < rational_place_norm none y := by rw [← exists_finsupp_finite_place_exponents.1]; exact (exists_alg_closed_valuation_extension none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [prime_abs_condition.etale_solution_extension_eq exists_finsupp_finite_place_exponents] at hr
    have hb := bound_pos_2 Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have exh_100 := Real.log_le_sub_one_of_pos hN
  linarith

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
