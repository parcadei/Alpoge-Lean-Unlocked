import Mathlib
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

variable {m : ℕ}

theorem weight_of_column_sums (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def weighted_order_ideal (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    rw [map_add, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro s f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hp'
    rw [hf p.2 (by omega), mul_zero]

theorem mem_weighted_order_ideal_iff {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ weighted_order_ideal w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem weighted_order_ideal_mul_le (w : Fin m → ℕ) (a b : ℕ) : weighted_order_ideal w a * weighted_order_ideal w b ≤ weighted_order_ideal w (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg μ hμ
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
  rw [map_add] at hp'
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem power_series_ideal_le_weighted_order_ideal (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : power_series_ideal_1 m ≤ weighted_order_ideal w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [weight_of_column_sums] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem ideal_pow_le_weighted_order (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : power_series_ideal_1 m ^ n ≤ weighted_order_ideal w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (power_series_ideal_le_weighted_order_ideal w hw)).trans (weighted_order_ideal_mul_le w n 1)

open Classical in
def weighted_sum_on_count_fibre (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem coeff_first_nonzero_fiber (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * weighted_sum_on_count_fibre f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have log_height_add_le_of_finrank_le : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [log_height_add_le_of_finrank_le]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem exists_sum_variables_mul (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * weighted_sum_on_count_fibre f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [coeff_first_nonzero_fiber]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have eva_108 : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set eventually_eq_of_equal_invariants := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' eva_108 with hj0
    have h_ne_zero_365 : μ eventually_eq_of_equal_invariants ≠ 0 := by
      have := Finset.min'_mem _ eva_108
      rw [← hj0] at this
      simpa using this
    have stable_subspace_of_commuting_span : ∀ i : Fin m, μ i ≠ 0 → eventually_eq_of_equal_invariants ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single eventually_eq_of_equal_invariants]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr h_ne_zero_365, fun i hi => by
        by_contra h; exact absurd (stable_subspace_of_commuting_span i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (stable_subspace_of_commuting_span j (by omega)) (not_le.mpr h)
      · exact h_ne_zero_365 (h2 eventually_eq_of_equal_invariants h)
    · intro h
      exact absurd (Finset.mem_univ eventually_eq_of_equal_invariants) h

theorem mem_ideal_square_of_low_coeffs_zero (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ power_series_ideal_1 m ^ 2 := by
  rw [exists_sum_variables_mul f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show weighted_sum_on_count_fibre f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem multiplicative_filtration_bound {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (number_field_polynomial_4 : (1 : P) ∈ E 0) (h_loc_14431 : Monotone E)
    (h_arg_8734 : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (h_mem_57 : ∀ i ∈ s, ℓ i ∈ E 2)
    (h_le_3233 : ∀ i ∈ s, Φ (ℓ i) ∈ power_series_ideal_1 m)
    (hlo_136 : ∀ r ∈ power_series_ideal_1 m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ power_series_ideal_1 m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ power_series_ideal_1 m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ power_series_ideal_1 m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ power_series_ideal_1 m ^ k ∧ g - Φ q ∈ power_series_ideal_1 m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ number_field_polynomial_4, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨bracket_quadratic_form_le, h_arg_922, h_arg_4365, tangent_size_one_of_height_axioms⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := hlo_136 r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have h_mem_1518 : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h_mem_57 i hi)
        have h_loc_8014 : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have h_mem_1272 : Φ l' ∈ power_series_ideal_1 m := by
          rw [h_loc_8014]
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (h_le_3233 i hi)
        refine ⟨bracket_quadratic_form_le * l', ?_, ?_, ?_⟩
        · have := h_arg_8734 _ _ _ _ h_arg_922 h_mem_1518
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul h_arg_4365 h_mem_1272
        · rw [map_mul, show g1 * r - Φ bracket_quadratic_form_le * Φ l' = (g1 - Φ bracket_quadratic_form_le) * r + Φ bracket_quadratic_form_le * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul tangent_size_one_of_height_axioms hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul h_arg_4365 (by rw [h_loc_8014]; exact hc)
      · rintro x y ⟨qx, h_arg_70, h_arg_9932, h_loc_6467⟩ ⟨h_loc_2896, h_arg_13909, h_arg_3115, h_loc_14388⟩
        refine ⟨qx + h_loc_2896, Submodule.add_mem _ h_arg_70 h_arg_13909, by rw [map_add]; exact Ideal.add_mem _ h_arg_9932 h_arg_3115, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ h_loc_2896) = (x - Φ qx) + (y - Φ h_loc_2896) by ring]
        exact Ideal.add_mem _ h_loc_6467 h_loc_14388
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, h_loc_22238, hq⟩ := ih f
    obtain ⟨q', h_arg_8423, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', h_loc_14431 (by omega) (Submodule.add_mem _ h_loc_22238 h_arg_8423), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem succ_pow_le (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := succ_pow_le b k
    have hb : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc (b + 1) ^ (k + 1 + 1) = (b + 1) ^ (k + 1) * (b + 1) := pow_succ _ _
        _ ≤ (b ^ (k + 1) + (k + 1) * (b + 1) ^ k) * (b + 1) := Nat.mul_le_mul_right _ ih
        _ = b ^ (k + 1 + 1) + b ^ (k + 1) + (k + 1) * (b + 1) ^ (k + 1) := by ring
        _ ≤ b ^ (k + 1 + 1) + (k + 1 + 1) * (b + 1) ^ (k + 1) := by
          have h2 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
          nlinarith [h2]

theorem le_pow_of_scaled_le (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
    X ≤ A ^ m := by
  have h2 : ∀ n, 1 ≤ n → X * n ^ m ≤ (A * n + 1) ^ m := by
    intro n hn
    have := h (C * n) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [show A * (C * n) + C = C * (A * n + 1) by ring, mul_pow, mul_pow,
      show X * (C ^ m * n ^ m) = C ^ m * (X * n ^ m) by ring] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))
  rcases m with _ | m
  · simpa using h2 1 le_rfl
  by_contra hX
  push Not at hX
  set n := (m + 1) * (A + 1) ^ m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have e1 := h2 n hn1
  have e2 := succ_pow_le (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have spe_100 : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have finite_prime_condition_of_max_valuation_diff : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have integral_polynomial_hypothesis_of_aux_conditions : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := finite_prime_condition_of_max_valuation_diff.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ spe_100) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have eval_zero_combination_eq_sq : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at integral_polynomial_hypothesis_of_aux_conditions
    exact Nat.le_of_mul_le_mul_right integral_polynomial_hypothesis_of_aux_conditions (Nat.pow_pos hn1)
  omega

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal
