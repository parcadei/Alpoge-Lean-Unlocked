import P.ExistsSolutionOfFinitelySatisfiable_M19599

namespace ind_102.PolynomialValuation_2

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ}
  {g : L[X]} {z s u ε : L}

variable (w g z s) in
def BoundedArithmeticTheta : Prop := ∀ i, w ((taylor z g).coeff (i + 1) * s ^ (i + 1)) < w (g.eval z)

theorem BoundedArithmeticTheta.differential_family_estimate (h : BoundedArithmeticTheta w g z s) (e0 : ε ≠ 0) (e1 : w ε ≤ 1) (hu : w (u - z) ≤ w (ε * s)) :
    w (g.eval u - g.eval z) < w (ε * g.eval z) := by
  rw [← taylor_eval_sub z, eval_eq_sum_range, Finset.sum_range_succ', taylor_coeff_zero, pow_zero,
    mul_one, add_sub_cancel_right]
  refine w.map_sum_lt (w.ne_zero_iff.2 (mul_ne_zero e0 (ne_zero_of_valuation_lt (h 0)))) fun i _ => ?_
  rw [mul_comm ε (eval z g), pow_succ]
  refine (mat_101 le_rfl (mat_101 (pow_le_span_bounded_monomials (hu.trans (support_exponent_le_of_total_degree_le e1 s)) i) hu)).trans_lt ?_
  convert (valuation_mul_lt_one_of_le_of_lt_1 e0).2 (h i) using 2
  ring

theorem BoundedArithmeticTheta.shift (h : BoundedArithmeticTheta w g z s) (hu : w (u - z) ≤ w s) : BoundedArithmeticTheta w g u s := by
  intro i
  have e := h.differential_family_estimate one_ne_zero w.map_one.le (by rwa [one_mul])
  rw [one_mul] at e
  rw [w.map_eq_of_sub_lt e, ← sub_add_cancel u z, ← taylor_taylor, taylor_coeff, eval_eq_sum_range,
    Finset.sum_mul]
  refine w.map_sum_lt (w.ne_zero_iff.2 (ne_zero_of_valuation_lt (h 0))) fun j _ => ?_
  rw [hasseDeriv_coeff, mul_assoc, mul_assoc]
  refine ((support_exponent_le_of_total_degree_le (quadratic_size_le_lift _ _) _).trans (mat_101 le_rfl (mat_101 (pow_le_span_bounded_monomials hu j) le_rfl))).trans_lt ?_
  rw [← pow_add]
  exact h (j + i)

variable (w) in
structure ShrinkingBallSystem (s : L → L) : Prop where
  nest : ∀ a b, w (s b) ≤ w (s a) → w (b - a) ≤ w (s a)
  shrink : ∀ a (N : ℕ), N ≠ 0 → ∃ b, w (s b) < w (N * s a)

theorem ShrinkingBallSystem.exists_taylor_dominance {s : L → L} (hn : ShrinkingBallSystem w s) {q : ℕ} (q0 : (q : L) ≠ 0) (bracket_quadratic_form_le : w q < 1)
    (h1 : ∃ a, BoundedArithmeticTheta w (derivative g) a (s a)) (h2 : ¬ ∃ a, BoundedArithmeticTheta w g a (s a)) :
    ∃ a₀, ∀ a, w (s a) ≤ w (s a₀) → w (g.eval a) < w ((taylor a g).coeff 1 * (s a / q)) ∧
      ∀ i, w ((taylor a g).coeff (i + 1) * (s a / q) ^ i) ≤ w ((taylor a g).coeff 1) := by
  obtain ⟨a₁, h1⟩ := h1
  obtain ⟨a₀, h0⟩ := hn.shrink a₁ (g.natDegree.factorial * q)
    (mul_ne_zero (Nat.factorial_ne_zero _) (by rintro rfl; simp at q0))
  refine ⟨a₀, fun a ha => ?_⟩
  have h3 := ha.trans h0.le
  have h4 := h1.shift (hn.nest _ _ (h3.trans (support_exponent_le_of_total_degree_le (quadratic_size_le_lift _ _) _)))
  obtain ⟨b, hb⟩ := hn.shrink a 1 one_ne_zero
  have h5 := mt (Exists.intro a) h2
  obtain ⟨t, ht⟩ : ∃ t, s a = t * q := ⟨s a / q, (div_mul_cancel₀ _ q0).symm⟩
  rw [ht] at h3 h5 hb ⊢
  rw [mul_div_cancel_right₀ _ q0]
  rw [Nat.cast_mul, mul_right_comm, set_lintegral_le_mul_of_subset q0] at h3
  have hd : taylor a (derivative g) = derivative (taylor a g) := by
    simp [taylor_apply, derivative_comp]
  have abv_100 : ∀ i, w ((taylor a g).coeff (i + 1) * t ^ i) ≤ w ((taylor a g).coeff 1) := by
    rintro (_ | i)
    · simp
    rcases lt_or_ge g.natDegree (i + 1 + 1) with l | l
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]; simp
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.succ_pos _) l
    have h7 := h4 i
    rw [hd, coeff_derivative, ← taylor_coeff_one] at h7
    have h_loc_9582 := h3.trans (support_exponent_le_of_total_degree_le (quadratic_size_le_lift _ _) _)
    rw [hm, Nat.cast_mul, mul_comm _ (m : L), mul_assoc] at h3
    rw [pow_succ]
    refine (mat_101 le_rfl (mat_101 (pow_le_span_bounded_monomials h_loc_9582 i) (h3.trans (support_exponent_le_of_total_degree_le (quadratic_size_le_lift _ _) _)))).trans ?_
    convert h7.le using 2
    push_cast; ring
  refine ⟨?_, abv_100⟩
  obtain ⟨i, hi⟩ := not_forall.1 h5
  refine (not_lt.1 hi).trans_lt (LE.le.trans_lt ?_ (mul_lt_one_of_le_of_lt_3 bracket_quadratic_form_le (mul_ne_zero
    (taylor_coeff_one a g ▸ ne_zero_of_valuation_lt (h4 0)) (left_ne_zero_of_mul (right_ne_zero_of_mul (ne_zero_of_valuation_lt hb))))))
  convert (support_exponent_le_of_total_degree_le (valuation_nat_cast_pow_le_one w q i) _).trans (mat_101 (abv_100 i) (le_refl (w (t * q)))) using 2 <;> ring

end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u : Valuation k Γ} {s : k → k} {g : k[X]}
  (h : PadicValuationRingConditions p O)
  (he : ∀ c d, u c < u d ↔ O.valuation (algebraMap k K c) < O.valuation (algebraMap k K d))
include h he

omit hp in
theorem valuation_eval_difference_lt {a t : k} {N : ℕ} (hN : N ≠ 0) (h1 : BoundedArithmeticTheta u g a t) (h2 : u (s a) < u (N * t))
    {z : K} (hz : ∀ a, v (z - ι a) ≤ v (ι (s a))) :
    v (aeval z g - ι (g.eval a)) < v (N * ι (g.eval a)) := by
  have h3 : BoundedArithmeticTheta v (g.map ι) (ι a) (ι t) := fun i => by
    rw [← map_taylor, coeff_map, eval_map_apply, ← map_pow, ← map_mul, ← he]
    exact h1 i
  have := h3.differential_family_estimate (zmod_cast_ne_of_lt_seven h hN) (quadratic_size_le_lift _ _) ((hz a).trans (by
    rw [← map_natCast ι, ← map_mul, ← not_lt, ← he]; exact h2.not_gt))
  rwa [eval_map_algebraMap, eval_map_apply] at this

theorem exists_root_in_valuation_balls (hn : ShrinkingBallSystem u s) (symmetric_shear_conjugation : g ≠ 0) (h1 : ∃ a, BoundedArithmeticTheta u (derivative g) a (s a))
    (h2 : ¬ ∃ a, BoundedArithmeticTheta u g a (s a)) : ∃ b : K, aeval b g = 0 ∧ ∀ a, v (b - ι a) ≤ v (ι (s a)) := by
  classical
  have le : ∀ {c d}, u c ≤ u d → v (ι c) ≤ v (ι d) := fun h => by rwa [← not_lt, ← he, not_lt]
  obtain ⟨a₀, H⟩ := hn.exists_taylor_dominance (q := p) (fun e => prime_cast_ne_zero h (by rw [← map_natCast ι, e, map_zero]))
    (by rw [← u.map_one, he, map_natCast, map_one, map_one]; exact prime_valuation_lt_one h) h1 h2
  by_contra h3
  simp only [not_exists, not_and, not_forall] at h3
  have := Nonempty.intro a₀
  choose! A hA using h3
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert a₀ ((g.aroots K).toFinset.image A))
    (fun a => u (s a)) (Finset.insert_nonempty _ _)
  obtain ⟨H1, H2⟩ := H a (ha _ (Finset.mem_insert_self _ _))
  obtain ⟨b, evr_100, blm_100⟩ := exists_lift_of_jacobian_ne_zero h (a := ι a) (g := g.map ι) (s := ι (s a / p))
    (by rwa [← map_taylor, coeff_map, eval_map_apply, ← map_mul, ← he]) fun i => by
      rw [← map_taylor, coeff_map, coeff_map, ← map_pow, ← map_mul]
      exact le (H2 i)
  rw [eval_map_algebraMap] at blm_100
  have def_100 := scaled_ball_mean_le_integral h evr_100
  rw [map_div₀ ι, map_natCast, mul_div_cancel₀ _ (prime_cast_ne_zero h)] at def_100
  have par_102 := ha (A b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨symmetric_shear_conjugation, blm_100⟩))))
  have := (v).map_add_le (def_100.trans (le par_102)) (le (hn.nest _ _ par_102))
  rw [map_sub, sub_add_sub_cancel] at this
  exact hA b blm_100 this

end

variable (h : PadicValuationRingConditions p O) (h' : PadicValuationRingConditions p O')
  (hs : ∀ c : k, SamePowerClasses (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], SamePowerClasses (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : RootedValuationFamily O') [Countable k]
include h h' hs hmax hr

theorem exists_quartic_duplication_matrix (x : K) : ∃ x' : K', ∀ g : k[X], SamePowerClasses (aeval x g) (aeval x' g) := by
  classical
  by_cases hx : ∃ a, x = ι a
  · obtain ⟨a, rfl⟩ := hx
    exact ⟨ι' a, fun g => by simpa only [aeval_algebraMap_apply] using hs _⟩
  by_cases h1 : ∃ a, ∀ c, v (x - ι a) ≠ v (ι c)
  · obtain ⟨a, h1⟩ := h1
    obtain ⟨y', hy⟩ := exists_matching_polynomial_power_classes h h' hs hmax hr h1
    exact ⟨y' + ι' a, fun g => by
      have := hy (g.comp (X + C a))
      simp only [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] at this
      exact this⟩
  push Not at hx h1
  choose s e using h1
  have s0 : ∀ a, ι (s a) ≠ 0 := fun a e0 => hx a (by simpa [e0, sub_eq_zero] using e a)
  have hn : ShrinkingBallSystem ((v).comap ι) s := by
    constructor
    · intro a b h1
      have := (v).map_sub_le (e a).le ((e b).trans_le h1)
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    · intro a N hN
      obtain ⟨c, hc⟩ := approx h hN (a := (x - ι a) / ι (s a))
        (by rw [map_div₀, e, div_self ((v).ne_zero_iff.2 (s0 a))])
      refine ⟨a + c * s a, (e _).symm.trans_lt ?_⟩
      rw [← valuation_mul_lt_one_of_le_of_lt_1 (s0 a), sub_mul, div_mul_cancel₀ _ (s0 a), sub_sub] at hc
      simpa only [Valuation.comap_apply, map_add ι, map_mul ι, map_natCast] using hc
  have he : ∀ c d, (v).comap ι c < (v).comap ι d ↔ v (ι c) < v (ι d) := fun _ _ => Iff.rfl
  have lie_bracket_eq_zero_of_ne : ∀ c d, (v).comap ι c < (v).comap ι d ↔ _ := norm_lt_one_iff_mem_of_fraction h h' hs
  have cont_diff_at_smul_fderiv_apply : ∀ {g : k[X]} {z : K} {z' : K'}, (g ≠ 0 → ∃ a, BoundedArithmeticTheta ((v).comap ι) g a (s a)) →
      (∀ a, v (z - ι a) ≤ v (ι (s a))) → (∀ a, v' (z' - ι' a) ≤ v' (ι' (s a))) →
      SamePowerClasses (aeval z g) (aeval z' g) := by
    intro g z z' hg hz hz'
    rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
    · simpa using same_power_classes_zero
    obtain ⟨a, ha⟩ := hg symmetric_shear_conjugation
    refine same_power_classes_of_approximation h h' fun N hN => ?_
    have N2 := pow_ne_zero 2 hN
    obtain ⟨b, hb⟩ := hn.shrink a _ N2
    have h2 := ha.shift (hn.nest _ _ (hb.le.trans (support_exponent_le_of_total_degree_le (quadratic_size_le_lift _ _) _)))
    simp only [← Nat.cast_pow]
    exact ⟨_, _, hs _, valuation_eval_difference_lt h he N2 h2 hb hz, valuation_eval_difference_lt h' lie_bracket_eq_zero_of_ne N2 h2 hb hz'⟩
  have all : ∀ (n : ℕ) (g : k[X]), g.natDegree = n → g ≠ 0 → ∃ a, BoundedArithmeticTheta ((v).comap ι) g a (s a) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih
    rintro g rfl symmetric_shear_conjugation
    by_cases d0 : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero d0] at symmetric_shear_conjugation ⊢
      exact ⟨0, fun i => by simpa [zero_lt_iff] using symmetric_shear_conjugation⟩
    have := h.char
    have := (ι).charZero
    have h1 := ih _ (natDegree_derivative_lt d0) _ rfl
      (mt natDegree_eq_zero_of_derivative_eq_zero d0)
    by_contra h2
    obtain ⟨b, evr_100, blm_100⟩ := exists_root_in_valuation_balls h he hn symmetric_shear_conjugation h1 h2
    obtain ⟨b', h_loc_22413, h_loc_12487⟩ := exists_root_in_valuation_balls h' lie_bracket_eq_zero_of_ne hn symmetric_shear_conjugation h1 h2
    obtain ⟨a, rfl⟩ := hmax b b' ⟨g, symmetric_shear_conjugation, evr_100⟩ fun q => by
      rw [← EuclideanDomain.div_add_mod q g, map_add, map_add, map_mul, map_mul, evr_100, h_loc_22413, zero_mul,
        zero_mul, zero_add, zero_add]
      exact cont_diff_at_smul_fderiv_apply (ih _ (natDegree_mod_lt q d0) _ rfl) blm_100 h_loc_12487
    obtain ⟨c, hc⟩ := hn.shrink a 1 one_ne_zero
    have := (v).map_sub_le (e c).le (blm_100 c)
    rw [sub_sub_sub_cancel_right, e] at this
    rw [Nat.cast_one, one_mul] at hc
    exact hc.not_ge this
  obtain ⟨x', H⟩ := exists_solution_of_finitely_satisfiable hr (I := k) (fun a => X - C (ι' a)) (fun a => C (ι' (s a) / p))
    (fun _ => 1) (fun _ => 1) fun S => by
      obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert 0 S) (fun a => (v).comap ι (s a))
        (Finset.insert_nonempty _ _)
      refine ⟨ι' a, fun i hi => ⟨?_, _, pow_one _⟩⟩
      rw [eval_sub, eval_X, eval_C, eval_C, ← map_sub]
      refine ((valuation_le_iff_inv_mul_mem_comap h h' hs _ _).1 (hn.nest _ _ (ha i (Finset.mem_insert_of_mem hi)))).trans_lt ?_
      have := valuation_prime_mul_lt h' (div_ne_zero (mt (hs _).1.2 (s0 i)) (prime_cast_ne_zero h'))
      rwa [mul_div_cancel₀ _ (prime_cast_ne_zero h')] at this
  refine ⟨x', fun g => cont_diff_at_smul_fderiv_apply (all _ g rfl) (fun a => (e a).le) fun a => ?_⟩
  have := scaled_ball_mean_le_integral h' (H a).1
  rwa [eval_sub, eval_X, eval_C, eval_C, mul_div_cancel₀ _ (prime_cast_ne_zero h')] at this

end ind_102.PolynomialValuation_2
