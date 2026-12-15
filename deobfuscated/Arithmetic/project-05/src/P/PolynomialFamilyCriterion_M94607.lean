module
public import P.IdealHeightCondition_M76318
public import P.FiniteTupleBound_M46276
public import P.MultivariateEliminationBound_M19267

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Finset

variable {n : ℕ}

private lemma card_integer_box_1 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma polynomial_count_le_box (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    polynomial_level_complexity F q ≤ q ^ n := by
  unfold polynomial_level_complexity
  rw [← card_integer_box_1 q]
  exact card_filter_le _ _

private lemma local_density_nonneg (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ polynomial_prime_weight F k p := by
  unfold polynomial_prime_weight
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (polynomial_level_complexity F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := polynomial_count_le_box F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma poly_growth_bound_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ poly_growth_bound F k z :=
  prod_nonneg fun _ hp => local_density_nonneg F k (mem_filter.1 hp).2

private lemma dvd_eval_sub_of_dvd_sub (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma dvd_eval_sub_single_shift (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply dvd_eval_sub_of_dvd_sub
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private def weighted_degree_bound_1 (k w : ℕ) : ℕ := ∏ p ∈ (range (w + 1)).filter Nat.Prime, p ^ k

private lemma prime_cutoff_pos (k w : ℕ) : 0 < weighted_degree_bound_1 k w :=
  prod_pos fun _ hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _

private def eval_avoids_small_prime_powers (F : MvPolynomial (Fin n) ℤ) (k w : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ p ∈ (range (w + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F

open scoped Classical in
private lemma polynomial_count_discrepancy_le (F : MvPolynomial (Fin n) ℤ) (k w : ℕ)
    (a b : Fin n → ℤ) (L : ℝ) (hL : 0 < L) (h_le_8100 : ∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) :
    |(#{x ∈ Icc a b | eval_avoids_small_prime_powers F k w x} : ℝ) -
        poly_growth_bound F k w * #(Icc a b)| ≤
      2 * n * weighted_degree_bound_1 k w / L * #(Icc a b) := by
  have h_lt_421 := prime_cutoff_pos k w
  have h_loc_16942 : ∀ (x : Fin n → ℤ) (i : Fin n),
      eval_avoids_small_prime_powers F k w (x + Pi.single i (weighted_degree_bound_1 k w : ℤ)) ↔
        eval_avoids_small_prime_powers F k w x := by
    intro x i
    refine forall₂_congr fun _ hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (dvd_eval_sub_single_shift F (weighted_degree_bound_1 k w : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (weighted_degree_bound_1 k w : ℤ) - 1) |
      eval_avoids_small_prime_powers F k w x} : ℝ) =
      (weighted_degree_bound_1 k w : ℝ) ^ n * poly_growth_bound F k w := by
    unfold eval_avoids_small_prime_powers weighted_degree_bound_1
    convert multivariate_elimination_bound n F k w
  have h_loc_10099 : (0 : ℝ) < (weighted_degree_bound_1 k w : ℝ) ^ n := pow_pos (by exact_mod_cast h_lt_421) n
  have h_loc_11661 := finite_tuple_bound n _ _ h_lt_421 h_loc_16942 a b L hL h_le_8100
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_loc_10099.ne', mul_comm (#(Icc a b) : ℝ)] at h_loc_11661
  exact h_loc_11661

open scoped Classical in
private lemma filtered_interval_card_le_add_error (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ} (hk : 2 ≤ k)
    (a b : Fin n → ℤ) :
    #{x ∈ Icc a b | eval_avoids_small_prime_powers F k z x} ≤
      #{x ∈ Icc a b | eval_avoids_small_prime_powers F k w x} + integer_pair_poly_bound F z a b := by
  unfold integer_pair_poly_bound
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union] at hx ⊢
  obtain ⟨hxB, hxz⟩ := hx
  by_cases hxw : eval_avoids_small_prime_powers F k w x
  · exact Or.inl ⟨hxB, hxw⟩
  · refine Or.inr ⟨hxB, ?_⟩
    unfold eval_avoids_small_prime_powers at hxw hxz
    push Not at hxw
    obtain ⟨p, hp, hd⟩ := hxw
    obtain ⟨hlo_148, hpp⟩ := mem_filter.1 hp
    refine ⟨p, hpp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
    by_contra hpz
    push Not at hpz
    exact hxz p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hpp⟩) hd

private lemma integer_vector_approximation_of_unit_bound {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : η ≤ 1) :
    integer_vector_approximation (L : ℝ) η (0 : Fin n → ℤ) (fun _ => (L : ℤ)) := by
  intro i
  have coefficient_norm_4 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by simp, by simp, ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le coefficient_norm_4 hη
  rw [Real.rpow_one] at h
  simpa using h

private lemma growth_difference_le_of_interval_bound (F : MvPolynomial (Fin n) ℤ) {k z w : ℕ}
    (hk : 2 ≤ k) {δ η X₁ : ℝ} (hη : η ≤ 1)
    (hT : ∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, integer_vector_approximation X η lo hi →
      (integer_pair_poly_bound F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) :
    poly_growth_bound F k z - poly_growth_bound F k w ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set ε := poly_growth_bound F k z - poly_growth_bound F k w - δ with h_arg_9815
  have hε : 0 < ε := by linarith
  set M : ℝ := 2 * n * weighted_degree_bound_1 k z + 2 * n * weighted_degree_bound_1 k w with hM
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max X₁ 1) (M / ε))
  have coefficient_norm_4 : (1 : ℝ) < L := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h_le_7995 : X₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL.le
  have h_loc_23854 : M / ε < L := lt_of_le_of_lt (le_max_right _ _) hL
  have h_loc_11313 : (0 : ℝ) < L := by linarith
  have h_le_4045 : 1 ≤ L := by exact_mod_cast coefficient_norm_4.le
  have h_le_8100 : ∀ i : Fin n, (L : ℝ) ≤ ((((fun _ => (L : ℤ)) : Fin n → ℤ) i -
      (0 : Fin n → ℤ) i : ℤ) : ℝ) := by
    intro i
    simp
  have h_loc_7099 := abs_le.1 (polynomial_count_discrepancy_le F k z 0 (fun _ => (L : ℤ)) L h_loc_11313 h_le_8100)
  have h_loc_2200 := abs_le.1 (polynomial_count_discrepancy_le F k w 0 (fun _ => (L : ℤ)) L h_loc_11313 h_le_8100)
  have h_mem_1944 := hT L h_le_7995 0 (fun _ => (L : ℤ)) (integer_vector_approximation_of_unit_bound h_le_4045 hη)
  have hC : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | eval_avoids_small_prime_powers F k z x} : ℝ) ≤
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ)) | eval_avoids_small_prime_powers F k w x} +
        integer_pair_poly_bound F z 0 (fun _ => (L : ℤ)) := by
    exact_mod_cast filtered_interval_card_le_add_error F hk 0 (fun _ => (L : ℤ))
  have h_le_1119 : (0 : ℝ) < #(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) := by
    have : (Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))).Nonempty :=
      nonempty_Icc.2 fun i => by simp
    exact_mod_cast this.card_pos
  set N : ℝ := ((#(Icc (0 : Fin n → ℤ) (fun _ => (L : ℤ))) : ℕ) : ℝ)
  have hlo_102 : ε * N ≤ M / L * N := by
    have e : M / L * N = 2 * n * weighted_degree_bound_1 k z / L * N + 2 * n * weighted_degree_bound_1 k w / L * N := by
      rw [hM]
      ring
    rw [e, h_arg_9815]
    linarith
  have h1 : ε ≤ M / L := le_of_mul_le_mul_right hlo_102 h_le_1119
  have h2 : M < L * ε := (div_lt_iff₀ hε).1 h_loc_23854
  have h3 : M / L < ε := (div_lt_iff₀ h_loc_11313).2 (by linarith)
  linarith

theorem polynomial_family_criterion : number_field_uniformity_condition_1 := by
  intro n F k z δ η X₁ hk _ h_le_3447 hT
  have hbdd : BddBelow (Set.range fun w => poly_growth_bound F k w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact poly_growth_bound_nonneg F k w⟩
  have hei_109 : poly_growth_bound F k z - δ ≤ polynomial_coefficient_norm F k := by
    unfold polynomial_coefficient_norm
    refine le_ciInf fun w => ?_
    have h := growth_difference_le_of_interval_bound F (w := w) hk h_le_3447 hT
    linarith
  have height_linear_forms_le : polynomial_coefficient_norm F k ≤ poly_growth_bound F k z := ciInf_le hbdd z
  exact ⟨by linarith, by linarith⟩

end Corollaries_1.power_nonresonance
