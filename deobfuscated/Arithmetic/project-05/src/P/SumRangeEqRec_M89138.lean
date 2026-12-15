module
public import P.MonotonePolynomialBound_M67005
public import P.PrimrecNatPow_M54861
public import P.FiniteArithmeticTuples_M09350
public import P.ExistsBoundOfDegreeCoeff_M25951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Polynomial

def finite_polynomial_sum_budget (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (max_cutoff_weight_and_sixty_four c * ∑ k ∈ Finset.range (max_cutoff_weight_and_sixty_four c), finite_polynomial_bound k (g k)) ^ max_cutoff_weight_and_sixty_four c +
    max_cutoff_weight_and_sixty_four c + ∑ k ∈ Finset.range (max_cutoff_weight_and_sixty_four c), finite_polynomial_bound k (g k)

def polynomial_bound_constant (K : ℕ → ℕ → ℕ → ℕ) : ℕ := finite_polynomial_sum_budget (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma one_le_polynomial_parameter (c : ℕ) : 1 ≤ max_cutoff_weight_and_sixty_four c := by
  unfold max_cutoff_weight_and_sixty_four
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem finset_bound_mono_1 {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    finite_polynomial_sum_budget c g ≤ finite_polynomial_sum_budget c' g' := by
  unfold finite_polynomial_sum_budget
  have hL : max_cutoff_weight_and_sixty_four c ≤ max_cutoff_weight_and_sixty_four c' := monotone_polynomial_bound hc
  have coefficient_norm_4 : 1 ≤ max_cutoff_weight_and_sixty_four c := one_le_polynomial_parameter c
  have hS : ∑ k ∈ Finset.range (max_cutoff_weight_and_sixty_four c), finite_polynomial_bound k (g k) ≤
      ∑ k ∈ Finset.range (max_cutoff_weight_and_sixty_four c'), finite_polynomial_bound k (g' k) :=
    (Finset.sum_le_sum fun k _ => polynomial_threshold_monotone k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := max_cutoff_weight_and_sixty_four c
  set L' := max_cutoff_weight_and_sixty_four c'
  set S := ∑ k ∈ Finset.range L, finite_polynomial_bound k (g k)
  set S' := ∑ k ∈ Finset.range L', finite_polynomial_bound k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma sum_range_eq_rec (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_finset_construction {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => finite_polynomial_sum_budget (c x) (g x) := by
  have log_height_add_le_of_finrank_le : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have ten_101 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => max_cutoff_weight_and_sixty_four (c x) := primrec_polynomial_bound_4.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + finite_polynomial_bound p.1 (g x p.1) :=
    log_height_add_le_of_finrank_le.comp (Computable.snd.comp Computable.snd)
      (primrec_polynomial_threshold.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (max_cutoff_weight_and_sixty_four (c x)), finite_polynomial_bound k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [sum_range_eq_rec]
  unfold finite_polynomial_sum_budget
  exact log_height_add_le_of_finrank_le.comp (log_height_add_le_of_finrank_le.comp (ten_101.comp (hmul.comp hL hS) hL) hL) hS

private lemma finite_count_le_pow (n d k : ℕ) : combinatorial_count_bound n d k ≤ (k * max n d) ^ k := by
  unfold combinatorial_count_bound
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma two_le_finite_count {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ combinatorial_count_bound n d k := by
  have hpos : 0 < combinatorial_count_bound n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ combinatorial_count_bound n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem exponential_equation_parameter_bounds {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) {n d k y l : ℕ}
    (h : admissible_counting_parameters n d k y l) (exists_compatible_local_transform : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ polynomial_bound_constant K ∧ d ≤ polynomial_bound_constant K ∧ k ≤ polynomial_bound_constant K ∧ y ≤ polynomial_bound_constant K ∧
      l ≤ polynomial_bound_constant K := by
  have hk : k < max_cutoff_weight_and_sixty_four (K 30 (600 ^ 30) 1) := index_lt_polynomial_bound hK h
  obtain ⟨hnB, h_loc_15222⟩ := parameters_le_polynomial_threshold hK h exists_compatible_local_transform
  unfold polynomial_bound_constant finite_polynomial_sum_budget
  set k₀ := max_cutoff_weight_and_sixty_four (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, finite_polynomial_bound j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : finite_polynomial_bound k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => finite_polynomial_bound j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_loc_15222.trans hBD
  obtain ⟨form_nonneg_of_mem, has_matrix_derivative_at_ratio, -, hl, hy⟩ := h
  have hlo_200 : l ≠ 0 := by omega
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by rcases exists_compatible_local_transform with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc combinatorial_count_bound n d k ≤ (k * max n d) ^ k := finite_count_le_pow n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_le_2847 : 2 ≤ y ^ l := hy ▸ two_le_finite_count form_nonneg_of_mem has_matrix_derivative_at_ratio valuation_condition_of_analytic_hypotheses
  have h_loc_21959 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hlo_200] at h_le_2847
    · exact h
  have h_loc_20036 : y ≤ X := (Nat.le_self_pow hlo_200 y).trans hP
  have h_diff_62 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_loc_21959 l).trans hP)
  omega

theorem finite_power_configurations {K : ℕ → ℕ → ℕ → ℕ} (hK : joint_polynomial_bound_condition K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | admissible_counting_parameters t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (polynomial_bound_constant K)).prod ((Set.finite_Iic (polynomial_bound_constant K)).prod
    ((Set.finite_Iic (polynomial_bound_constant K)).prod ((Set.finite_Iic (polynomial_bound_constant K)).prod
      (Set.finite_Iic (polynomial_bound_constant K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, exists_compatible_local_transform⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := exponential_equation_parameter_bounds hK h exists_compatible_local_transform
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem computable_polynomial_finset_bound {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => polynomial_bound_constant (K x) := by
  have ten_101 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (ten_101.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact computable_finset_construction hc hg

theorem finite_admissible_quintuples (hF : separable_polynomial_radical_lower_bound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | admissible_counting_parameters t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (exists_integer_bound_of_dedekind hF).elim fun _ hK =>
    finite_power_configurations hK

end Corollaries_1
