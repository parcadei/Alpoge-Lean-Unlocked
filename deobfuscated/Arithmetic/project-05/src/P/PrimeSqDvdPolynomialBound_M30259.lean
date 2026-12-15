module
public import P.BoundedAdjointLatticeOfIntertwining_M47958

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial Filter

private lemma exists_cutoff_log_div_le (z₀ : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ, z₀ ≤ z ∧ 2 * K * Real.log z / z ≤ c := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul (2 * K)
  rw [mul_zero] at h'
  obtain ⟨z, hz, hz₀⟩ := ((h'.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop z₀)).exists
  refine ⟨z, hz₀, le_of_eq_of_le ?_ hz.le⟩
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  ring

private lemma prime_sq_dvd_polynomial_bound {l z : ℕ} (hl : l.Prime) (h_loc_12021 : l ≤ z) : l ^ 2 ∣ primorial_sq z := by
  unfold primorial_sq primorial
  exact pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h_loc_12021), hl⟩)) 2

private lemma exists_large_prime_sq_dvd_eval {f : ℤ[X]} {z n : ℕ} (hS : n % primorial_sq z ∈ bounded_adjoint_lattice_of_intertwining f z)
    (hsq : ¬ Squarefree (f.eval (n : ℤ))) :
    ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨l, hl, hdvd⟩ := hsq
  have h_loc_19913 : (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
    rw [sq, ← Int.natCast_mul]
    exact Int.natCast_dvd.2 hdvd
  refine ⟨l, hl, ?_, h_loc_19913⟩
  by_contra h_loc_12021
  push Not at h_loc_12021
  apply (Finset.mem_filter.1 hS).2.2 l (Finset.mem_range.2 (Nat.lt_succ_of_le h_loc_12021)) hl
  have hQ : (l : ℤ) ^ 2 ∣ ((primorial_sq z : ℕ) : ℤ) := by exact_mod_cast prime_sq_dvd_polynomial_bound hl h_loc_12021
  have hdiff : ((primorial_sq z : ℕ) : ℤ) ∣ (n : ℤ) - ((n % primorial_sq z : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod n (primorial_sq z))
    push_cast at h
    exact ⟨((n / primorial_sq z : ℕ) : ℤ), by push_cast; linarith⟩
  have h2 := (hQ.trans hdiff).trans (sub_dvd_eval_sub _ _ f)
  simpa using dvd_sub h_loc_19913 h2

private lemma div_nat_rpow_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {n : ℕ} (h0 : n = 0 → b = 0) :
    b / (n : ℝ) ^ x ≤ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [h0 hn]
  · exact div_le_self hb (Real.one_le_rpow (by exact_mod_cast hn) hx)

private lemma tsum_le_add_three {t A B D : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (h : ∀ n, t n ≤ A n + B n + D n)
    (hA : Summable A) (hB : Summable B) (hD : Summable D) :
    ∑' n, t n ≤ ∑' n, A n + ∑' n, B n + ∑' n, D n := by
  have hs := (hA.add hB).add hD
  have hle := Summable.tsum_le_tsum h (hs.of_nonneg_of_le ht h) hs
  rwa [Summable.tsum_add (hA.add hB) hD, Summable.tsum_add hA hB] at hle

open scoped Classical in
theorem prime_progression_of_mangoldt_bounds (hB : polynomial_prime_factor_condition) (hP : dirichlet_series_upper_bound) (hA : prime_reduction_criterion)
    (hL : mangoldt_progression_series_lower_bound) (hT : mangoldt_nonprime_series_bound) : infinite_primes_with_squarefree_values_1 := by
  intro f η hsep exists_weighted_homogeneous_monic_relation hloc hη h_le_7698 h_loc_9509
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => by simp [h] at exists_weighted_homogeneous_monic_relation
  obtain ⟨c₀, hc₀, h_loc_23040⟩ := hA f hsep exists_weighted_homogeneous_monic_relation hloc
  obtain ⟨z₀, K, hK⟩ := hB f η hsep exists_weighted_homogeneous_monic_relation hη h_le_7698 h_loc_9509
  obtain ⟨z, h_arg_2468, hz⟩ := exists_cutoff_log_div_le z₀ (max K 0) (half_pos hc₀)
  obtain ⟨FiniteReductionBounds, h_loc_13822⟩ := hK z h_arg_2468
  have hQ : 1 ≤ primorial_sq z := pow_pos (primorial_pos z) 2
  have analytic_differentiability_3 : ∀ a ∈ bounded_adjoint_lattice_of_intertwining f z, a < primorial_sq z ∧ a.Coprime (primorial_sq z) := fun a ha =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
  obtain ⟨C₁, hC₁⟩ := hL (primorial_sq z) (bounded_adjoint_lattice_of_intertwining f z) hQ analytic_differentiability_3
  have h_loc_13512 : c₀ ≤ ((bounded_adjoint_lattice_of_intertwining f z).card : ℝ) / (primorial_sq z).totient :=
    (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.2 hQ)).2 (h_loc_23040 z)
  have hroots : {n : ℕ | f.eval (n : ℤ) = 0}.Finite :=
    ((Polynomial.finite_setOfPred_isRoot eq_zero_of_rat_mul_integral).preimage Nat.cast_injective.injOn).subset fun n hn => hn
  obtain ⟨N, hN⟩ := (hfin.union hroots).bddAbove
  have hα : 0 ≤ max K 0 * Real.log z / z :=
    div_nonneg (mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg z)
  obtain ⟨CP, h_le_822⟩ := hP
    (fun n => if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
      then Real.log n else 0) (max K 0 * Real.log z / z) FiniteReductionBounds (η / 2)
    (fun n => by split_ifs <;> simp [Real.log_natCast_nonneg]) hα (by linarith) (by linarith) (fun X => by
      have h := h_loc_13822 X
      rw [Finset.sum_filter] at h
      refine h.trans ?_
      have hnn : 0 ≤ (X : ℝ) * Real.log z / z :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg _)
      have hKX : K * X * Real.log z / z ≤ max K 0 * Real.log z / z * X :=
        calc K * X * Real.log z / z = K * (X * Real.log z / z) := by ring
          _ ≤ max K 0 * (X * Real.log z / z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
          _ = max K 0 * Real.log z / z * X := by ring
      linarith)
  obtain ⟨differential_continuity_condition_35, h_le_3236⟩ := hT
  set M : ℝ := max (C₁ + differential_continuity_condition_35 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0 + 1 with hM
  have h_lt_1269 : 0 < M := by positivity
  set δ : ℝ := min 1 (c₀ / (4 * M))
  have h_lt_109 : 0 < δ := lt_min one_pos (by positivity)
  have hx1 : (1 : ℝ) < 1 + δ := by linarith
  have hx2 : 1 + δ ≤ 2 := by linarith [min_le_left 1 (c₀ / (4 * M))]
  have hx0 : (0 : ℝ) ≤ 1 + δ := by linarith
  have hsub : 1 + δ - 1 = δ := by ring
  obtain ⟨h_loc_2216, h_le_3096⟩ := h_le_822 (1 + δ) hx1 hx2
  obtain ⟨h_loc_16862, h_loc_241⟩ := h_le_3236 (1 + δ) hx1
  have hei_109 := hC₁ (1 + δ) hx1 hx2
  rw [hsub] at hei_109 h_le_3096
  have h_loc_18543 : Summable fun n : ℕ =>
      (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]
  have h_loc_22652 : ∑' n : ℕ, (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) ≤
      ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    exact div_nat_rpow_le hx0 ArithmeticFunction.vonMangoldt_nonneg fun h => by simp [h]
  have height_linear_forms_le := tsum_le_add_three
    (t := fun n : ℕ => (if n % primorial_sq z ∈ bounded_adjoint_lattice_of_intertwining f z then ArithmeticFunction.vonMangoldt n else 0) /
      (n : ℝ) ^ (1 + δ))
    (fun n => div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => by
      have hpos : 0 ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have h1 : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h2 : 0 ≤ (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h3 : 0 ≤ (if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
          then Real.log n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [Real.log_natCast_nonneg]) hpos
      by_cases hnS : n % primorial_sq z ∈ bounded_adjoint_lattice_of_intertwining f z
      swap
      · rw [ite_eq_right hnS, zero_div]
        linarith
      rw [ite_eq_left hnS]
      by_cases hp : n.Prime
      swap
      · rw [ite_eq_right hp]
        linarith
      by_cases hnN : n ≤ N
      · rw [ite_eq_left hnN]
        linarith
      have hsq : ¬ Squarefree (f.eval (n : ℤ)) := fun h => hnN (hN (Or.inl ⟨hp, h⟩))
      have h0 : f.eval (n : ℤ) ≠ 0 := fun h => hnN (hN (Or.inr h))
      have h_exists_120 : n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) :=
        ⟨hp, h0, exists_large_prime_sq_dvd_eval hnS hsq⟩
      rw [ite_eq_left h_exists_120]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at h1 h2 ⊢
      linarith)
    h_loc_16862 h_loc_18543 h_loc_2216
  have h_loc_8258 : 2 * (max K 0 * Real.log z / z) = 2 * max K 0 * Real.log z / z := by ring
  have hα2 : 2 * (max K 0 * Real.log z / z) / δ ≤ c₀ / 2 / δ :=
    div_le_div_of_nonneg_right (by linarith) h_lt_109.le
  have h_le_6922 : c₀ / δ ≤ ((bounded_adjoint_lattice_of_intertwining f z).card : ℝ) / (primorial_sq z).totient / δ :=
    div_le_div_of_nonneg_right h_loc_13512 h_lt_109.le
  have h_loc_15676 : 2 * M ≤ c₀ / 2 / δ := by
    have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ c₀ / 2) h_lt_109 (min_le_right 1 (c₀ / (4 * M)))
    have he : c₀ / 2 / (c₀ / (4 * M)) = 2 * M := by field_simp; ring
    linarith
  have hsplit : c₀ / δ = c₀ / 2 / δ + c₀ / 2 / δ := by ring
  have h_le_5587 : C₁ + differential_continuity_condition_35 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP < M := by
    rw [hM]; linarith [le_max_left (C₁ + differential_continuity_condition_35 + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0]
  linarith

end w_arith.FinitePolynomialEstimates
