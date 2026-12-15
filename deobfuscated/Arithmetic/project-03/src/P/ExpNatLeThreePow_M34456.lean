import P.DominantModulus_M75304
import P.ExpNatLeThreePow_M77423

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 NumberField

private theorem laurent_monomial_neg {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    laurent_monomial x (-b) = (laurent_monomial x b)⁻¹ := by
  simp [laurent_monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem laurent_monomial_pow {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    laurent_monomial (fun j => x j ^ q) b = laurent_monomial x b ^ q := by
  simp only [laurent_monomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_laurent_monomial_eq_one {n : ℕ} {x : Fin n → ℂ} (hx : all_coordinates_norm_one x)
    (b : Fin n → ℤ) : ‖laurent_monomial x b‖ = 1 := by
  rw [laurent_monomial, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem conj_laurent_monomial {n : ℕ} {x : Fin n → ℂ} (hx : all_coordinates_norm_one x)
    (b : Fin n → ℤ) : starRingEnd ℂ (laurent_monomial x b) = laurent_monomial x (-b) := by
  rw [laurent_monomial_neg, Complex.inv_eq_conj (norm_laurent_monomial_eq_one hx b)]

private theorem skolem_positivity_pow {n : ℕ} {x : Fin n → ℂ} (hx : all_coordinates_norm_one x) (q : ℕ) :
    all_coordinates_norm_one (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem laurent_monomial_extend_zero {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    laurent_monomial x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      laurent_monomial (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold laurent_monomial
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sum_fin_double {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sum_conj_laurent_eq_twice_re {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : all_coordinates_norm_one x) :
    ∑ s, (a s * laurent_monomial x (E s) + starRingEnd ℂ (a s) * laurent_monomial x (-E s)) =
      ((2 * ∑ s, (a s * laurent_monomial x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← conj_laurent_monomial hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem number_field_height_mul_le {K : Type} [Field K] [NumberField K] (a b : K) :
    number_field_height (a * b) ≤ number_field_height a + number_field_height b :=
  (ideal_logarithm_bound period_matrix_bound_principle_holds K a b).1

private theorem number_field_height_add_le {K : Type} [Field K] [NumberField K] (a b : K) :
    number_field_height (a + b) ≤ number_field_height a + number_field_height b + Real.log 2 :=
  (ideal_logarithm_bound period_matrix_bound_principle_holds K a b).2

private theorem number_field_height_zpow {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    number_field_height (a ^ i) = |(i : ℝ)| * number_field_height a :=
  ideal_arithmetic_bound period_matrix_bound_principle_holds K a i

private theorem number_field_height_pow {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    number_field_height (a ^ k) = k * number_field_height a := by
  simpa using number_field_height_zpow a k

private theorem number_field_height_inv {K : Type} [Field K] [NumberField K] (a : K) :
    number_field_height a⁻¹ = number_field_height a := by
  simpa using number_field_height_zpow a (-1)

private theorem number_field_height_zero_1 {K : Type} [Field K] [NumberField K] : number_field_height (0 : K) = 0 := by
  rw [period_matrix_bound_principle_holds.1 K, Height.logHeight₁_zero, zero_div]

private theorem number_field_height_neg_one {K : Type} [Field K] [NumberField K] :
    number_field_height (-1 : K) = 0 := by
  rw [period_matrix_bound_principle_holds.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_nat_le_three_pow_1 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem one_div_pow_le_norm_sub_one {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : number_field_height w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have eva_108 : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := height_independence_condition_holds K σ (w - 1) eva_108
  have hh : number_field_height (w - 1) ≤ A + Real.log 2 := by
    have h1 := number_field_height_add_le w (-1)
    rw [← sub_eq_add_neg, number_field_height_neg_one] at h1
    linarith
  rw [map_sub, map_one] at hL
  have exh_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have complex_function_pairing : formHeight_1 ![w - 1] = number_field_height (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_nat_le_three_pow_1 _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight_1 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [complex_function_pairing]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem pow_zpow_comm {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_zpow_smul {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem torsion_of_mem_span {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (wed_100 : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (wed_100 j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_zpow_smul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem torsion_of_zpow {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1


private theorem exists_common_phase_period {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (h_ne_zero_1056 : ∀ s, β s ≠ 0) (h_le_8096 : ∀ s, number_field_height (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ torsionBound_1 (Module.finrank ℚ K) ∧ all_coordinates_norm_one y ∧
      (∀ s j, |E s j| ≤ (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n (Module.finrank ℚ K)
        (2 * h * torsionBound_1 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = laurent_monomial y (E s)) ∧
      ∀ z : Fin n → ℂ, all_coordinates_norm_one z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - laurent_monomial z (E s)‖ < 1 / (k : ℝ) := by
  have h_loc_21809 : arithmetic_integrality_property_1 := cyclotomic_field_property
  have lattice_period_condition_holds : field_tower_condition :=
    extension_degree_bound_condition_holds polynomial_height_property_holds field_polynomial_bound_condition_holds num_103
  have h_loc_22465 : polynomial_bound_over_number_fields := number_field_polynomial_bound_holds_4
  have h_loc_13674 : number_field_polynomial_condition_3 := number_field_polynomial_condition_holds_14
  have h_loc_23420 : num_105 := num_103
  classical
  obtain ⟨L, h_lt_325, h_le_5738, h_arg_11827⟩ := h_loc_21809 K
  set Lt := torsionBound_1 (Module.finrank ℚ K) with h_arg_8623
  set h_loc_22435 := 2 * h * Lt with h_arg_4946
  have h_loc_15369 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (h_ne_zero_1056 s)
  have h_loc_8049 : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (h_ne_zero_1056 s)
  have h_cont_91 : ∀ x : K, number_field_height (τ x) = number_field_height x := (h_loc_23420 K).2.2.2.2.1 τ
  have h_le_2234 : (L : ℝ) ≤ Lt := by exact_mod_cast h_le_5738
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (h_ne_zero_1056 s) (inv_ne_zero (h_loc_15369 s))
  have h_loc_5653 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_loc_24164 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_loc_971 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_loc_24164, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_loc_8049 s))]
  have h_loc_12434 : ∀ s, number_field_height (μ s) ≤ 2 * h := fun s => by
    have h1 := number_field_height_mul_le (β s) (τ (β s))⁻¹
    rw [number_field_height_inv, h_cont_91] at h1
    have := h_le_8096 s
    rw [hμs]; linarith
  have h_le_2185 : ∀ s, number_field_height (ν s) ≤ (h_loc_22435 : ℝ) := fun s => by
    rw [hνs, number_field_height_pow, h_arg_4946]
    have h1 := h_loc_12434 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right h_le_2234 (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, h_le_1937, h_loc_14724, h_loc_21399⟩ := lattice_period_condition_holds K n ν h_loc_22435 h_loc_5653 h_le_2185
  have h_loc_4562 : all_coordinates_norm_one (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, h_loc_971, one_pow]
  have hmono : ∀ c : Fin n → ℤ, laurent_monomial (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [laurent_monomial, map_prod, map_zpow₀]
  have h_loc_3568 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, pow_zpow_comm]
  have hiff : ∀ c : Fin n → ℤ, laurent_monomial (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact h_loc_21399 c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, scaled_root_bound⟩ := torsion_of_zpow (∏ j, ν j ^ c j) q hq
        (by rw [← prod_zpow_smul]; exact torsion_of_mem_span ν h_loc_5653 b h_loc_14724 _ hmem)
      have h_loc_5765 := h_arg_11827 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos h_lt_325 hM, by rw [pow_mul, ← h_loc_3568, scaled_root_bound]⟩
      rw [hmono, h_loc_3568, h_loc_5765, map_one]
  obtain ⟨auxiliary_polynomial_substitution_1, B, y, hsn, hy, h_arg_11393, h_arg_5296, h_loc_14739⟩ :=
    h_loc_22465 n (fun j => σ (ν j)) h_loc_4562 r (positivity_bound_1 n (Module.finrank ℚ K) h_loc_22435) b h_le_1937 hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < auxiliary_polynomial_substitution_1 then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have h_loc_14431 : ∀ (x : Fin n → ℂ) j, laurent_monomial x (E j) =
      laurent_monomial (fun i : Fin auxiliary_polynomial_substitution_1 => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact laurent_monomial_extend_zero hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < auxiliary_polynomial_substitution_1 then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have h_loc_7533 : (fun i : Fin auxiliary_polynomial_substitution_1 => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have h_loc_20316 : all_coordinates_norm_one y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < auxiliary_polynomial_substitution_1
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have h_loc_14183 : ∀ j, σ (ν j) = laurent_monomial y' (E j) := fun j => by
    rw [h_loc_14431, h_loc_7533]; exact h_arg_5296 j
  have h_le_7749 : ∀ j i, |E j i| ≤
      (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n (Module.finrank ℚ K) h_loc_22435) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_arg_11393 _ _
    · simp
  refine ⟨L, E, y', h_lt_325, h_le_5738, h_loc_20316, h_le_7749, fun s => by rw [← hμs, ← hνs]; exact h_loc_14183 s, ?_⟩
  intro z hz k matrix_comparison_of_local_data
  have h_loc_16788 : ∀ c' : Fin n → ℤ, laurent_monomial (fun j => σ (ν j)) c' = 1 →
      laurent_monomial (fun j => laurent_monomial z (E j)) c' = 1 := by
    intro c' hc'
    have hres : all_coordinates_norm_one (fun i : Fin auxiliary_polynomial_substitution_1 => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := h_loc_14739 _ hres c' hc'
    simpa only [h_loc_14431] using h1
  have h_loc_5621 := h_loc_23420 K
  set κ := 3 ^ (Module.finrank ℚ K * (n * positivity_index_bound_1 n k * h_loc_22435 + 1)) with h_loc_12486
  have h_loc_19072 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ positivity_index_bound_1 n k) →
      laurent_monomial (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖laurent_monomial (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_loc_6741 eva_108
    rw [hmono] at eva_108 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => eva_108 (by rw [h1, map_one])
    have log_height_linear_family : ∀ x : K, 0 ≤ number_field_height x := h_loc_5621.2.2.1
    have h_loc_7383 : number_field_height (∏ j, ν j ^ c' j) ≤ ((n * positivity_index_bound_1 n k * h_loc_22435 : ℕ) : ℝ) := by
      refine (h_loc_5621.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, number_field_height (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((positivity_index_bound_1 n k : ℝ) * (h_loc_22435 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [number_field_height_zpow]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ positivity_index_bound_1 n k := by exact_mod_cast h_loc_6741 j
            exact mul_le_mul h1 (h_le_2185 j) (log_height_linear_family _) (Nat.cast_nonneg _)
        _ = ((n * positivity_index_bound_1 n k * h_loc_22435 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := one_div_pow_le_norm_sub_one σ _ hw1 _ h_loc_7383
    rw [h_loc_12486]
    push_cast
    exact h2
  have h_loc_8506 : 0 < κ := by rw [h_loc_12486]; positivity
  have hzt : all_coordinates_norm_one (fun j => laurent_monomial z (E j)) := fun j => norm_laurent_monomial_eq_one hz _
  obtain ⟨q, -, -, hqz⟩ := h_loc_13674 n (fun j => σ (ν j)) (fun j => laurent_monomial z (E j))
    h_loc_4562 hzt h_loc_16788 k κ matrix_comparison_of_local_data h_loc_8506 h_loc_19072 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem power_progression_factor (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem exp_poly_phase_decomposition {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (h_ne_zero_1056 : ∀ i, β i ≠ 0) (h_le_8096 : ∀ i, number_field_height (β i) ≤ h)
    (h_loc_15897 : ∀ i j, number_field_height ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ torsionBound_1 (Module.finrank ℚ K) ∧ all_coordinates_norm_one y ∧
      (∀ i j, |E i j| ≤ (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n (Module.finrank ℚ K)
          (2 * h * torsionBound_1 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, number_field_height ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * torsionBound_1 (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, all_coordinates_norm_one z →
          (laurent_polynomial_eval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), dominantPart_1 (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (dominantModulus_1 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (laurent_polynomial_eval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, all_coordinates_norm_one z →
          0 ≤ (laurent_polynomial_eval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ dominantPart_1 (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (IsStableClass_1 (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, all_coordinates_norm_one z →
          0 ≤ (laurent_polynomial_eval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have h_loc_23420 : num_105 := num_103
  obtain ⟨L, E, y, h_lt_325, h_le_5738, hy, h_le_7749, h_loc_14183, h_loc_17519⟩ :=
    exists_common_phase_period σ τ hτ n h β h_ne_zero_1056 h_le_8096
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at h_loc_14183 h_loc_17519
  have h_loc_8049 : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (h_ne_zero_1056 s)
  have h_cont_91 : ∀ x : K, number_field_height (τ x) = number_field_height x := (h_loc_23420 K).2.2.2.2.1 τ
  have log_height_linear_family : ∀ x : K, 0 ≤ number_field_height x := (h_loc_23420 K).2.2.1
  have h_loc_24164 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = dominantModulus_1 (fun i => σ (β i)) →
      σ (β s) ^ 2 = (dominantModulus_1 (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (h_loc_8049 s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (dominantModulus_1 (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_loc_24164, ← hm]
    field_simp
  have h_loc_12434 : ∀ s, number_field_height (μ s) ≤ 2 * h := fun s => by
    have h1 := number_field_height_mul_le (β s) (τ (β s))⁻¹
    rw [number_field_height_inv, h_cont_91] at h1
    have := h_le_8096 s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = dominantModulus_1 (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨eval_product_coeff_relation, hee⟩ : ∃ eval_product_coeff_relation : Fin (2 * n) → Fin n → ℤ, eval_product_coeff_relation = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have h_loc_7251 : ∀ r ε (x : ℝ) (z : Fin n → ℂ), all_coordinates_norm_one z →
      laurent_polynomial_eval (fun i => (cc r ε i).eval₂ σ (x : ℂ)) eval_product_coeff_relation z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * laurent_monomial z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← sum_conj_laurent_eq_twice_re _ E hz, laurent_polynomial_eval, sum_fin_double]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have h_le_6023 : ∀ r ε q (x : ℝ), ∑ i ∈ dominantIndices_1 (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((dominantModulus_1 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [dominantIndices_1, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = dominantModulus_1 (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [power_progression_factor _ _ _ _ (hsq s hs)]
    · simp [hs]
  have h_loc_9748 : ∀ r ε q (x : ℝ), dominantPart_1 (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus_1 (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [dominantPart_1]
    rw [h_le_6023 r ε q x]
    have h1 : ((dominantModulus_1 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((dominantModulus_1 (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have complex_function_pairing : ∀ r ε q (x : ℝ), dominantPart_1 (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus_1 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (laurent_polynomial_eval (fun i => (cc r ε i).eval₂ σ (x : ℂ)) eval_product_coeff_relation (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [h_loc_9748, h_loc_7251 r ε x _ (skolem_positivity_pow hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, laurent_monomial (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [laurent_monomial_pow, h_loc_14183]
    simp only [h2]
    ring
  have h_mem_1800 : ∀ r ε, r < L → ε < 2 → ∀ s j, number_field_height ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * torsionBound_1 (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have h_lt_1324 : (r : ℝ) ≤ torsionBound_1 (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans h_le_5738
    have congruent_one_pow : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have h_le_3798 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := number_field_height_mul_le ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := number_field_height_mul_le (β s ^ ε) (μ s ^ r)
      rw [number_field_height_pow, number_field_height_pow] at h2
      have h3 := h_loc_12434 s
      have h4 := h_loc_15897 s j
      have h5 := h_le_8096 s
      have abv_100 := log_height_linear_family (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right congruent_one_pow abv_100,
        mul_le_mul_of_nonneg_right h_lt_1324 (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, number_field_height_zero_1]; positivity
  have h_mem_1902 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, eval_product_coeff_relation, y, h_lt_325, h_le_5738, hy, ?_, ?_, ?_, ?_, complex_function_pairing, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_le_7749 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_le_7749 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact h_mem_1800 r ε hr hε _ j
    · rw [coeff_map, h_cont_91]; exact h_mem_1800 r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact h_mem_1902 r ε _
    · exact natDegree_map_le.trans (h_mem_1902 r ε _)
  · intro r ε x z hz
    rw [h_loc_7251 r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [complex_function_pairing]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (skolem_positivity_pow hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [h_loc_7251 r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, h_loc_7129⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * laurent_monomial z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [h_loc_7129]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have first_period_eq : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have h_lt_380 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg first_period_eq (by linarith)) hk
    obtain ⟨q, hq⟩ := h_loc_17519 z hz k (by exact_mod_cast h_lt_380)
    have h_loc_8553 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * laurent_monomial z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have h_loc_263 : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * laurent_monomial z (E s)).re = G := by
      rw [h_loc_7129, Complex.re_sum]
    have twisted_real_part_cosine_bound := (Complex.re_le_norm _).trans h_loc_8553
    rw [Complex.sub_re, h_loc_263] at twisted_real_part_cosine_bound
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ h_lt_380]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [h_loc_9748] at hV
    rcases eq_or_ne (dominantModulus_1 (fun i => σ (β i))) 0 with hlo_118 | hlo_118
    · have hne_106 : G = 0 := by
        rw [h_loc_7129]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = dominantModulus_1 (fun i => σ (β i)) := by
          rw [hlo_118]; exact norm_ne_zero_iff.2 (h_loc_8049 s)
        simp [hc, hs]
      linarith
    · have h_le_389 : 0 < dominantModulus_1 (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hlo_118))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos h_le_389 _) hS))

end w_arith.Roth_1.Positivity_1
