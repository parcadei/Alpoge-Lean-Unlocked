import P.SkolemBoundHolds_M01656
import P.PeriodMatrixBoundPrincipleHolds_M52950
import P.IdealLogarithmBound_M12819
import P.IdealArithmeticBound_M99087
import P.HeightIndependenceConditionHolds_M55831

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 NumberField

def submodule_height_bound_1 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := positivity_index_bound d n (2 * n) (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (positivity_index_bound_2 n k (3 ^ (d * (n * positivity_index_bound_1 n k * hν + 1))) + 2)

def submodule_height_bound (n d h : ℕ) : ℕ :=
  let Lt := torsionBound_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * positivity_index_bound d n (2 * n) (skolem_positivity_bound_of_n_beta n (positivity_bound_1 n d hν)) hc * 3 ^ (d * h)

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

private theorem embedding_conjugate_coordinates {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    laurent_polynomial_eval
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * laurent_monomial x (E s) + σ (τ (c s)) * laurent_monomial x (-E s)) := by
  rw [laurent_polynomial_eval, sum_fin_double]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem packed_index_lt_upper_bound {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (par_101 : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (thr_100 : L * (W + 1) ≤ Lt * (W + 1))
    (h_le_2862 : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem lower_bound_le_packed_index {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem embedding_height_threshold_estimate {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (h_le_594 : ∀ s, number_field_height (α s) ≤ h) (h_le_7546 : ∀ s, number_field_height (e s) ≤ h)
    (hneg : ∃ m₁, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + submodule_height_bound_1 n (Module.finrank ℚ K) h ∧
      (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / submodule_height_bound n (Module.finrank ℚ K) h := by
  have h_loc_21809 : arithmetic_integrality_property_1 := cyclotomic_field_property
  have lattice_period_condition_holds : field_tower_condition :=
    extension_degree_bound_condition_holds polynomial_height_property_holds field_polynomial_bound_condition_holds num_103
  have h_loc_22465 : polynomial_bound_over_number_fields := number_field_polynomial_bound_holds_4
  have h_loc_13674 : number_field_polynomial_condition_3 := number_field_polynomial_condition_holds_14
  have hMin : intermediate_reduction := continuous_intermediate_field_property laurent_minimum_critical_point_condition_holds number_field_polynomial_condition_136
    polynomial_matrix_bound extension_dimension_condition_holds field_degree_condition_holds num_103
  have h_loc_23420 : num_105 := num_103
  classical
  obtain ⟨L, h_lt_325, h_le_5738, h_arg_11827⟩ := h_loc_21809 K
  set Lt := torsionBound_1 (Module.finrank ℚ K) with h_arg_8623
  set h_loc_22435 := 2 * h * Lt with h_arg_4946
  set Hc := 2 * h + 2 * h * Lt + 2 with h_arg_13161
  set D₀ := skolem_positivity_bound_of_n_beta n (positivity_bound_1 n (Module.finrank ℚ K) h_loc_22435) with h_arg_6491
  set δ := positivity_index_bound (Module.finrank ℚ K) n (2 * n) D₀ Hc with h_arg_13908
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with h_arg_1200
  set κ := 3 ^ (Module.finrank ℚ K * (n * positivity_index_bound_1 n k * h_loc_22435 + 1)) with h_loc_12486
  have h_loc_24720 : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have h_exists_163 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have h_cont_91 : ∀ x : K, number_field_height (τ x) = number_field_height x := (h_loc_23420 K).2.2.2.2.1 τ
  have log_height_linear_family : ∀ x : K, 0 ≤ number_field_height x := (h_loc_23420 K).2.2.1
  have h_le_2234 : (L : ℝ) ≤ Lt := by exact_mod_cast h_le_5738
  have h_le_3798 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (h_exists_163 s))
  have h_loc_5653 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have h_loc_24164 : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_loc_971 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [h_loc_24164, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_loc_24720 s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (h_loc_24720 s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [h_loc_24164, ← hm]
    field_simp
  have h_loc_12434 : ∀ s, number_field_height (μ s) ≤ 2 * h := fun s => by
    have h1 := number_field_height_mul_le (α s) (τ (α s))⁻¹
    rw [number_field_height_inv, h_cont_91] at h1
    have := h_le_594 s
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
  have h_le_7749 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_arg_11393 _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ h_lt_325, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have h_le_6023 : ∀ q, scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [scaled_exponential_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have h_loc_23339 : ∀ q, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [h_le_6023]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have hle_101 : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [h_loc_23339] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [scaled_exponential_sum, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (h_loc_24720 s)),
      Finset.sum_empty] at h1
    simp at h1
  have h_le_389 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, number_field_height (c s) ≤ (Hc : ℝ) := fun s => by
    have h_loc_14869 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have congruent_one_pow : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, h_arg_13161]; dsimp only
    split_ifs
    · have h1 := number_field_height_mul_le (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := number_field_height_mul_le (e s) (α s ^ ε)
      rw [number_field_height_pow] at h1 h2
      have h3 := h_loc_12434 s
      have h4 := h_le_7546 s
      have h5 := h_le_594 s
      have abv_100 := log_height_linear_family (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right congruent_one_pow abv_100,
        mul_le_mul_of_nonneg_right (h_loc_14869.trans h_le_2234) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [number_field_height_zero_1]; positivity
  have h_loc_3270 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((h_loc_23420 K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow_1 (Module.finrank ℚ K * Hc))
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) has_matrix_derivative_at_ratio
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨eval_product_coeff_relation, hee⟩ : ∃ eval_product_coeff_relation : Fin (2 * n) → Fin n → ℤ, eval_product_coeff_relation = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have h_loc_7251 : ∀ x : Fin n → ℂ, all_coordinates_norm_one x → laurent_polynomial_eval (fun i => σ (cc i)) eval_product_coeff_relation x =
      ((2 * ∑ s, (σ (c s) * laurent_monomial x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := embedding_conjugate_coordinates σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (sum_conj_laurent_eq_twice_re _ E hx)
  have h_le_3048 : ∀ i j, |eval_product_coeff_relation i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_le_7749 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_le_7749 _ _
  have h_le_8233 : ∀ i, number_field_height (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [h_cont_91]; exact hch _
  have h_loc_7876 : ∀ q : ℕ, ∑ s, (σ (c s) * laurent_monomial (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [laurent_monomial_pow, ← h_loc_14183]
  rcases hMin K σ n (2 * n) D₀ Hc cc eval_product_coeff_relation h_le_3048 h_le_8233
      (fun x hx => by rw [h_loc_7251 x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, h_arg_11475⟩
  · exfalso
    have h1 := hpos _ (skolem_positivity_pow h_loc_20316 q₁)
    rw [h_loc_7251 _ (skolem_positivity_pow h_loc_20316 q₁), Complex.ofReal_re, h_loc_7876] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * laurent_monomial xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := h_arg_11475
    rw [h_loc_7251 xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : all_coordinates_norm_one (fun j => laurent_monomial xs (E j)) := fun j => norm_laurent_monomial_eq_one hxs _
  have h_loc_16788 : ∀ c' : Fin n → ℤ, laurent_monomial (fun j => σ (ν j)) c' = 1 →
      laurent_monomial (fun j => laurent_monomial xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : all_coordinates_norm_one (fun i : Fin auxiliary_polynomial_substitution_1 => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := h_loc_14739 _ hres c' hc'
    simpa only [h_loc_14431] using h1
  have h_loc_19072 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ positivity_index_bound_1 n k) →
      laurent_monomial (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖laurent_monomial (fun j => σ (ν j)) c' - 1‖ := by
    intro c' h_loc_6741 eva_108
    rw [hmono] at eva_108 ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => eva_108 (by rw [h1, map_one])
    have h_loc_7383 : number_field_height (∏ j, ν j ^ c' j) ≤ ((n * positivity_index_bound_1 n k * h_loc_22435 : ℕ) : ℝ) := by
      refine ((h_loc_23420 K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have matrix_comparison_of_local_data : 0 < k := by rw [h_arg_1200]; exact Nat.succ_pos _
  have h_loc_8506 : 0 < κ := by rw [h_loc_12486]; positivity
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hqz⟩ := h_loc_13674 n (fun j => σ (ν j)) (fun j => laurent_monomial xs (E j))
    h_loc_4562 hz h_loc_16788 k κ matrix_comparison_of_local_data h_loc_8506 h_loc_19072 (N₀ / (2 * L) + 1)
  have h_loc_8553 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * laurent_monomial xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * laurent_monomial xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (h_loc_3270 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have twisted_real_part_cosine_bound := (Complex.re_le_norm _).trans h_loc_8553
  rw [Complex.sub_re] at twisted_real_part_cosine_bound
  have prime_bound_le : (0 : ℝ) < δ := by
    rw [h_arg_13908]; unfold positivity_index_bound; positivity
  have hlo_102 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have h_loc_23798 : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [h_arg_1200]; push_cast; ring
    rw [h_loc_23798]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have h_le_2500 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * laurent_monomial xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have abv_100 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [scaled_exponential_sum, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have h_loc_21996 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((h_loc_23420 K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow_1 (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_le_594 s₀) (Nat.cast_nonneg _)
  have h_loc_24100 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have h_le_3574 : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using h_loc_24100
    · simpa using h_loc_21996
  have h_loc_12930 : submodule_height_bound n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [h_arg_13908, h_arg_6491, h_arg_13161, h_arg_4946, h_arg_8623]
    simp only [submodule_height_bound]
  have h_loc_3178 : (submodule_height_bound n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [h_loc_12930]; push_cast; ring
  have hW : submodule_height_bound_1 n (Module.finrank ℚ K) h = 2 * Lt * (positivity_index_bound_2 n k κ + 2) := by
    rw [h_loc_12486, h_arg_1200, h_arg_13908, h_arg_6491, h_arg_13161, h_arg_4946, h_arg_8623]
    simp only [submodule_height_bound_1]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have orbit_height := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) tangent_size_one_of_height_axioms
  have h_loc_20234 : q + 1 ≤ N₀ / (2 * L) + 1 + positivity_index_bound_2 n k κ := rat_norm_inv_two_le_one
  have par_101 := Nat.mul_le_mul_left (2 * L) h_loc_20234
  have thr_100 := Nat.mul_le_mul_right (positivity_index_bound_2 n k κ + 1) h_le_5738
  have h_le_2862 : 1 ≤ Lt := le_trans h_lt_325 h_le_5738
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact lower_bound_le_packed_index hdm orbit_height hm1
  · rw [hW]
    exact packed_index_lt_upper_bound hdm par_101 thr_100 h_le_2862 hρ (Nat.lt_succ_iff.1 hε)
  · have h_loc_3991 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos h_le_389 _
    have hb := mul_le_mul_of_nonneg_left h_le_3574
      (mul_nonneg h_loc_3991.le (mul_pos (by norm_num : (0 : ℝ) < 4) prime_bound_le).le)
    rw [h_loc_23339]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left h_le_2500 h_loc_3991.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) prime_bound_le)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) prime_bound_le)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / submodule_height_bound n (Module.finrank ℚ K) h := by
          rw [h_loc_3178, pow_add, pow_mul]; ring

end w_arith.Roth_1.Positivity_1
