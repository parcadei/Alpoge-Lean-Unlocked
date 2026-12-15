module

public import P.ComplexKernel_M82095
public import P.GaloisPrimeWeight_M29208

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace PrimeLogSum

theorem prime_pair_shift_nonneg (h_loc_20222 : com_125.measure_profile_condition sh) (σ : G) (pj : ℕ × ℕ) : 0 ≤ prime_pair_shift sh σ pj := by
  unfold prime_pair_shift
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun c _ => h_loc_20222.1 c _)
  · exact le_rfl

theorem adjoint_weight_le_radius (h_loc_20222 : com_125.measure_profile_condition sh) (σ : G) (pj : ℕ × ℕ) :
    prime_pair_shift sh σ pj ≤ Real.log pj.1 := by
  unfold prime_pair_shift
  split_ifs
  · have h1 : ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1 ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun c _ _ => h_loc_20222.1 c _).trans (h_loc_20222.2.1 _)
    exact mul_le_of_le_one_right (Real.log_natCast_nonneg _) h1
  · exact Real.log_natCast_nonneg _

theorem transformed_coeff_eq_zero {σ : G} {pj : ℕ × ℕ} (h : ¬ (pj.1.Prime ∧ 1 ≤ pj.2)) :
    prime_pair_shift sh σ pj = 0 := by
  unfold prime_pair_shift
  rw [if_neg h]

theorem log_deriv_kernel_nonneg (ξ h x : ℝ) : 0 ≤ log_deriv_kernel ξ h x := le_max_left _ _

theorem log_deriv_kernel_le_one (ξ h x : ℝ) : log_deriv_kernel ξ h x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem log_deriv_kernel_eq_one {ξ h x : ℝ} (hh : 0 < h) (hx : x ≤ ξ) : log_deriv_kernel ξ h x = 1 := by
  unfold log_deriv_kernel
  have : 1 ≤ (ξ + h - x) / h := by
    rw [le_div_iff₀ hh]
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem log_deriv_eq_zero_of_le {ξ h x : ℝ} (hh : 0 < h) (hx : ξ + h ≤ x) : log_deriv_kernel ξ h x = 0 := by
  unfold log_deriv_kernel
  have : (ξ + h - x) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  exact max_eq_left ((min_le_right _ _).trans this)

theorem mem_box_of_weight_gap {ξ : ℝ} {pj : ℕ × ℕ} (hp : pj.1.Prime) (hj : 1 ≤ pj.2)
    (hx : (pj.1 : ℝ) ^ pj.2 ≤ 2 * ξ) :
    pj ∈ Finset.Icc 1 ⌊2 * ξ⌋₊ ×ˢ Finset.Icc 1 ⌊2 * ξ⌋₊ := by
  have h1 : pj.1 ≤ pj.1 ^ pj.2 := Nat.le_self_pow (by omega) _
  have h2 : pj.2 < pj.1 ^ pj.2 := Nat.lt_pow_self hp.one_lt
  have h3 : ((pj.1 ^ pj.2 : ℕ) : ℝ) ≤ 2 * ξ := by exact_mod_cast hx
  have h4 : pj.1 ^ pj.2 ≤ ⌊2 * ξ⌋₊ := Nat.le_floor h3
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hp.one_lt.le, h1.trans h4⟩, ⟨hj, h2.le.trans h4⟩⟩

noncomputable def prime_pair_weight_1 (K0 : ℕ) (ξ : ℝ) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 ∧ pj.1 ≤ K0 ∧ (pj.1 : ℝ) ^ pj.2 ≤ 2 * ξ then Real.log pj.1 else 0

noncomputable def prime_index_weight (ξ h : ℝ) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 ∧ ξ < (pj.1 : ℝ) ^ pj.2 ∧ (pj.1 : ℝ) ^ pj.2 < ξ + h then
    Real.log (2 * ξ) else 0

theorem sum_prime_powers_log_le {p N K0 : ℕ} {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∑ j ∈ Finset.Icc 1 N, prime_pair_weight_1 K0 ξ (p, j) ≤ if p ≤ K0 then Real.log (2 * ξ) else 0 := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  simp only [prime_pair_weight_1]
  by_cases hp : p.Prime ∧ p ≤ K0
  swap
  · rw [Finset.sum_eq_zero fun j _ => if_neg (fun h => hp ⟨h.1, h.2.2.1⟩)]
    split_ifs <;> linarith
  rw [if_pos hp.2]
  have mul_map_div_of_fixed : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.1.one_lt)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := (Finset.Icc 1 N).filter
    (fun j => p.Prime ∧ 1 ≤ j ∧ p ≤ K0 ∧ (p : ℝ) ^ j ≤ 2 * ξ) with hF
  set m := ⌊Real.log (2 * ξ) / Real.log p⌋₊ with hm
  have hsub : F ⊆ Finset.Icc 1 m := by
    intro j hj
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1.1, Nat.le_floor ?_⟩
    rw [le_div_iff₀ mul_map_div_of_fixed, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hp0 _) hj.2.2.2.2
  have hcard : F.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
  calc (F.card : ℝ) * Real.log p ≤ (m : ℝ) * Real.log p := by
        gcongr
    _ ≤ (Real.log (2 * ξ) / Real.log p) * Real.log p := by
        gcongr
        exact Nat.floor_le (div_nonneg hL mul_map_div_of_fixed.le)
    _ = Real.log (2 * ξ) := div_mul_cancel₀ _ mul_map_div_of_fixed.ne'

theorem sum_small_primes_log_le {N K0 : ℕ} {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∑ pj ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, prime_pair_weight_1 K0 ξ pj ≤ K0 * Real.log (2 * ξ) := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  rw [Finset.sum_product]
  calc ∑ p ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, prime_pair_weight_1 K0 ξ (p, j)
      ≤ ∑ p ∈ Finset.Icc 1 N, (if p ≤ K0 then Real.log (2 * ξ) else 0) :=
        Finset.sum_le_sum fun p _ => sum_prime_powers_log_le hξ
    _ ≤ ∑ p ∈ Finset.Icc 1 K0, Real.log (2 * ξ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          omega
        · intro _ _ _
          exact hL
    _ = K0 * Real.log (2 * ξ) := by simp

theorem sum_transition_prime_log_le (T : Finset (ℕ × ℕ)) {ξ h : ℝ} (hξ : 1 ≤ ξ) (hh : 0 < h) :
    ∑ pj ∈ T, prime_index_weight ξ h pj ≤ (h + 1) * Real.log (2 * ξ) := by
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  simp only [prime_index_weight]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set F := T.filter (fun pj : ℕ × ℕ => pj.1.Prime ∧ 1 ≤ pj.2 ∧ ξ < (pj.1 : ℝ) ^ pj.2 ∧
    (pj.1 : ℝ) ^ pj.2 < ξ + h) with hF
  set a := ⌊ξ⌋₊ with ha
  have hmaps : Set.MapsTo (fun pj : ℕ × ℕ => pj.1 ^ pj.2) (F : Set (ℕ × ℕ))
      (Finset.Icc (a + 1) (a + ⌊h⌋₊ + 1) : Set ℕ) := by
    intro pj hpj
    simp only [hF, Finset.coe_filter, Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc] at hpj ⊢
    obtain ⟨_, hp, hj, hgt, hlt⟩ := hpj
    have e1 : a < pj.1 ^ pj.2 := (Nat.floor_lt (by linarith)).2 (by exact_mod_cast hgt)
    have e2 : ξ < (a : ℝ) + 1 := Nat.lt_floor_add_one ξ
    have spe_100 : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
    have finite_prime_condition_of_max_valuation_diff : ((pj.1 ^ pj.2 : ℕ) : ℝ) < ((a + ⌊h⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have integral_polynomial_hypothesis_of_aux_conditions : pj.1 ^ pj.2 < a + ⌊h⌋₊ + 2 := by exact_mod_cast finite_prime_condition_of_max_valuation_diff
    omega
  have hinj : Set.InjOn (fun pj : ℕ × ℕ => pj.1 ^ pj.2) (F : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [hF, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have := Nat.Prime.pow_inj' hx.2.1 hy.2.1 (by omega) (by omega) hxy
    exact Prod.ext this.1 this.2
  have hcard : F.card ≤ ⌊h⌋₊ + 1 :=
    (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp; omega)
  calc (F.card : ℝ) * Real.log (2 * ξ) ≤ ((⌊h⌋₊ : ℝ) + 1) * Real.log (2 * ξ) := by
        gcongr
        exact_mod_cast hcard
    _ ≤ (h + 1) * Real.log (2 * ξ) := by
        gcongr
        exact Nat.floor_le hh.le

end PrimeLogSum

open PrimeLogSum in
theorem shift_profile_error_bound (h_loc_20222 : com_125.measure_profile_condition sh) (K0 : ℕ) : ∃ C : ℝ, ∀ (σ : G) (ξ h S : ℝ), 1 ≤ ξ →
    0 < h → h ≤ ξ →
      HasSum (fun pj : ℕ × ℕ => prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2)) S →
        |shift_profile_1 sh K0 σ ξ - S| ≤ C * (h + 1) * Real.log (2 + ξ) := by
  refine ⟨2 * (K0 + 1), fun σ ξ h S hξ hh h_le_4894 hS => ?_⟩
  have hL : 0 ≤ Real.log (2 * ξ) := Real.log_nonneg (by linarith)
  set T := Finset.Icc 1 ⌊2 * ξ⌋₊ ×ˢ Finset.Icc 1 ⌊2 * ξ⌋₊ with hT
  have hST : S = ∑ pj ∈ T, prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) := by
    refine hS.unique (hasSum_sum_of_ne_finset_zero fun pj hpj => ?_)
    by_contra eva_108
    apply hpj
    have hc : prime_pair_shift sh σ pj ≠ 0 := left_ne_zero_of_mul eva_108
    have ht : log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) ≠ 0 := right_ne_zero_of_mul eva_108
    have h_le_6205 : pj.1.Prime ∧ 1 ≤ pj.2 := by
      by_contra h'
      exact hc (transformed_coeff_eq_zero h')
    have hlt : (pj.1 : ℝ) ^ pj.2 < ξ + h := by
      by_contra h'
      exact ht (log_deriv_eq_zero_of_le hh (not_lt.mp h'))
    exact mem_box_of_weight_gap h_le_6205.1 h_le_6205.2 (by linarith)
  set s := (Finset.Iic ⌊ξ⌋₊).filter (fun p : ℕ => p.Prime ∧ K0 < p) with hs
  set t := fun p : ℕ => (Finset.Icc 1 ⌊ξ⌋₊).filter (fun j : ℕ => (p : ℝ) ^ j ≤ ξ) with ht
  set A := (s ×ˢ Finset.Icc 1 ⌊ξ⌋₊).filter (fun pj : ℕ × ℕ => (pj.1 : ℝ) ^ pj.2 ≤ ξ) with hA
  have hmem : ∀ pj : ℕ × ℕ, pj ∈ A ↔ pj.1 ∈ s ∧ pj.2 ∈ t pj.1 := by
    intro pj
    simp only [hA, ht, Finset.mem_filter, Finset.mem_product]
    tauto
  have h_loc_10453 : shift_profile_1 sh K0 σ ξ = ∑ pj ∈ A, Real.log pj.1 *
      ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1 := by
    unfold shift_profile_1
    exact (Finset.sum_finset_product' A s t hmem).symm
  have h_loc_23234 : shift_profile_1 sh K0 σ ξ = ∑ pj ∈ A, prime_pair_shift sh σ pj := by
    rw [h_loc_10453]
    refine Finset.sum_congr rfl fun pj hpj => ?_
    have h_le_6205 := (hmem pj).1 hpj
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at h_le_6205
    unfold prime_pair_shift
    rw [if_pos ⟨h_le_6205.1.2.1, h_le_6205.2.1.1⟩]
  have combine_arithmetic_bounds : ∀ pj ∈ A, (pj.1 : ℝ) ^ pj.2 ≤ ξ := fun pj hpj => (Finset.mem_filter.mp hpj).2
  have h_le_675 : A ⊆ T := by
    intro pj hpj
    have := (hmem pj).1 hpj
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic] at this
    exact mem_box_of_weight_gap this.1.2.1 this.2.1.1 (by linarith [combine_arithmetic_bounds pj hpj])
  have hout : ∀ pj : ℕ × ℕ, pj ∉ A → pj.1.Prime → 1 ≤ pj.2 → K0 < pj.1 →
      ξ < (pj.1 : ℝ) ^ pj.2 := by
    intro pj hnA hp hj hK
    by_contra hle
    push_neg at hle
    apply hnA
    have h1 : pj.1 ≤ pj.1 ^ pj.2 := Nat.le_self_pow (by omega) _
    have h2 : pj.2 < pj.1 ^ pj.2 := Nat.lt_pow_self hp.one_lt
    have h3 : pj.1 ^ pj.2 ≤ ⌊ξ⌋₊ := Nat.le_floor (by exact_mod_cast hle)
    rw [hmem]
    simp only [hs, ht, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    exact ⟨⟨h1.trans h3, hp, hK⟩, ⟨hj, h2.le.trans h3⟩, hle⟩
  have hA' : ∑ pj ∈ A, prime_pair_shift sh σ pj =
      ∑ pj ∈ T, (if pj ∈ A then prime_pair_shift sh σ pj else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h_le_675]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ pj ∈ T, |(if pj ∈ A then prime_pair_shift sh σ pj else 0) -
      prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2)| ≤
        prime_pair_weight_1 K0 ξ pj + prime_index_weight ξ h pj := by
    intro pj _
    have c0 := prime_pair_shift_nonneg h_loc_20222 σ pj
    have c1 := adjoint_weight_le_radius h_loc_20222 σ pj
    have t0 := log_deriv_kernel_nonneg ξ h ((pj.1 : ℝ) ^ pj.2)
    have t1 := log_deriv_kernel_le_one ξ h ((pj.1 : ℝ) ^ pj.2)
    have mul_map_div_of_fixed : 0 ≤ Real.log (pj.1 : ℝ) := Real.log_natCast_nonneg _
    have e1 : 0 ≤ prime_pair_weight_1 K0 ξ pj := by
      unfold prime_pair_weight_1
      split_ifs <;> linarith
    have e2 : 0 ≤ prime_index_weight ξ h pj := by
      unfold prime_index_weight
      split_ifs <;> linarith
    by_cases hpj : pj.1.Prime ∧ 1 ≤ pj.2
    swap
    · rw [transformed_coeff_eq_zero hpj, ite_self, zero_mul, sub_zero, abs_zero]
      linarith
    have hj1 : 1 ≤ pj.2 := hpj.2
    by_cases h_measurable_7 : pj ∈ A
    · rw [if_pos h_measurable_7, log_deriv_kernel_eq_one hh (combine_arithmetic_bounds pj h_measurable_7), mul_one, sub_self, abs_zero]
      linarith
    rw [if_neg h_measurable_7, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg c0 t0)]
    by_cases hlt : (pj.1 : ℝ) ^ pj.2 < ξ + h
    swap
    · rw [log_deriv_eq_zero_of_le hh (not_lt.mp hlt), mul_zero]
      linarith
    have hct : prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) ≤ Real.log pj.1 :=
      calc prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2) ≤ prime_pair_shift sh σ pj * 1 :=
            mul_le_mul_of_nonneg_left t1 c0
        _ ≤ Real.log pj.1 := by rw [mul_one]; exact c1
    by_cases hK : pj.1 ≤ K0
    · have : prime_pair_weight_1 K0 ξ pj = Real.log pj.1 := by
        unfold prime_pair_weight_1
        rw [if_pos ⟨hpj.1, hj1, hK, by linarith⟩]
      linarith
    · have hgt : ξ < (pj.1 : ℝ) ^ pj.2 := hout pj h_measurable_7 hpj.1 hj1 (by omega)
      have hp1 : (1 : ℝ) ≤ pj.1 := by exact_mod_cast hpj.1.one_lt.le
      have ten_101 : (pj.1 : ℝ) ≤ (pj.1 : ℝ) ^ pj.2 := le_self_pow₀ hp1 (by omega)
      have h_le_7154 : Real.log pj.1 ≤ Real.log (2 * ξ) :=
        Real.log_le_log (by linarith) (by linarith)
      have : prime_index_weight ξ h pj = Real.log (2 * ξ) := by
        unfold prime_index_weight
        rw [if_pos ⟨hpj.1, hj1, hgt, hlt⟩]
      linarith
  have hb1 : ∑ pj ∈ T, prime_pair_weight_1 K0 ξ pj ≤ K0 * Real.log (2 * ξ) := sum_small_primes_log_le hξ
  have hb2 : ∑ pj ∈ T, prime_index_weight ξ h pj ≤ (h + 1) * Real.log (2 * ξ) :=
    sum_transition_prime_log_le T hξ hh
  have h_loc_23854 : Real.log (2 * ξ) ≤ 2 * Real.log (2 + ξ) := by
    have e : Real.log ((2 + ξ) ^ 2) = 2 * Real.log (2 + ξ) := by
      rw [Real.log_pow]
      norm_num
    rw [← e]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg K0
  rw [h_loc_23234, hA', hST, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings).trans ?_)
  rw [Finset.sum_add_distrib]
  have abv_100 : (K0 : ℝ) * Real.log (2 * ξ) + (h + 1) * Real.log (2 * ξ) ≤
      (K0 + 1) * (h + 1) * Real.log (2 * ξ) := by
    nlinarith [mul_nonneg hK0 (mul_nonneg hh.le hL)]
  have h7 : (K0 + 1) * (h + 1) * Real.log (2 * ξ) ≤ (K0 + 1) * (h + 1) * (2 * Real.log (2 + ξ)) :=
    mul_le_mul_of_nonneg_left h_loc_23854 (by positivity)
  calc ∑ pj ∈ T, prime_pair_weight_1 K0 ξ pj + ∑ pj ∈ T, prime_index_weight ξ h pj
      ≤ (K0 : ℝ) * Real.log (2 * ξ) + (h + 1) * Real.log (2 * ξ) := add_le_add hb1 hb2
    _ ≤ (K0 + 1) * (h + 1) * (2 * Real.log (2 + ξ)) := abv_100.trans h7
    _ = 2 * (K0 + 1) * (h + 1) * Real.log (2 + ξ) := by ring

end ExtendedRiemannHypothesis_1
