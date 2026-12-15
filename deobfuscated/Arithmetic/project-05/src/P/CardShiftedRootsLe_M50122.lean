module

public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private theorem card_shifted_roots_le_1 (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem block_size_inequality {s L J j l d b : ℕ}
    (blo_104 : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have h_loc_16021 : 0 < J := by rw [blo_104]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [blo_104]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 h_loc_16021
  linarith

private theorem abs_add_one_sq_le {m : ℤ} {N L monomial_ideal : ℕ} (h_loc_1392 : monomial_ideal ≤ N) (h_loc_21568 : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (monomial_ideal : ℤ) < m) (par_101 : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have h_loc_5198 : (monomial_ideal : ℤ) ≤ N := by exact_mod_cast h_loc_1392
  have h_loc_5125 : (L : ℤ) ≤ N := by exact_mod_cast h_loc_21568
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem false_of_power_growth {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (h_loc_4797 : N ≤ L ^ (a + 1)) (h_loc_10562 : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left h_loc_4797 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h_loc_10562 (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have abv_100 : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem prime_polynomial_tail_bound : polynomial_prime_condition := by
  intro h_loc_12193 h_loc_4049 h_loc_20798 h_loc_693 K hK f hf H hH a b N L hN h_loc_4797 h_loc_21568
  obtain ⟨u, v, D, hD, h_le_3096, huv⟩ := h_loc_12193 f hf H hH
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : polynomial_size_increment_budget f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold iterated_polynomial_family_bound; omega) hN
  have h_loc_8441 : scaled_polynomial_size_cutoff a b * polynomial_size_bound_6 H ≤ N :=
    le_trans (by unfold iterated_polynomial_family_bound; omega) hN
  have h_loc_10562 : 9 * polynomial_family_iteration_bound K f.natDegree H (scaled_polynomial_size_cutoff a b) *
      polynomial_size_bound_7 f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold iterated_polynomial_family_bound; omega) hN
  have h_mem_1944 : polynomial_size_increment_budget f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans h_loc_4797)
  have h_loc_23182 : polynomial_size_bound_7 f.natDegree H b ≤ L := le_trans (by unfold polynomial_size_increment_budget; omega) h_mem_1944
  have group_module_condition_3 : 12 * (b + 1) * (polynomial_size_cutoff_2 a * polynomial_size_bound_6 H +
      f.natDegree * scaled_polynomial_size_cutoff a b) ≤ L := le_trans (by unfold polynomial_size_increment_budget; omega) h_mem_1944
  have h_loc_23675 : 18 * (f.natDegree + 1) * (b + 1) ≤ polynomial_size_bound_7 f.natDegree H b := by
    unfold polynomial_size_bound_7; omega
  have h_loc_5154 : D.natAbs ≤ polynomial_size_bound_7 f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ coefficient_height_power_bound f.natDegree H := by
      rw [Int.natCast_natAbs]; exact h_le_3096
    have h2 : D.natAbs ≤ coefficient_height_power_bound f.natDegree H := by exact_mod_cast h1
    unfold polynomial_size_bound_7; omega
  have hj1 : polynomial_size_cutoff_2 a + 1 = 4 * a + 5 := by unfold polynomial_size_cutoff_2; ring
  set d := f.natDegree with hd
  set z := polynomial_size_bound_7 d H b with hz
  set l := polynomial_size_bound_6 H with hl
  set j := polynomial_size_cutoff_2 a with hj
  set J := scaled_polynomial_size_cutoff a b with blo_104
  set C := polynomial_family_iteration_bound K d H J with hC
  have hlo_200 : 0 < l := by rw [hl]; unfold polynomial_size_bound_6; omega
  have h_le_8515 : J = 12 * (j + 1) * (b + 1) := by rw [blo_104, hj]; rfl
  have coordinate_height_bound_one : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) h_loc_23675
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_height_bound_one
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast h_loc_23182
  set vector_submodule_of_matrix := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #vector_submodule_of_matrix + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_lt_49, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_lt_49, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_loc_4599 : (#vector_submodule_of_matrix : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (h_loc_4049 f u v D huv N L z coordinate_height_bound_one).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have h_le_5742 : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast h_loc_23675
    have h_lt_325 : (0 : ℝ) ≤ L := by positivity
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by positivity
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_le_5742 h_lt_325, mul_nonneg analytic_polynomial_condition_of_special_linear h_lt_325]
  have hE := h_loc_20798 S N L l J j hlo_200 (filter_subset _ _)
  have h_le_4664 : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (card_shifted_roots_le_1 f eq_zero_of_rat_mul_integral
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨h_ne_zero_553, h_le_2117⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_ne_zero_553, ?_⟩
    by_contra house_zero_2
    push Not at house_zero_2
    obtain ⟨hm1, par_101⟩ := mem_Ioc.mp h_ne_zero_553
    have hk := h_loc_693 K hK f hf H hH J m P hP1 house_zero_2
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have ten_101 : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := abs_add_one_sq_le h_loc_8441 h_loc_21568 hN1 hm1 par_101
    have analytic_geometry : (0 : ℝ) ≤ C := by positivity
    exact false_of_power_growth (by omega) (by omega) h_loc_4797 h_loc_10562
      (ten_101.trans (hk.trans (mul_le_mul_of_nonneg_left hsq analytic_geometry)))
  have h_le_7875 : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := block_size_inequality h_le_8515 group_module_condition_3
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_4664) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #vector_submodule_of_matrix + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add h_loc_4599 h_le_7875
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end Corollaries_1.power_nonresonance
