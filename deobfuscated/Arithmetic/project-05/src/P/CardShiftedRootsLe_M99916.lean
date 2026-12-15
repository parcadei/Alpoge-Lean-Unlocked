module

public import P.IdealHeightCondition_M68782

public section

noncomputable section

namespace Corollaries_1

open Polynomial Finset Real Filter Topology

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

private theorem exponent_le_of_power_comparison {C P X η t : ℝ} {k j : ℕ} (hP : X ^ (η / 2) ≤ P)
    (hX : 1 ≤ X) (hη : 0 ≤ η) (hj : 3 ≤ η / 2 * j) (hXC : 4 * |C| < X) (exc_101 : 0 ≤ t)
    (ht : t ≤ 2 * X) (hk : P ^ k ≤ C * t ^ 2) : k ≤ j := by
  by_contra h
  push Not at h
  have hP1 : 1 ≤ P := (Real.one_le_rpow hX (by positivity)).trans hP
  have h1 : X ^ 3 ≤ P ^ j := by
    calc X ^ 3 = X ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast X 3).symm
      _ ≤ X ^ (η / 2 * j) := Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast hj)
      _ = (X ^ (η / 2)) ^ j := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ P ^ j := pow_le_pow_left₀ (by positivity) hP j
  have h2 : P ^ j ≤ P ^ k := pow_le_pow_right₀ hP1 h.le
  have h3 : C * t ^ 2 ≤ |C| * (2 * X) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ exc_101 ht 2) (abs_nonneg C))
  have hX2 : 0 < X ^ 2 := by positivity
  have h4 : |C| * (2 * X) ^ 2 < X ^ 3 := by nlinarith
  linarith

open scoped Classical in
theorem polynomial_prime_system_estimate : specialization_of_lifting_and_system := by
  intro h_loc_12193 h_loc_4049 h_loc_20798 h_loc_693 f hf η hη δ hδ
  have hf' : (f.map (algebraMap ℤ ℚ)).Separable := by
    have : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
    rwa [this]
  obtain ⟨u, v, D, hD, huv⟩ := h_loc_12193 ℤ ℚ f hf'
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  obtain ⟨l, hl, blo_104⟩ := h_loc_693 f hf
  set r := f.natDegree with hr
  set eventually_eq_of_equal_invariants : ℕ := ⌈6 / η⌉₊ with hj0
  set J : ℕ := ⌈4 * eventually_eq_of_equal_invariants / δ⌉₊ + 1 with h_loc_2352
  obtain ⟨C, hC⟩ := blo_104 J
  set z : ℕ := D.natAbs + ⌈12 * r / δ⌉₊ + 1 with h_arg_1171
  have h_loc_7593 : 3 ≤ η / 2 * eventually_eq_of_equal_invariants := by
    have h := Nat.le_ceil (6 / η)
    rw [div_le_iff₀ hη] at h
    linarith
  have h_loc_7132 : (0 : ℝ) < J := by positivity
  have h_loc_17896 : 4 * (eventually_eq_of_equal_invariants : ℝ) ≤ δ * J := by
    have h := Nat.le_ceil (4 * (eventually_eq_of_equal_invariants : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈4 * (eventually_eq_of_equal_invariants : ℝ) / δ⌉₊ : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈4 * (eventually_eq_of_equal_invariants : ℝ) / δ⌉₊ ≤ J)
    nlinarith
  have coordinate_height_bound_one : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_height_bound_one
  have hzr : 12 * (r : ℝ) ≤ δ * z := by
    have h := Nat.le_ceil (12 * (r : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈12 * (r : ℝ) / δ⌉₊ : ℝ) ≤ z := by
      exact_mod_cast (by omega : ⌈12 * (r : ℝ) / δ⌉₊ ≤ z)
    nlinarith
  have ev : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (J * l : ℝ) + 1 ≤ X ∧ 4 * |C| < X ∧
      (z : ℝ) ≤ X ^ (η / 2) ∧ 4 * (eventually_eq_of_equal_invariants * l + r * J) / δ ≤ X ^ η :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop hη).eventually_ge_atTop _))))
  obtain ⟨X₀, h_le_5730⟩ := eventually_atTop.mp ev
  refine ⟨z, X₀, fun X hX a H ha h_mem_2390 hH => ?_⟩
  obtain ⟨hX1, h_le_3757, hXC, h_loc_21766, h_ne_zero_374⟩ := h_le_5730 X hX
  set P : ℝ := H / z with h_loc_20177
  have h_le_720 : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have h_loc_19477 : X ^ (η / 2) ≤ P := by
    rw [h_loc_20177, le_div_iff₀ hzpos]
    have h0 : 0 ≤ X ^ (η / 2) := by positivity
    nlinarith
  set vector_submodule_of_matrix := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS
  have hsplit : #{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} ≤
      #vector_submodule_of_matrix + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_lt_49, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_lt_49, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [h_loc_20177, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_loc_4599 : (#vector_submodule_of_matrix : ℝ) ≤ δ * H / 4 := by
    refine (h_loc_4049 f u v D huv a H z coordinate_height_bound_one).trans ?_
    rw [div_le_iff₀ hzpos]
    have h_ne_zero_173 : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hE := h_loc_20798 S a H l J eventually_eq_of_equal_invariants hl (filter_subset _ _)
  have h_le_4664 : #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
      eventually_eq_of_equal_invariants < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    refine le_trans (card_le_card fun m hm => ?_) (card_shifted_roots_le_1 f eq_zero_of_rat_mul_integral
      (Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ))) l J)
    obtain ⟨h_ne_zero_553, h_le_2117⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_ne_zero_553, ?_⟩
    by_contra house_zero_2
    push Not at house_zero_2
    obtain ⟨hm1, par_101⟩ := mem_Ioc.mp h_ne_zero_553
    have h_le_2578 : (a : ℝ) - J * l < m := by exact_mod_cast hm1
    have h_loc_18744 : (m : ℝ) ≤ a + H := by exact_mod_cast par_101
    have h_loc_7353 : |(m : ℝ)| + 1 ≤ 2 * X := by
      have h_loc_1392 : (0 : ℝ) ≤ J * l := by positivity
      have : |(m : ℝ)| ≤ X + J * l := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hP1 : 1 ≤ P := (Real.one_le_rpow hX1 (by positivity)).trans h_loc_19477
    have hk := hC m P hP1 house_zero_2
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have := exponent_le_of_power_comparison h_loc_19477 hX1 hη.le h_loc_7593 hXC (by positivity) h_loc_7353 hk
    omega
  have h_le_7875 : (#S : ℝ) ≤ δ * H / 2 := by
    have h : (J : ℝ) * #S ≤ eventually_eq_of_equal_invariants * (H + J * l) + J * (r * J) := by
      have h' : J * #S ≤ eventually_eq_of_equal_invariants * (H + J * l) + J * (r * J) :=
        hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_4664) _)
      exact_mod_cast h'
    have h_cont_93 : 4 * (eventually_eq_of_equal_invariants * l + r * J) / δ ≤ H := h_ne_zero_374.trans hH
    rw [div_le_iff₀ hδ] at h_cont_93
    have h_ne_zero_173 : (0 : ℝ) ≤ H := by positivity
    have hlo_102 : (J : ℝ) * #S ≤ J * (δ * H / 2) := by nlinarith
    exact le_of_mul_le_mul_left hlo_102 h_loc_7132
  calc (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #vector_submodule_of_matrix + #S := by exact_mod_cast hsplit
    _ ≤ δ * H / 4 + δ * H / 2 := add_le_add h_loc_4599 h_le_7875
    _ ≤ δ * H := by nlinarith [show (0 : ℝ) ≤ H by positivity]

end Corollaries_1
