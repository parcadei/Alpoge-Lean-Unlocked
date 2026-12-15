module

public import P.TendstoConstDivLogNhdsGtZero_M18924
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import P.MemPrimeOfSpanEqMul_M70865
public import P.CeilFloorProductLe_M09603
public import P.EventuallyLogLeWeightedPower_M88661

@[expose] public section

namespace com_125

open Filter NumberField complex_realization_condition


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def prime_ideal_family_condition (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ exceptional_primes L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ exceptional_primes L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem exists_prime_ideal_family {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          prime_ideal_family_condition L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with h_arg_11332
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, ConjugatePeriodLattice, hcg, h_mem_990, hgen⟩ := exists_prime_principal_multiple L
  set m₀ : ℕ := Nat.factorial ⌈ConjugatePeriodLattice⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! h_arg_2253 h_arg_5462 h_arg_4792 h_loc_18392 using hgen
  have eva_108 : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ eva_108
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have tan_101 : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * ConjugatePeriodLattice / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, h_mem_156⟩ := exists_dense_prime_interval L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) ConjugatePeriodLattice with hC
  have submodule_geometry_eq : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_le_729 : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_loc_12429 : ConjugatePeriodLattice ≤ C := le_max_right _ _
  have analytic_geometry : 0 < C := lt_of_lt_of_le h_mem_990 h_loc_12429
  refine ⟨B + 1, C, m₀, analytic_geometry, hm, ?_⟩
  filter_upwards [h_mem_156, eventually_log_le_weighted_power hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx exh_100 hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, h_arg_10805, h_arg_314, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have prime_measure_eq_1 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have h_loc_6112 : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_arg_10805
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈ConjugatePeriodLattice * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ exceptional_primes L) with hT
  have hTm : ∀ P ∈ T, P ∈ exceptional_primes L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (h_arg_4792 P), infinite_place_integer_pair s ((h_arg_4792 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hlo_102
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (modular_pairs (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with h_arg_12471
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have h_loc_5630 := h_loc_18392 P hPs
    have hh : house ((h_arg_4792 P : 𝓞 L) : L) ≤ ConjugatePeriodLattice * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [com_125.house_le_iff (by positivity)]
      intro σ
      refine (h_loc_5630.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have height_bound_scaled_monomial := cell_mem_modular_pairs (R := ConjugatePeriodLattice * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [h_arg_12471, hlo_102]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨height_bound_scaled_monomial, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) prime_measure_eq_1]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [h_arg_12471, Finset.card_product, Finset.card_product, Finset.card_univ, card_modular_pairs,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact ceil_floor_product_le hd hm h_mem_990.le prime_measure_eq_1 hζ1 h_loc_6112
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have analytic_polynomial_condition_of_special_linear : 0 < b := by rw [hb]; positivity
  have h_ne_zero_192 : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc h_loc_6112]
  have h_loc_11830 : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ h_ne_zero_192.choose_spec⟩ h_loc_11830
  set F := T.filter (fun P => key P = y) with hF
  have h_mem_2387 : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' h_mem_2387 with h_loc_21456
  have h_loc_23447 : Y ∈ F := F.min'_mem h_mem_2387
  have h_loc_12477 : Y ∈ T := (Finset.mem_filter.mp h_loc_23447).1
  have h_loc_23163 : key Y = y := (Finset.mem_filter.mp h_loc_23447).2
  obtain ⟨h_mem_1290, h_loc_8362, h_le_5311⟩ := hTm Y h_loc_12477
  obtain ⟨h_arg_3056, h_loc_24771, h_arg_12788, -, h_arg_5406, h_loc_23827⟩ := h_loc_18392 Y h_mem_1290
  have prime_measure_eq_2 : Y.Prime := h_mem_1290.1
  have h_le_6470 : x ^ A ≤ Y := h_arg_10805.trans h_loc_8362
  have h_loc_22842 : m₀ < Y := by exact_mod_cast hxm.trans_le h_le_6470
  refine ⟨Y, F.erase Y, h_arg_2253 Y, h_arg_4792 Y, h_arg_2253, h_le_6470, ?_, h_loc_22842,
    ⟨h_arg_3056.1, h_loc_24771, h_mem_1290, generator_dvd_mul_of_mem h_arg_12788 h_arg_5406, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := h_le_5311
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := h_loc_23827 φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (h_arg_4792 Y : L)‖ := mul_le_mul h_le_729 h1 (by positivity) analytic_geometry.le
    · exact h2.trans (mul_le_mul_of_nonneg_right h_loc_12429 (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨h_loc_19448, h_loc_22416⟩ := hP
    have h_le_7061 : P ∈ T := (Finset.mem_filter.mp h_loc_22416).1
    have ultrafilter_prime_weight : key P = y := (Finset.mem_filter.mp h_loc_22416).2
    obtain ⟨hPs, h_loc_20046, hP2⟩ := hTm P h_le_7061
    obtain ⟨h_arg_6200, h_le_6114, h_arg_8729, -, h_arg_8742, -⟩ := h_loc_18392 P hPs
    have hPp : P.Prime := hPs.1
    have h_loc_12612 : Y < P := lt_of_le_of_ne (F.min'_le P h_loc_22416) (Ne.symm h_loc_19448)
    have h_loc_19757 : m₀ < P := h_loc_22842.trans h_loc_12612
    have h_le_515 := ultrafilter_prime_weight.trans h_loc_23163.symm
    simp only [hlo_102, Prod.mk.injEq] at h_le_515
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := h_le_515
    refine ⟨hPs, h_loc_12612, ?_, h_arg_6200,
      prime_norm_factorization_estimate hPp prime_measure_eq_2 hm h_loc_19757 h_loc_19448 h_arg_6200 h_le_6114 h_arg_3056.1 h_loc_24771 h_arg_12788 h_arg_5406, ?_⟩
    · have h_lt_794 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have spe_100 : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ h_lt_794, add_mul, div_mul_cancel₀ _ h_lt_794.ne', one_mul] at spe_100
      nlinarith
    · have hh : house (((h_arg_4792 P - h_arg_4792 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := house_sub_le_of_same_cell hs0 rat_norm_inv_two_le_one
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, h_loc_7383⟩ := exists_small_quotient_of_congruent hm tangent_size_one_of_height_axioms hh
      refine ⟨w, h_loc_7383.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact mem_prime_of_span_eq_mul h_arg_8729
      · rw [← hw]
        exact not_mem_of_span_factorization hPp hm h_loc_19757 h_arg_6200 h_arg_8729 h_arg_8742
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ h_loc_23447
    have h_loc_2689 : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast prime_measure_eq_2.pos) h_le_5311
    have hl := exh_100 Y₀ ζ h_arg_10805 hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ analytic_geometry]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left submodule_geometry_eq (by linarith)
    linarith

end com_125
