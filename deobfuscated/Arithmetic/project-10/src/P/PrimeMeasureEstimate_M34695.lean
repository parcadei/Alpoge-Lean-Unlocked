module

public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 MeasureTheory

private lemma abs_cube_le_iff_mem_interval {Z : ℝ} (int_109 : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) int_109 (by norm_num)]
  norm_num

private lemma region_residue_count_eq_sum {σ : ℤ} {V Z : ℝ} (int_109 : 0 ≤ Z) {m : ℕ} {a b : ℤ}
    (hfin : (integer_pair_region σ V Z).Finite) :
    {q : ℤ × ℤ | q ∈ integer_pair_region σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) with
          A ≡ a [ZMOD m],
        {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * weierstrass_invariant A B ∧
          ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ V}.ncard := by
  have h_loc_13710 : {q : ℤ × ℤ | q ∈ integer_pair_region σ V Z ∧ q.1 ≡ a [ZMOD m] ∧
      q.2 ≡ b [ZMOD m]}.Finite := hfin.subset fun q hq => hq.1
  rw [Set.ncard_eq_toFinset_card _ h_loc_13710, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA, hAa⟩ := Finset.mem_filter.mp hA
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨x, y⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, integer_pair_region, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, -⟩, -, h₃⟩, rfl⟩
      exact ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨h₃, h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨⟨h₁, h₂, (abs_cube_le_iff_mem_interval int_109 _).2 hA⟩, hAa, h₃⟩, rfl⟩
  · intro q hq
    obtain ⟨⟨-, -, h⟩, ha, -⟩ := h_loc_13710.mem_toFinset.1 hq
    exact Finset.mem_filter.mpr ⟨(abs_cube_le_iff_mem_interval int_109 q.1).1 h, ha⟩

private lemma region_volume_error_bound (eval_weighted_homogeneous_smul_1 : finite_measure_hypothesis_1) (htail : planar_volume_tail_bound)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {V Z : ℝ} (hV : 0 < V) (h_le_6061 : V ≤ Z) :
    |(volume (signed_region σ V Z)).toReal - real_weight_of_int σ * V ^ ((5 : ℝ) / 6)| ≤
      V * Z ^ (-(1 : ℝ) / 6) := by
  obtain ⟨-, hpos, -, h_arg_12068⟩ := eval_weighted_homogeneous_smul_1 σ hσ
  have h_le_811 : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg hV.le (Real.rpow_nonneg (hV.le.trans h_le_6061) _)
  have h_loc_876 := h_arg_12068 V hV
  have hfin : volume (signed_region_1 σ V) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at h_loc_876
    have : 0 < real_weight_of_int σ * V ^ ((5 : ℝ) / 6) := by positivity
    linarith
  have h_loc_11894 : signed_region σ V Z ⊆ signed_region_1 σ V := fun p hp => hp.1
  have h_ne_60 : volume (signed_region σ V Z) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h_loc_11894)
  have h_loc_7700 : (volume (signed_region σ V Z)).toReal ≤ real_weight_of_int σ * V ^ ((5 : ℝ) / 6) := by
    rw [← h_loc_876]
    exact ENNReal.toReal_mono hfin (measure_mono h_loc_11894)
  have h_loc_20391 : real_weight_of_int σ * V ^ ((5 : ℝ) / 6) ≤
      (volume (signed_region σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6) := by
    rw [← h_loc_876]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg h_le_811) ?_
    calc volume (signed_region_1 σ V)
        ≤ volume (signed_region σ V Z ∪ {p : ℝ × ℝ | p ∈ signed_region_1 σ V ∧ Z < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) Z with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (signed_region σ V Z) + volume {p : ℝ × ℝ | p ∈ signed_region_1 σ V ∧ Z < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (signed_region σ V Z)).toReal +
            ENNReal.ofReal (V * Z ^ (-(1 : ℝ) / 6)) := by
          rw [ENNReal.ofReal_toReal h_ne_60]
          exact add_le_add le_rfl (htail σ hσ V Z hV h_le_6061)
      _ = ENNReal.ofReal ((volume (signed_region σ V Z)).toReal + V * Z ^ (-(1 : ℝ) / 6)) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg h_le_811).symm
  rw [abs_le]
  constructor <;> linarith

theorem prime_measure_estimate_5 : prime_measure_condition_35 := by
  intro h_le_3359 polynomial_support_condition_holds_4 h_loc_14801 h_loc_2605 h_loc_8485 h_loc_6431 filtered_interpolant σ hσ V Z hV h_le_6061 m hm a b
  have int_109 : 1 ≤ Z := hV.trans h_le_6061
  set R := ⌊Z ^ ((1 : ℝ) / 3)⌋₊ with h_loc_18331
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set S := ∑ A ∈ Finset.Icc (-(R : ℤ)) R, prime_measure_weight σ V A with h_loc_17124
  set T := ∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m], prime_measure_weight σ V A with h_arg_14208
  set C := (volume (signed_region σ V Z)).toReal with h_loc_13171
  set D := real_weight_of_int σ * V ^ ((5 : ℝ) / 6) with h_arg_1973
  have number_field_polynomial_4 : |∑ A ∈ Finset.Icc (-(R : ℤ)) R with A ≡ a [ZMOD m],
      (({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * weierstrass_invariant A B ∧
        ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - T / m| ≤ 2 * (2 * R + 1) := by
    rw [h_arg_14208, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => h_le_3359 σ hσ V (by linarith) m hm A b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) = 2 * R + 1 := by
      rw [Int.card_Icc, show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      push_cast
      ring
    have hle : ((({A ∈ Finset.Icc (-(R : ℤ)) R | A ≡ a [ZMOD m]}).card : ℕ) : ℝ) ≤ 2 * R + 1 :=
      hcard ▸ Nat.cast_le.mpr (Finset.card_filter_le _ _)
    linarith
  obtain ⟨hbound, c, hmono, hanti⟩ := polynomial_support_condition_holds_4 σ hσ V (by linarith)
  have double_block_equiv_1 : |T - S / m| ≤ 4 * V ^ ((1 : ℝ) / 2) :=
    h_loc_14801 (prime_measure_weight σ V) _ c hbound hmono hanti m hm a _ _
  have specialize_rename_eq_aeval : |S - C| ≤ 4 * V ^ ((1 : ℝ) / 2) := h_loc_2605 σ hσ V Z hV int_109
  have submodule_criterion_eq : |C - D| ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    region_volume_error_bound h_loc_8485 h_loc_6431 hσ (by linarith) h_le_6061
  have height_ratio_le : ∀ x : ℝ, |x / m| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos hm0]
    exact div_le_self (abs_nonneg x) hm'
  have h_loc_3471 : |T / m - D / (m : ℝ) ^ 2| ≤
      4 * V ^ ((1 : ℝ) / 2) + 4 * V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by
    have e : T / m - D / (m : ℝ) ^ 2 = (T - S / m + (S - C) / m + (C - D) / m) / m := by
      field_simp
      ring
    rw [e]
    refine (height_ratio_le _).trans ((abs_add_three _ _ _).trans ?_)
    linarith [height_ratio_le (S - C), height_ratio_le (C - D)]
  have hR : (R : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have h_loc_16244 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow int_109 (by norm_num)
  have h_ne_zero_1096 : 0 ≤ V ^ ((1 : ℝ) / 2) := by positivity
  have hT₀ : 0 ≤ V * Z ^ (-(1 : ℝ) / 6) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  rw [region_residue_count_eq_sum (by linarith) (filtered_interpolant σ V Z), Nat.cast_sum]
  refine (abs_sub_le _ (T / m) _).trans ?_
  linarith

end Corollaries_1.ConductorCount_1
