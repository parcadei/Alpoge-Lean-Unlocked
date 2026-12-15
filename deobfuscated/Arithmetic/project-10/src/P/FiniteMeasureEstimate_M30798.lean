module
public import P.FiniteMeasureCondition_M74365

public section

namespace Corollaries_1.PrimeWeights_3

open MeasureTheory

private lemma abs_cube_le_iff_mem_interval {Z : ℝ} (int_109 : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) int_109 (by norm_num)]
  norm_num

private lemma ncard_integer_pair_region_eq_sum {σ : ℤ} {X Z : ℝ} (int_109 : 0 ≤ Z)
    (hfin : (integer_pair_region σ X Z).Finite) :
    (integer_pair_region σ X Z).ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        {B : ℤ | 0 < σ * weierstrass_invariant A B ∧ ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ X}.ncard := by
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨a, b⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, integer_pair_region, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h₁, h₂, -⟩, rfl⟩
      exact ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨h₁, h₂, (abs_cube_le_iff_mem_interval int_109 _).2 hA⟩, rfl⟩
  · intro q hq
    exact (abs_cube_le_iff_mem_interval int_109 q.1).1 (hfin.mem_toFinset.1 hq).2.2

theorem finite_measure_estimate_3 : measurable_finset_condition := by
  intro h_le_3359 h_loc_2605 filtered_interpolant σ hσ X Z hX int_109
  set N := ⌊Z ^ ((1 : ℝ) / 3)⌋₊
  have hrows : |∑ A ∈ Finset.Icc (-(N : ℤ)) N,
      (({B : ℤ | 0 < σ * weierstrass_invariant A B ∧ ((σ * weierstrass_invariant A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
        ∑ A ∈ Finset.Icc (-(N : ℤ)) N, prime_measure_weight σ X A| ≤ 2 * (2 * N + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => (h_le_3359 σ hσ X (by linarith) A).2).trans ?_
    have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    simp only [Finset.sum_const, Int.card_Icc, hcard, nsmul_eq_mul]
    push_cast
    linarith
  have hN : (N : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have h_loc_16244 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow int_109 (by norm_num)
  have h_le_5730 : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
  rw [ncard_integer_pair_region_eq_sum (by linarith) (filtered_interpolant σ X Z), Nat.cast_sum]
  refine (abs_sub_le _ (∑ A ∈ Finset.Icc (-(N : ℤ)) N, prime_measure_weight σ X A) _).trans ?_
  linarith [h_loc_2605 σ hσ X Z hX int_109]

end Corollaries_1.PrimeWeights_3
