import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.IdealGenerators
open w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem laurent_condition_map_3 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : laurent_series_condition k y) : laurent_series_condition k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem laurent_condition_single (k : ℕ) : laurent_series_condition k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem single_neg_one_pow (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem map_single_laurent (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_neg_eq_kronecker {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.card_mul_error_le := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.card_mul_error_le
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.exists_optimal_coeff_minor l hl i hi'

private def decomposition_series {g : ℕ} (C : FixedPairDecomposition R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem coefficient_sum_mem_ring {g : ℕ} (C : FixedPairDecomposition R g) (j : ℕ) (c : ℕ → R) :
    decomposition_series C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => smul_mem_subalgebra _ _ (hf l))

private theorem laurent_condition_of_normalized_basis {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : laurent_series_condition j (decomposition_series C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (decomposition_series C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [decomposition_series, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_neg_eq_kronecker hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_neg_eq_kronecker hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem map_gap_expansion {g : ℕ} (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (decomposition_series C j c).map ρ = decomposition_series (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [decomposition_series, FixedPairDecomposition.map, HahnSeries.coeff_sum, map_sum]

theorem exists_lift_of_coprime_gap_basis (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : CyclicInvariantDivisor O g n} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : O)) (hD : D.theta_value_entry_nonvanishing)
    (h_loc_9509 : (D.map (residue O)).CoprimeTripleSequence) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), has_unit_multiplier 1 Ψ ∧
      filtered_submodule_condition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, value_1 (D.val i) L ∈ maximalIdeal O := by
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  obtain ⟨T, hT, h_loc_7910⟩ := h_loc_9509
  have h_loc_18474 : (D.toFixedPairDecomposition.map (residue O)).theta_value_entry_nonvanishing :=
    ((hS.core_identity_2 O g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, h_arg_4908⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have h_loc_4399 : Φ₁ T = single (-1 : ℤ) 1 := by simpa using h_arg_4908
  have h_loc_11965 : has_unit_multiplier 1 Φ₁.symm := by
    simpa using (((hS.submodule_eq_2 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have h_loc_24518 : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← single_neg_one_pow, ← h_loc_4399, ← map_pow, AlgEquiv.symm_apply_apply]
  have h_loc_4407 : ∀ j : ℕ, laurent_series_condition j (T ^ j) := fun j => by
    rw [h_loc_24518 j]
    exact laurent_condition_map_3 h_loc_11965 (laurent_condition_single j)
  have h_loc_18001 : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [h_loc_24518 j, AlgEquiv.apply_symm_apply]
  have h_le_8447 : ∀ j, 2 * g ≤ j →
      T ^ j = decomposition_series (D.toFixedPairDecomposition.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((hS.core_identity_2 _ g _ h_loc_18474).1 (T ^ j)).1 (h_loc_7910 j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    · conv_lhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      rw [Finset.sum_range_succ, (h_loc_4407 j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(h_loc_4407 j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => decomposition_series D.toFixedPairDecomposition j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have h_loc_5638 : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [map_gap_expansion]
    simp only [σ, Function.surjInv_eq]
    exact (h_le_8447 j hj).symm
  have h_le_250 : ∀ j, 2 * g ≤ j → laurent_series_condition j (L j) := fun j hj => laurent_condition_of_normalized_basis hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_loc_18716
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, h_loc_7805⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (h_le_250 _ le_rfl)
  obtain ⟨scale_eq_1, h_ne_zero_973, h_arg_4434⟩ :=
    (((hS.submodule_eq_2 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_ne_zero_973
  have h_loc_9036 : scale_eq_1 = Φ₁ := by
    have h_loc_15612 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) h_loc_15612 (h_loc_4407 _)
    have h1 : scale_eq_1 = Φ₀ := huniq scale_eq_1 ⟨h_ne_zero_973, by
      rw [← h_loc_5638 _ le_rfl, h_arg_4434, h_loc_7805, map_single_laurent]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [h_loc_18001]⟩
    rw [h1, h2]
  have h_loc_10644 : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← h_arg_4434, h_loc_5638 j hj, h_loc_9036, h_loc_18001]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨h_loc_7805, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    coefficient_sum_mem_ring D.toFixedPairDecomposition _ _, rfl⟩, laurent_condition_map_3 hΘ (h_le_250 j hj.1)⟩⟩, fun j hj n => ?_,
    coefficient_sum_mem_ring D.toFixedPairDecomposition _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (h_loc_10644 j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← map_single_laurent (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have wed_100 := ((finite_valuation_data O g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← wed_100.2, h_loc_5638 _ le_rfl]
    exact (h_loc_7910 (2 * g) le_rfl).2 i

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.IdealGenerators
