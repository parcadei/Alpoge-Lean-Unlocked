import P.TorsionBound_M36443
import P.ExistsPrimeDivisorMemPrimeIdeal_M79783
import P.DiscriminantRadicalPowerBounds_M14822
import P.UnramifiedOutsideOfDiscriminant_M92082
import P.PrimeStabilizerCondition_M41859
import P.AbsDiscrLeOfEmbeddingBound_M42380

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
open CountingFields_1
open _root_.NumberField Module

theorem at_most_mono {S T : Set Subfields_1} {x y : ℝ} (hT : AtMost_1 T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : AtMost_1 S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem count_bound_of_interval_cover {S : Set Subfields_1} {T : ℕ → Set Subfields_1} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → AtMost_1 (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : AtMost_1 S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have h_loc_5629 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have h_loc_7353 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_loc_7353 hε) hC)
  refine at_most_mono ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum h_loc_5629
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem unramified_outside_of_discriminant {C : ℕ → ℕ} (core : uniform_bivariate_bound C) : UnramifiedOutsideWith_1
    (finite_family_bound_of_bounds C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine at_most_mono (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (NumberFieldIdeals_1.ArithmeticModel.has_adic_valuation.abs_discr_le_of_embedding_bound_1
        NumberFieldIdeals_1.ArithmeticModel.discriminant_dvd_rank_pow K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem discriminant_multiplicity_of_unramified {C : ℕ → ℕ} (h : UnramifiedOutsideWith_1 C) :
    DiscriminantMultiplicityWith_1 C :=
  fun g d hd D hD => at_most_mono (h g d hd D hD)
      (NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2.discr_set_subset d D) le_rfl

theorem nearly_linear_of_unramified_outside {C : ℕ → ℕ} (h : UnramifiedOutsideWith_1 C) : NearlyLinearWith_1 C := by
  intro g d hd X hX
  have h_loc_24386 : 0 < X := by linarith
  refine at_most_mono (count_bound_of_interval_cover (T := NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2.subfields_of_discriminant d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (discriminant_multiplicity_of_unramified h g d hd) h_loc_24386.le le_rfl
        (NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2.bounded_discr_subset_union d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add h_loc_24386, Real.rpow_one]
  ring

theorem malle_upper_of_unramified_outside {C : ℕ → ℕ} (index : NumberFieldIdeals_1.ArithmeticModel.exists_index_pow_dvd_discr) (h :
    UnramifiedOutsideWith_1 C) :
    MalleUpperWith_1 C := by
  intro g d a hd ha X hX
  have h_loc_24386 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine at_most_mono (count_bound_of_interval_cover (T :=
      NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2.unramified_outside_of_discriminant d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, valuation_product_bound, hidx⟩
    obtain ⟨hm0, h_le_3673, hprimes⟩ := NumberFieldIdeals_1.ArithmeticModel.adic_estimate_reduction.discriminant_radical_power_bounds index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine NumberFieldIdeals_1.ArithmeticModel.adic_estimate_reduction.le_rpow_of_pow_le ha (le_trans ?_ valuation_product_bound)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h_le_3673
  · rw [Real.rpow_add h_loc_24386]
    ring

end ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
