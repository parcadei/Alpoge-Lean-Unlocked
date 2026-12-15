import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace SubmoduleCoordinates

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem divisor_partial_sum_le_degree (D : CartierDivisor L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (Place_1 L K)) :
    ∑ Q ∈ S, D Q ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  classical
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end SubmoduleCoordinates

theorem modular_linear_independence_criterion_1 : modular_family_condition_2 := by
  classical
  intro hC h_mem_1968 h_arg_4449 h_loc_19585 h_loc_13705 projective_scalar_extension L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.algebraic_extension_condition_1
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hfr := (projective_scalar_extension L K X E φ e ζ d s hP).2.1
  have con_105 := (projective_scalar_extension L K X E φ e ζ d s hP).2.2.1
  unfold encard_ge_of_short_vector
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, int_109, -⟩ := h_loc_19585 L K φ hfo
  have := hC.algebraic_field_condition_1 L K
  obtain ⟨P, h_loc_3635⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (arithmeticAction_1 φ) P = orderOf φ := by
    by_contra hc
    exact h_loc_3635 ((int_109 P).2 hc)
  have h_loc_18103 : FiniteDimensional L (X.R 2 E) := hC.field_algebra_condition_18 L K _
  have h_loc_1837 : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, h_loc_24491, h_mem_495⟩ := (h_loc_13705 L K P).2 _ h_loc_1837
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place_1 L K, Q.finrank_le_sum_local_contributions (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hei_109 : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, tan_101, rfl⟩ := (h_mem_495 i).1 hi
    have := (P.filtration_iff_le_valuation tan_101).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have h_ne_79 : O.Nonempty := by
    rw [← Finset.card_pos, h_loc_24491]
    exact Nat.pos_of_ne_zero hm
  have h_mem_1248 : O.max' h_ne_79 ∈ O := O.max'_mem h_ne_79
  have hcard : (O.card : ℤ) ≤ O.max' h_ne_79 + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' h_ne_79) :=
      fun i hi => Finset.mem_Icc.2 ⟨hei_109 i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, tan_101, h_loc_22326⟩ := (h_mem_495 _).1 h_mem_1248
  have hqW := (Submodule.mem_inf.1 hq).1
  have h_loc_17165 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (hol_100 L q + ((2 : ℤ) • X.K + E)) Q = Q.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation tan_101]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : Place_1 L K, (hol_100 L q + ((2 : ℤ) • X.K + E)) (arithmeticAction_1 φ Q) =
      (hol_100 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((h_mem_1968 L K K X X φ).2.2 Q (arithmeticAction_1 φ Q) rfl).1 q tan_101
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [h_loc_17165, Algebra.smul_def]
    rw [h2, (arithmeticAction_1 φ Q).valuation_mul_constant hM hC.field_algebra_condition hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have exists_strip_exp_power : ∀ i : ℕ, (hol_100 L q + ((2 : ℤ) • X.K + E)) ((arithmeticAction_1 φ)^[i] P) =
      (hol_100 L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have h_loc_9490 : Set.InjOn (fun i => (arithmeticAction_1 φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (arithmeticAction_1 φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (arithmeticAction_1 φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (hol_100 L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.filtration_iff_le_valuation tan_101).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have h_loc_8207 := SubmoduleCoordinates.divisor_partial_sum_le_degree _ hD0 ((Finset.range (orderOf φ)).image fun i => (arithmeticAction_1 φ)^[i] P)
  rw [CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 L K q tan_101, zero_add] at h_loc_8207
  have h_lt_1020 : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (arithmeticAction_1 φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (hol_100 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [exists_strip_exp_power i, hD, h_loc_22326]
    omega
  have h_loc_4651 := Finset.card_nsmul_le_sum _ _ _ h_lt_1020
  rw [Finset.card_image_of_injOn h_loc_9490, Finset.card_range, nsmul_eq_mul] at h_loc_4651
  have exists_weighted_homogeneous_monic_relation := hP.deg
  zify at hfr exists_weighted_homogeneous_monic_relation ⊢
  nlinarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
