import Mathlib
import P.LogProductRatioLeMatrixBound_M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ModularValuationData

open MvPolynomial

section Val

variable {K : Type} [Field K]

theorem valuation_nat_cast_nonneg (v : AddValuation K (WithTop ℤ)) (wed_100 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (r : ℕ) : 0 ≤ v (r : K) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [wed_100 r hr]

theorem valuation_int_cast_eq_zero (v : AddValuation K (WithTop ℤ)) (wed_100 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (n : ℤ) (hn : n ≠ 0) : v (n : K) = 0 := by
  rcases n with m | m
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    simpa using wed_100 m hm
  · rw [Int.cast_negSucc, AddValuation.map_neg]
    exact wed_100 (m + 1) (Nat.succ_ne_zero m)

theorem valuation_rat_cast_nonneg (v : AddValuation K (WithTop ℤ))
    (wed_100 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (q : ℚ) : 0 ≤ v (q : K) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [Rat.cast_def, AddValuation.map_div, wed_100 _ q.den_ne_zero, sub_zero,
    valuation_int_cast_eq_zero v wed_100 _ (Rat.num_ne_zero.mpr hq)]

theorem valuation_coeff_of_eval [CharZero K] (v : AddValuation K (WithTop ℤ))
    (wed_100 : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (a : Fin 4 → K) (m : WithTop ℤ) (hm : m ≠ ⊤)
    (c : Fin 4 → ℕ) (hc : Function.Injective c)
    (hP : ∀ r, m < v (∑ k, a k * (c r : K) ^ (k : ℕ))) : ∀ k, m < v (a k) := by
  classical
  set V : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vandermonde (fun r => (c r : ℚ)) with hV
  have dif_105 : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, Matrix.det_vandermonde_ne_zero_iff]
    intro r s h
    exact hc (Nat.cast_injective (R := ℚ) h)
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V dif_105
  let f : ℚ →+* K := Rat.castHom K
  have is_unit_of_matrix_base_change : (V⁻¹).map f * V.map f = 1 := by
    rw [← Matrix.map_mul, hWV, Matrix.map_one _ f.map_zero f.map_one]
  have ha : a = Matrix.mulVec ((V⁻¹).map f) (Matrix.mulVec (V.map f) a) := by
    rw [Matrix.mulVec_mulVec, is_unit_of_matrix_base_change, Matrix.one_mulVec]
  intro k
  have hk : a k = ∑ r, f (V⁻¹ k r) * ∑ j, a j * (c r : K) ^ (j : ℕ) := by
    conv_lhs => rw [ha]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hV, Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, mul_comm]
  rw [hk]
  apply AddValuation.map_lt_sum v hm
  intro r _
  rw [AddValuation.map_mul]
  calc m < v (∑ j, a j * (c r : K) ^ (j : ℕ)) := hP r
    _ ≤ v (f (V⁻¹ k r)) + v (∑ j, a j * (c r : K) ^ (j : ℕ)) :=
      le_add_of_nonneg_left (valuation_rat_cast_nonneg v wed_100 _)

end Val

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X.ModularValuationData

open MvPolynomial residue_matrix_condition_6.E

theorem weighted_auxiliary_evaluation {K : Type} [Field K] (x : Fin 10 → K) (μ c : ℕ) :
    aeval x (local_scale_system_1 μ c) = ∑ k : Fin 4, ![(μ.factorial : K) * aeval x local_scale_system ^ (μ + 1),
      aeval x (weighted_auxiliary_polynomial μ 2), aeval x (weighted_auxiliary_polynomial μ 3), aeval x (weighted_auxiliary_polynomial μ 4)] k * (c : K) ^ (k : ℕ) := by
  simp [local_scale_system_1, Fin.sum_univ_succ, residue_matrix_condition_6.M.triple_index_map_2]
  ring

theorem valuation_finset_condition : residue_matrix_condition_6.X.number_field_ideal_bound_7 := by
  intro K _ _ ι _ nu h_loc_6260 x μ ht hg
  classical
  set t := aeval x local_scale_system with h_arg_6956
  set a : Fin 4 → K := ![(μ.factorial : K) * t ^ (μ + 1), aeval x (weighted_auxiliary_polynomial μ 2),
    aeval x (weighted_auxiliary_polynomial μ 3), aeval x (weighted_auxiliary_polynomial μ 4)] with h_arg_1638
  set m : ι → WithTop ℤ := fun j => min (nu j (t ^ (μ + 1)))
    (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (weighted_auxiliary_polynomial μ i))) with h_loc_5267
  have hfac : ∀ j, nu j (μ.factorial : K) = 0 := fun j => h_loc_6260 j _ (Nat.factorial_ne_zero μ)
  have ha0 : ∀ j, nu j (a 0) = nu j (t ^ (μ + 1)) := by
    intro j; simp [h_arg_1638, AddValuation.map_mul, hfac]
  have h_ne_213 : ∀ j, m j ≠ ⊤ := by
    intro j h
    have h1 : nu j (t ^ (μ + 1)) = ⊤ := by
      simp only [h_loc_5267, min_eq_top] at h; exact h.1
    rw [AddValuation.top_iff] at h1
    exact ht (pow_eq_zero_iff (Nat.succ_ne_zero μ) |>.mp h1)
  have hle : ∀ j k, m j ≤ nu j (a k) := by
    intro j k
    have hI : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), m j ≤ nu j (aeval x (weighted_auxiliary_polynomial μ i)) :=
      fun i hi => (min_le_right _ _).trans (Finset.inf_le (f := fun i => nu j (aeval x (weighted_auxiliary_polynomial μ i))) hi)
    fin_cases k
    · show m j ≤ nu j (a 0)
      rw [ha0 j]; exact min_le_left _ _
    · exact hI 2 (by decide)
    · exact hI 3 (by decide)
    · exact hI 4 (by decide)
  have stable_subspace_of_commuting_span : ∀ j, (∀ k, m j < nu j (a k)) → False := by
    intro j h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [ha0 j] at h0
    simp only [h_arg_1638, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3
    have : m j < m j := by
      conv_rhs => rw [h_loc_5267]
      refine lt_min h0 ?_
      simp only [Finset.inf_insert, Finset.inf_singleton]
      exact lt_inf_iff.mpr ⟨h1, lt_inf_iff.mpr ⟨h2, h3⟩⟩
    exact lt_irrefl _ this
  have has_independent_restrictions : ∀ j (c : ℕ), m j ≤ nu j (∑ k, a k * (c : K) ^ (k : ℕ)) := by
    intro j c
    apply AddValuation.map_le_sum
    intro k _
    rw [AddValuation.map_mul]
    have : 0 ≤ nu j ((c : K) ^ (k : ℕ)) := by
      rw [← Nat.cast_pow]; exact valuation_nat_cast_nonneg _ (h_loc_6260 j) _
    exact (hle j k).trans (le_add_of_nonneg_right this)
  set n := 3 * Fintype.card ι + 1 with hn
  set B : ι → Finset ℕ := fun j =>
    (Finset.range n).filter (fun c => m j < nu j (∑ k, a k * (c : K) ^ (k : ℕ))) with h_arg_8588
  have hB : ∀ j, (B j).card ≤ 3 := by
    intro j
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B j).card by omega)
    apply stable_subspace_of_commuting_span j
    refine valuation_coeff_of_eval (nu j) (h_loc_6260 j) a (m j) (h_ne_213 j) (fun r => s.orderEmbOfFin hcard r)
      (s.orderEmbOfFin hcard).injective ?_
    intro r
    have hr := hs (s.orderEmbOfFin_mem hcard r)
    exact (Finset.mem_filter.mp hr).2
  have h_lt_1334 : (Finset.univ.biUnion B).card < (Finset.range n).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : ι, 3 := Finset.sum_le_sum fun j _ => hB j
      _ = 3 * Fintype.card ι := by simp [mul_comm]
      _ < (Finset.range n).card := by simp [hn]
  obtain ⟨c, hme_104, h_arg_8900⟩ := Finset.exists_mem_notMem_of_card_lt_card h_lt_1334
  have h_loc_5494 : ∀ j, nu j (∑ k, a k * (c : K) ^ (k : ℕ)) = m j := by
    intro j
    refine le_antisymm ?_ (has_independent_restrictions j c)
    by_contra hlt
    push Not at hlt
    exact h_arg_8900 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hme_104, hlt⟩⟩)
  refine ⟨c, by simpa [hn] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hme_104), ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [weighted_auxiliary_evaluation]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · have hc0 : c = 0 := by
        have := Finset.mem_range.mp hme_104
        simp [hn, Fintype.card_eq_zero] at this
        exact this
      subst hc0
      simp [Fin.sum_univ_succ, ← h_arg_6956]
      exact ⟨Nat.factorial_ne_zero μ, ht⟩
    · intro h0
      have := h_loc_5494 j
      rw [← h_arg_6956, ← h_arg_1638] at h0
      rw [h0, AddValuation.map_zero] at this
      exact h_ne_213 j this.symm
  · rw [weighted_auxiliary_evaluation, ← h_arg_6956, ← h_arg_1638, h_loc_5494 j]
  · rw [weighted_auxiliary_evaluation, ← h_arg_6956, ← h_arg_1638, h_loc_5494 j]
    have hvt : nu j t ≠ ⊤ := (AddValuation.ne_top_iff _).mpr ht
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hvt
    by_cases hpos : 0 < nu j t
    · obtain ⟨i, hi, hgi⟩ := hg j hpos
      refine (min_le_right _ _).trans ((Finset.inf_le hi).trans (hgi.trans ?_))
      rw [AddValuation.map_pow, ← he, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      rw [← he] at hpos
      have he1 : 1 ≤ e := by exact_mod_cast hpos
      rw [nsmul_eq_mul]
      nlinarith
    · push Not at hpos
      refine (min_le_left _ _).trans ?_
      rw [AddValuation.map_pow, AddValuation.map_pow, succ_nsmul]
      exact add_le_of_nonpos_right hpos

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X

theorem finite_valuation_polynomial_bound_2 : number_field_ideal_bound_7 := ModularValuationData.valuation_finset_condition

end residue_matrix_condition_6.X
