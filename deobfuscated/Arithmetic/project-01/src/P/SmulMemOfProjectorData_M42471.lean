import P.ExistsIntegralPolynomialWithUnitLead_M05673
import P.ValuationNatCastEqPow_M14363
import P.ExistsPowerValuationEq_M80294

noncomputable section

open Polynomial

namespace w_arith.dyadic_derivation_condition.ValuationExtension_2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem derivation_mul_div_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : derivation_eval_quotient k (x * y) = derivation_eval_quotient k x + derivation_eval_quotient k y := by
  simp only [derivation_eval_quotient, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem log_derivative_pow_1 {x : L} (hx : x ≠ 0) (e : ℕ) : derivation_eval_quotient k (x ^ e) = (e : L) • derivation_eval_quotient k x := by
  rcases e with _ | e
  · simp [derivation_eval_quotient]
  simp only [derivation_eval_quotient, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem log_valuation_pow {O : ValuationSubring L} {l : L → ℚ} (hl : valuation_subring_functional_condition O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem smul_mem_of_projector_data {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (wed_100 : v ∈ differential_pair_span k O l E) : c • v ∈ differential_pair_span k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) wed_100

theorem zero_mem_differential_pair_span {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ differential_pair_span k O l E :=
  (differential_pair_span k O l E).zero_mem

theorem rat_cast_mem_valuation_subring {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem zero_pair_mem_differential_span {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ differential_pair_span k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem horizontal_pair_mem_of_ratio_mem {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (derivation_eval_quotient k a, (l a : L)) ∈ differential_pair_span k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem smul_log_differential_pair {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (derivation_eval_quotient k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem differential_pair_mem {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : valuation_subring_functional_condition O l) {a : L} (ha : a ∈ E) (h_mem_745 : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ differential_pair_span k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact zero_mem_differential_pair_span
  have h1 := smul_mem_of_projector_data h_mem_745 (horizontal_pair_mem_of_ratio_mem (k := k) (l := l) (O := O) ha ha0)
  rw [smul_log_differential_pair ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ differential_pair_span k O l E := by
    rcases (O.valuation_le_one_iff a).2 h_mem_745 |>.lt_or_eq with hlt | heq
    · apply zero_pair_mem_differential_span
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rat_cast_mem_valuation_subring hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact zero_mem_differential_pair_span
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem smul_pair_mem_differential_span {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ dis_101 k O E) :
    (μ • ω, (0 : L)) ∈ differential_pair_span k O l E := by
  have h_mem_2339 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [derivation_eval_quotient, map_zero, smul_zero]; exact zero_mem_differential_pair_span
    have h1 := smul_mem_of_projector_data h_mem_2339 (horizontal_pair_mem_of_ratio_mem (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ differential_pair_span k O l E := by
      apply zero_pair_mem_differential_span
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rat_cast_mem_valuation_subring hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact zero_mem_differential_pair_span
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem kaehler_derivative_aeval {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem algebraic_aeval_over_adjoin {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem valuation_algebraic_unit_bound [CharZero k] [IsAlgClosed L] (alg : bombieri_lang_conjecture_3) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_subring_functional_condition O l) {ε : L}
    (hε : O.valuation ε = 1) (h_le_4105 : IsAlgebraic E ε) : (derivation_eval_quotient k ε, (0 : L)) ∈ differential_pair_span k O l E := by
  obtain ⟨Q, h_mem_2440, h_monic_31, h_loc_7783⟩ := exists_polynomial_with_unit_leading_coeff hk hε (exists_integral_polynomial_with_unit_lead hε h_le_4105)
  have h_mem_941 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have h_loc_3344 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ differential_pair_span k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact zero_mem_differential_pair_span
    have h_loc_3002 : derivation_eval_quotient k (aeval ε Q) ∈ dis_101 k O E := alg k L O E _ hk (algebraic_aeval_over_adjoin h_le_4105 Q)
    have := smul_pair_mem_differential_span (l := l) hk h_monic_31 h_loc_3002
    convert this using 2
    simp [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ differential_pair_span k O l E :=
    Submodule.sum_mem _ fun i _ => smul_mem_of_projector_data (pow_mem h_mem_941 i) (differential_pair_mem hk hl (Q.coeff i).2 (h_mem_2440 i))
  have h_loc_3471 : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ differential_pair_span k O l E := by
    have := Submodule.sub_mem _ h_loc_3344 hsum
    convert this using 1
    rw [kaehler_derivative_aeval]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at h_loc_7783; exact zero_ne_one h_loc_7783
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, h_loc_7783, hε]; simp
  have := smul_mem_of_projector_data hunit h_loc_3471
  convert this using 1
  ext
  · simp only [derivation_eval_quotient, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end w_arith.dyadic_derivation_condition.ValuationExtension_2

namespace w_arith.dyadic_derivation_condition

open ValuationExtension_2 in
theorem structural_principle_holds : differential_pair_span_of_algebraic_reduction := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy h_loc_18099
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, h_mem_2379, ha0, wed_100⟩ := exists_power_valuation_eq (O := O) hy h_loc_18099
  have h_loc_11337 : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with h_arg_3884
  have hε0 : ε ≠ 0 := div_ne_zero h_loc_11337 ha0
  have hε : O.valuation ε = 1 := by
    rw [h_arg_3884, map_div₀, wed_100, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have h_loc_12817 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h_mem_2379⟩ : E)
  have h_le_4105 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at h_loc_18099 h_loc_12817 ⊢
    rw [h_arg_3884, div_eq_mul_inv]
    exact (h_loc_18099.pow e).mul h_loc_12817.inv
  have h1 := valuation_algebraic_unit_bound alg hk hl hε h_le_4105
  have h2 : (derivation_eval_quotient k a, (l a : L)) ∈ differential_pair_span k O l E := horizontal_pair_mem_of_ratio_mem h_mem_2379 ha0
  have h_loc_11390 : y ^ e = a * ε := by rw [h_arg_3884, mul_div_cancel₀ _ ha0]
  have h_loc_20308 : l ε = 0 := hl.2 ε hε
  have hme_113 : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (derivation_eval_quotient k y, (l y : L)) = (e : L)⁻¹ • ((derivation_eval_quotient k a, (l a : L)) + (derivation_eval_quotient k ε, (0 : L))) := by
    have hd : derivation_eval_quotient k a + derivation_eval_quotient k ε = (e : L) • derivation_eval_quotient k y := by
      rw [← derivation_mul_div_mul ha0 hε0, ← h_loc_11390, log_derivative_pow_1 hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := log_valuation_pow hl hy e
      rw [h_loc_11390, hl.1 _ _ ha0 hε0, h_loc_20308, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ hme_113, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hme_113,
        one_mul]
  rw [key]
  refine smul_mem_of_projector_data ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end w_arith.dyadic_derivation_condition
