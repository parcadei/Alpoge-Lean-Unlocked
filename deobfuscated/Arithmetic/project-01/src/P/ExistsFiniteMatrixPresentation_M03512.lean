module

public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Dual IntermediateField
open scoped NNReal

namespace ValuedSubfield_2

theorem exists_distinct_equal_valuation_1 {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (eva_108 : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, h_arg_1107⟩ := eva_108
  obtain ⟨k, hk, h_arg_5432⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have matrix_comparison_of_local_data : t k ≠ 0 := by
    intro h0
    have h := h_arg_5432 i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact h_arg_1107 h
  have h_mem_588 : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have h_loc_10698 : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at h_mem_588
    exact matrix_comparison_of_local_data (neg_eq_zero.mp h_mem_588.symm)
  obtain ⟨j, hj, h_le_7574⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) h_loc_10698
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) h_le_7574
    rwa [h_mem_588, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (h_arg_5432 j (Finset.mem_of_mem_erase hj)), matrix_comparison_of_local_data⟩

variable [Algebra base_field ℂ]

theorem exists_siegel_vector (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent base_field T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} base_field ℂ
  have hQ : Cardinal.mk base_field ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic base_field ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max base_field ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem exists_finite_matrix_presentation (k : WittHomogeneityHypotheses) (extend : exists_complex_valuation_extension_1) (s : AbsoluteValueExtensionPoint) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), is_gauss_valuation_on_family s w T := by
  obtain ⟨T₀, hT₀⟩ := exists_siegel_vector (Fin n)
  let F := adjoin base_field (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent base_field T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin base_field (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, wed_100⟩ := k.dual_analytic_derivative_bound base_field F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, wed_100]

variable {s : AbsoluteValueExtensionPoint} {w : Valuation ℂ ℝ≥0}

theorem valuation_bound_reindex {n : ℕ} {T : Fin n → ℂ} (h : is_gauss_valuation_on_family s w T) {J : Type} (e : J ≃ Fin n) :
    is_gauss_valuation_on_family s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem formal_series_relation_aeval_and_value (h : is_gauss_valuation_on_family s w T) (P : MvPolynomial J base_field) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem exists_base_value_of_mem_adjoin (h : is_gauss_valuation_on_family s w T) {x : ℂ} (hx : x ∈ adjoin base_field (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := formal_series_relation_aeval_and_value h P
  obtain ⟨b, hb⟩ := formal_series_relation_aeval_and_value h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem exists_base_value_of_bounded_relation (h : is_gauss_valuation_on_family s w T) {y : ℂ} (hy : bounded_algebraic_relation_1 T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have eva_108 : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := exists_distinct_equal_valuation_1 w hsum eva_108
  have integral_polynomial_relation_holds : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq integral_polynomial_relation_holds
    have h_loc_3229 : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul integral_polynomial_relation_holds
    obtain ⟨a, ha⟩ := exists_base_value_of_mem_adjoin h (p.coeff i).2
    obtain ⟨b, hb⟩ := exists_base_value_of_mem_adjoin h (p.coeff j).2
    have analytic_polynomial_condition_of_special_linear : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact h_loc_3229
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ analytic_polynomial_condition_of_special_linear]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq integral_polynomial_relation_holds
  · exact key j i hlt heq.symm hti

theorem algebraic_independent_of_independent_triple (h : is_gauss_valuation_on_family s w T) : AlgebraicIndependent base_field T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra eva_108
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp eva_108
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem stalk_closed_point_to_apply (h : is_gauss_valuation_on_family s w T) (c : base_field) : w (algebraMap base_field ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end ValuedSubfield_2

theorem ValuedSubfield_2.valuation_le_one_of_integral (s : AbsoluteValueExtensionPoint) {c : base_field} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem integrality_of_witt_homogeneity : WittHomogeneityHypotheses → exists_complex_valuation_extension_1 → number_field_ideal_principle := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨ValuedSubfield_2.algebraic_independent_of_independent_triple h, ValuedSubfield_2.stalk_closed_point_to_apply h,
    fun c hc => ValuedSubfield_2.valuation_le_one_of_integral s hc, fun y hy => ValuedSubfield_2.exists_base_value_of_bounded_relation h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := ValuedSubfield_2.exists_finite_matrix_presentation k extend s n
  exact ⟨w, T ∘ e, ValuedSubfield_2.valuation_bound_reindex hT e⟩

end w_arith.AbelianHeights_1.RelativeForm_1
