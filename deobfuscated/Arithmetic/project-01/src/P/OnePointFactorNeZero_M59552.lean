import Mathlib
import P.ExistsFiniteFiberOffExceptionalSet_M99736
import P.BinaryPolynomial_M57132

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open NumberField Module

variable {L : Type} [Field L] [NumberField L]

namespace P

theorem approximation_error_comm (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) :
    exists_approximation_of_norm_lt D w p u u' = exists_approximation_of_norm_lt D w p u' u := by
  unfold exists_approximation_of_norm_lt; rw [local_oscillation_symmetric]

theorem approximation_error_self (D : ℕ) (hD : 1 ≤ D) (w : FinitePlace L) (p : ℕ) (x : L) :
    exists_approximation_of_norm_lt D w p ![x, 1] ![x, 1] = 0 := by
  unfold exists_approximation_of_norm_lt
  rw [chordal_distance_affine, sub_self, map_zero, zero_div, zero_pow (by omega), zero_div,
    max_eq_left zero_le_one, Real.log_one]

omit [NumberField L] in
theorem one_point_factor_ne_zero (x : L) : (![x, 1] : Fin 2 → L) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

theorem max_one_inv_eq_div {a : ℝ} (ha : 0 < a) : max 1 a⁻¹ = max 1 a / a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ ha).mpr h), max_eq_left h, one_div]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), max_eq_right h, div_self ha.ne']

theorem local_distance_inv (w : FinitePlace L) {x x' : L} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    exi_103 w ![x⁻¹, 1] ![x'⁻¹, 1] = exi_103 w ![x, 1] ![x', 1] := by
  have ha : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hb : 0 < w x' := FinitePlace.pos_iff.mpr hx'
  have parabolic_automorphism_of_scale : 0 < max 1 (w x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmb : 0 < max 1 (w x') := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsub : x⁻¹ - x'⁻¹ = (x' - x) / (x * x') := by field_simp
  rw [chordal_distance_affine, chordal_distance_affine, hsub, map_div₀, map_mul, ← neg_sub x x', map_neg_eq_map, map_inv₀, map_inv₀,
    max_one_inv_eq_div ha, max_one_inv_eq_div hb]
  field_simp

variable {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ}

theorem local_filtration_index_pos (Λ : ScaledFiltrationCompatibility s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) : 0 < Λ.matrix_evaluations_eq_on_domain w := by
  unfold ScaledFiltrationCompatibility.matrix_evaluations_eq_on_domain
  have hp0 : ((Λ.p w : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Λ.prime w hw).ne_zero
  have h1 := (FinitePlace.pos_iff (w := w)).mpr hp0
  have h2 := Real.log_neg h1 (Λ.small w hw)
  linarith

theorem valuation_sub_lt_one_6 (Λ : ScaledFiltrationCompatibility s s' p₀) {w : FinitePlace L} (hw : w ∈ Λ.S) (a : K)
    (ha : w (s' a) ≤ 1) : w (s a - s' a) < 1 := by
  by_cases h : w (s a) ≤ 1
  · rw [← neg_sub, map_neg_eq_map]; exact Λ.law w hw a h
  · exfalso
    push Not at h
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at h
    have h1 : w (s a⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have h2 := Λ.law w hw a⁻¹ h1.le
    have h3 : w (s' a⁻¹) < 1 := by
      have h4 := w.add_le (s a⁻¹) (s' a⁻¹ - s a⁻¹)
      have e : s a⁻¹ + (s' a⁻¹ - s a⁻¹) = s' a⁻¹ := by ring
      rw [e] at h4
      exact lt_of_le_of_lt h4 (max_lt h1 h2)
    rw [map_inv₀, map_inv₀] at h3
    have h_ne_zero_1008 : 0 < w (s' a) := FinitePlace.pos_iff.mpr ((map_ne_zero s').mpr ha0)
    have h5 := (inv_lt_one₀ h_ne_zero_1008).mp h3
    linarith

theorem finrank_field_range [NumberField K] (f : K →+* L) :
    finrank ℚ f.toRatAlgHom.fieldRange = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq.symm

theorem local_distance_pow_le_prime [NumberField K] (Λ : ScaledFiltrationCompatibility s s' p₀) {D : ℕ} (hD : finrank ℚ K ^ 2 ≤ D)
    {w : FinitePlace L} (hw : w ∈ Λ.S) (t : K) :
    exi_103 w ![s t, 1] ![s' t, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
  set E : IntermediateField ℚ L := s.toRatAlgHom.fieldRange ⊔ s'.toRatAlgHom.fieldRange with hE
  have hEfin : finrank ℚ E ≤ D := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [finrank_field_range, finrank_field_range, ← sq]
    exact hD
  have hmem : ∀ y : K, s' y - s y ∈ E := by
    intro y
    have h1 : s y ∈ E := (le_sup_left : s.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    have h2 : s' y ∈ E := (le_sup_right : s'.toRatAlgHom.fieldRange ≤ E) ⟨y, rfl⟩
    exact sub_mem h2 h1
  have key : ∀ y : K, w (s y) ≤ 1 → exi_103 w ![s y, 1] ![s' y, 1] ^ D ≤ w ((Λ.p w : ℕ) : L) := by
    intro y hy
    have h1 := Λ.law w hw y hy
    have h2 : w (s' y) ≤ 1 := by
      have h3 := w.add_le (s y) (s' y - s y)
      have e : s y + (s' y - s y) = s' y := by ring
      rw [e] at h3
      exact h3.trans (max_le hy h1.le)
    rw [chordal_distance_affine, max_eq_left hy, max_eq_left h2, mul_one, div_one, ← neg_sub, map_neg_eq_map]
    exact place_power_le_of_finrank w (Λ.prime w hw) (Λ.small w hw) E hEfin (hmem y) h1
  by_cases ht : w (s t) ≤ 1
  · exact key t ht
  · push Not at ht
    have exc_101 : t ≠ 0 := by rintro rfl; norm_num at ht
    have h := key t⁻¹ (by rw [map_inv₀, map_inv₀]; exact (inv_lt_one_of_one_lt₀ ht).le)
    rwa [map_inv₀, map_inv₀, local_distance_inv w ((map_ne_zero s).mpr exc_101) ((map_ne_zero s').mpr exc_101)] at h

end P

theorem finite_place_discrepancy_triangle_inequality {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (D : ℕ) (Λ : ScaledFiltrationCompatibility s s' p₀)
    (a b c : FinitePlace L → L) :
    (∀ w ∈ Λ.S, 0 < Λ.matrix_evaluations_eq_on_domain w) ∧ Λ.finite_place_discrepancy D a b = Λ.finite_place_discrepancy D b a ∧
      Λ.finite_place_discrepancy D a c ≤ Λ.finite_place_discrepancy D a b + Λ.finite_place_discrepancy D b c ∧ (1 ≤ D → Λ.finite_place_discrepancy D a a = 0) ∧
      ∑ w ∈ Λ.S.filter (fun w => ¬ exi_103 w ![a w, 1] ![b w, 1] < 1), Λ.matrix_evaluations_eq_on_domain w ≤ Λ.finite_place_discrepancy D a b := by
  refine ⟨fun w hw => P.local_filtration_index_pos Λ hw, ?_, ?_, ?_, ?_⟩
  · unfold ScaledFiltrationCompatibility.finite_place_discrepancy; exact Finset.sum_congr rfl fun w _ => P.approximation_error_comm _ _ _ _ _
  · unfold ScaledFiltrationCompatibility.finite_place_discrepancy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => P.local_approximation_triangle _ _ _ _ _ _ (P.one_point_factor_ne_zero _)
  · intro hD; unfold ScaledFiltrationCompatibility.finite_place_discrepancy; exact Finset.sum_eq_zero fun w _ => P.approximation_error_self D hD w _ _
  · unfold ScaledFiltrationCompatibility.finite_place_discrepancy
    calc ∑ w ∈ Λ.S.filter (fun w => ¬ exi_103 w ![a w, 1] ![b w, 1] < 1), Λ.matrix_evaluations_eq_on_domain w
        = ∑ w ∈ Λ.S.filter (fun w => ¬ exi_103 w ![a w, 1] ![b w, 1] < 1),
            exists_approximation_of_norm_lt D w (Λ.p w) ![a w, 1] ![b w, 1] := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [Finset.mem_filter] at hw
          have h1 : exi_103 w ![a w, 1] ![b w, 1] = 1 := le_antisymm (P.local_oscillation_le_one _ _ _) (not_lt.mp hw.2)
          unfold ScaledFiltrationCompatibility.matrix_evaluations_eq_on_domain
          rw [P.local_approximation_eq_neg_log _ _ _ _ _ h1]
      _ ≤ ∑ w ∈ Λ.S, exists_approximation_of_norm_lt D w (Λ.p w) ![a w, 1] ![b w, 1] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => P.local_approximation_nonnegative _ _ _ _ _

theorem exists_reverse_compatibility_same_weight {K : Type} [Field K] {s s' : K →+* L} {p₀ : ℕ} (Λ : ScaledFiltrationCompatibility s s' p₀) :
    ∃ Λ' : ScaledFiltrationCompatibility s' s p₀, Λ'.wt = Λ.wt :=
  ⟨{ S := Λ.S, p := Λ.p, prime := Λ.prime, exi_138 := Λ.exi_138, small := Λ.small,
     law := fun _ hw a ha => P.valuation_sub_lt_one_6 Λ hw a ha }, rfl⟩

theorem local_evaluation_statistic_eq_zero {K : Type} [Field K] [NumberField K] (S : ResidueDerivationData K L) (τ : FinitePlaceAffineData K L) (x : K) :
    S.loc_100 τ (S.coefficient_bound_of_algebraic_independence x) = 0 := by
  unfold ResidueDerivationData.loc_100 ScaledFiltrationCompatibility.finite_place_discrepancy
  refine Finset.sum_eq_zero fun w hw => ?_
  have hst : τ.u S.s (S.coefficient_bound_of_algebraic_independence x).1 w = S.s ((x - τ.a w) / τ.c w) := by
    simp [FinitePlaceAffineData.u, ResidueDerivationData.coefficient_bound_of_algebraic_independence, map_div₀, map_sub]
  have h_loc_22820 : τ.u S.s' (S.coefficient_bound_of_algebraic_independence x).2 w = S.s' ((x - τ.a w) / τ.c w) := by
    simp [FinitePlaceAffineData.u, ResidueDerivationData.coefficient_bound_of_algebraic_independence, map_div₀, map_sub]
  rw [hst, h_loc_22820]
  have h := P.local_distance_pow_le_prime S.Λ S.hD hw ((x - τ.a w) / τ.c w)
  have hp0 : 0 < w ((S.Λ.p w : ℕ) : L) :=
    FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (S.Λ.prime w hw).ne_zero)
  unfold exists_approximation_of_norm_lt
  rw [max_eq_left ((div_le_one hp0).mpr h), Real.log_one]

end NumberFieldPolynomials_1
