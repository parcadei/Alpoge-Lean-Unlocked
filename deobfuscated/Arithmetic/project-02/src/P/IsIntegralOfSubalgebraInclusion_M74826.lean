import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open Polynomial IntermediateField

section FixedPairDecomposition

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem valuation_exponent_eq_of_close (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (P : Place_1 k F) {n : ℤ} {a b : F}
    (h : P.finrank_le_sum_local_contributions n (a - b)) (hb : b ≠ 0) (admissible_forms_criterion : P.valuation_pow_degree_le_of_total_degree_le b < n) : a ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le a = P.valuation_pow_degree_le_of_total_degree_le b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.valuation_neg hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le b + 1) a := Or.inr (by omega)
    have h2 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le b + 1) (a - b) := P.place_order_antitone (by omega) h
    have h3 := P.local_bound_sub hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le b) (a - b) := P.place_order_antitone admissible_forms_criterion.le h
    have h2 := hA k F P (P.valuation_pow_degree_le_of_total_degree_le b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.filtration_iff_le_valuation ha).mp h2

private theorem submodule_exponent_prod (hM : intermediate_field_polynomial_condition_52) (P : Place_1 k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (∏ i ∈ s, x i) = ∑ i ∈ s, P.valuation_pow_degree_le_of_total_degree_le (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.neighborhood_condition_prod hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem exists_uniformizer_avoiding_finite_places (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hP : polynomial_extension_condition_13)
    (hW : intermediate_polynomial_condition) (S : Finset (Place_1 k F)) (Q : Place_1 k F) :
    ∃ π : F, π ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.valuation_pow_degree_le_of_total_degree_le π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.exists_bounded_homogeneous_reduction else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have to_homogeneous_elimination_data := Q.rec_101 hP
  obtain ⟨uniformizer_ne_zero_1, h_mem_2293⟩ := valuation_exponent_eq_of_close hM hA Q hQ (Q.homogeneous_reduction_ne_zero hP) (by omega)
  refine ⟨π, uniformizer_ne_zero_1, h_mem_2293.trans to_homogeneous_elimination_data, fun Q' hQ' eva_108 => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [eva_108, ↓reduceIte] at h
  have h1 := Q'.neighborhood_condition_prod hM
  rw [(valuation_exponent_eq_of_close hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem valuation_overring_eq_of_ne_top (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13)
    (P : Place_1 k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra eva_108
  obtain ⟨a, h_loc_11090, h_loc_18871⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm eva_108))
  have ha0 : a ≠ 0 := fun h => h_loc_18871 (h ▸ P.R.zero_mem)
  have h_le_4113 : P.valuation_pow_degree_le_of_total_degree_le a < 0 := by
    have h := (hR k F P a).not.mp h_loc_18871
    simp only [Place_1.finrank_le_sum_local_contributions, not_or, not_le] at h
    exact h.2
  have mem_base_of_mem_dvr_localizations : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hP
  have exc_101 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have h_loc_1606 : ∀ n : ℕ, P.exists_bounded_homogeneous_reduction ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ exc_101) (by rw [P.valuation_exponent_pow hM exc_101, mem_base_of_mem_dvr_localizations]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.valuation_pow_degree_le_of_total_degree_le a := ⟨(-P.valuation_pow_degree_le_of_total_degree_le a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.exists_bounded_homogeneous_reduction ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ exc_101)
  have polynomial_bound_of_arithmetic_point : P.valuation_pow_degree_le_of_total_degree_le (a * P.exists_bounded_homogeneous_reduction ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ exc_101), P.valuation_exponent_pow hM exc_101, mem_base_of_mem_dvr_localizations]
    omega
  have h_loc_11579 : (a * P.exists_bounded_homogeneous_reduction ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.valuation_exponent_inv_3 hM hu0, polynomial_bound_of_arithmetic_point]; simp)
  have h_loc_3363 : P.exists_bounded_homogeneous_reduction⁻¹ ∈ W := by
    have h : P.exists_bounded_homogeneous_reduction⁻¹ = a * P.exists_bounded_homogeneous_reduction ^ m * (a * P.exists_bounded_homogeneous_reduction ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem h_loc_11090 (hle (h_loc_1606 _))) (hle h_loc_11579)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · rw [analytic_polynomial_condition_of_special_linear]
    exact W.zero_mem
  by_cases h_loc_25128 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le b
  · exact hle (hmem b analytic_polynomial_condition_of_special_linear h_loc_25128)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.valuation_pow_degree_le_of_total_degree_le b := ⟨(-P.valuation_pow_degree_le_of_total_degree_le b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.exists_bounded_homogeneous_reduction ^ j ∈ P.R :=
    hmem _ (mul_ne_zero analytic_polynomial_condition_of_special_linear (pow_ne_zero _ exc_101))
      (by rw [hM k F P _ _ analytic_polynomial_condition_of_special_linear (pow_ne_zero _ exc_101), P.valuation_exponent_pow hM exc_101, mem_base_of_mem_dvr_localizations]; omega)
  have h : b = b * P.exists_bounded_homogeneous_reduction ^ j * P.exists_bounded_homogeneous_reduction⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ exc_101, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem h_loc_3363 j)

end FixedPairDecomposition

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

omit [IsCurveFunctionField k F] [IsCurveFunctionField k E] in
private theorem mem_valuation_ring_iff_map_mem {P : Place_1 k F} {Q : Place_1 k E} (hQ : Q.rank_preserving_evaluation_bound F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [IsCurveFunctionField k E] in
private theorem is_integral_of_subalgebra_inclusion_2 (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13)
    (P : Place_1 k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have h_loc_21738 : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, h_loc_11000, h_ne_zero_128⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h_loc_21738
  have h_loc_2541 : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply h_loc_11000
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : Place_1 k E :=
    { R := V
      coefficient_map_eq := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact h_loc_2541 _ (P.coefficient_map_eq c)
      ne_top := fun h => h_ne_zero_128 (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.rank_preserving_evaluation_bound F = P := by
    apply Place_1.function_ext
    exact valuation_overring_eq_of_ne_top hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (h_loc_2541 a ha)) (comap_ne_top_of_algebraic Q)
  exact h_ne_zero_128 (hf Q hQ)

private theorem norm_order_nonneg_of_integral_above (hM : intermediate_field_polynomial_condition_52) (hR : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13)
    (h_loc_7541 : valuation_scaling_in_finite_extensions) (P : Place_1 k F) {f : E} (eq_zero_of_rat_mul_integral : f ≠ 0)
    (hf : ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P → f ∈ Q.R) :
    0 ≤ P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F f) ∧
      ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P → 0 < Q.valuation_pow_degree_le_of_total_degree_le f → 0 < P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := is_integral_of_subalgebra_inclusion_2 hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have stable_subspace_of_commuting_span : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [stable_subspace_of_commuting_span, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF eq_zero_of_rat_mul_integral
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have h_loc_25190 : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.valuation_pow_degree_le_of_total_degree_le c := by
    rw [hnorm, P.valuation_exponent_pow hM (mul_ne_zero h_loc_25190 hc0), hM k F P _ _ h_loc_25190 hc0,
      P.valuation_exponent_pow hM (neg_ne_zero.mpr one_ne_zero), P.order_neg_one hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have h_le_2187 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [h_loc_11950]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have h_loc_23712 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (mem_valuation_ring_iff_map_mem hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have h_le_1650 : 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le g := ((hR k E Q g).mp h_loc_23712).resolve_left hg0
  have h_loc_15537 : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E c) = Q.valuation_pow_degree_le_of_total_degree_le f + Q.valuation_pow_degree_le_of_total_degree_le g := by
    rw [h_loc_15537, Q.valuation_neg hM, hM k E Q f g eq_zero_of_rat_mul_integral hg0]
  have h2 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E c) = (Q.exists_integral_tuple_nonvanishing F : ℤ) * P.valuation_pow_degree_le_of_total_degree_le c := by
    rw [h_loc_7541 k F E Q c hc0, hQ]
  have hcpos : 0 < P.valuation_pow_degree_le_of_total_degree_le c := by
    rcases h_le_2187.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [h_loc_11950]
  positivity

end Ext

theorem intermediate_valuation_comparison_2 : valuation_extension_criterion_19 := by
  intro hSR h_loc_7541 _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have h_loc_18721 : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (x * y)) =
      P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F x) + P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have h_loc_12462 : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have h_loc_19356 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (x ^ n)) =
      n * P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) h_loc_12462, P.valuation_exponent_zpow_1 hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le g) → ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le u = 0) → P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (norm_order_nonneg_of_integral_above hM hR hP h_loc_7541 P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (norm_order_nonneg_of_integral_above hM hR hP h_loc_7541 P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.valuation_exponent_inv_3 hM hu, h Q hQ]; rfl)).1
    rw [h_loc_12462, P.valuation_exponent_inv_3 hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.valuation_pow_degree_le_of_total_degree_le π = 0 :=
    fun Q _ => exists_uniformizer_avoiding_finite_places hM hA hP hW S Q
  choose! π uniformizer_ne_zero_1 h_loc_6046 h_loc_19987 using hπ
  have h_mem_1340 : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.valuation_pow_degree_le_of_total_degree_le (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, h_loc_6046 Q hQ]
    · exact h_loc_19987 Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (norm_order_nonneg_of_integral_above hM hR hP h_loc_7541 P (uniformizer_ne_zero_1 Q hQ)
      (hreg _ fun Q' hQ' => by rw [h_mem_1340 Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [h_loc_6046 Q hQ]; norm_num)
    omega
  have hlo_102 : ∀ g : E, g ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F g) =
      ∑ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le g * P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.valuation_pow_degree_le_of_total_degree_le g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (uniformizer_ne_zero_1 Q hQ)
    have h_loc_20749 : ∀ Q' ∈ S, Q'.valuation_pow_degree_le_of_total_degree_le w = Q'.valuation_pow_degree_le_of_total_degree_le g := by
      intro Q' hQ'
      rw [hw, submodule_exponent_prod hM Q' S _ fun Q hQ => zpow_ne_zero _ (uniformizer_ne_zero_1 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.valuation_exponent_zpow_1 hM (uniformizer_ne_zero_1 Q' hQ'), h_loc_6046 Q' hQ', mul_one]
      · intro Q hQ eva_108
        rw [Q'.valuation_exponent_zpow_1 hM (uniformizer_ne_zero_1 Q hQ), h_loc_19987 Q hQ Q' hQ' (Ne.symm eva_108), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.valuation_exponent_inv_3 hM hw0, h_loc_20749 Q' hQ']
      ring
    have h_loc_18451 : P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F g) = P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [h_loc_18451, h_loc_18721 _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      submodule_exponent_prod hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (uniformizer_ne_zero_1 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact h_loc_19356 _ _ (uniformizer_ne_zero_1 Q hQ)
  set t : F := P.exists_bounded_homogeneous_reduction with ht
  have mem_base_of_mem_dvr_localizations : P.valuation_pow_degree_le_of_total_degree_le t = 1 := P.rec_101 hP
  have exc_101 : t ≠ 0 := P.homogeneous_reduction_ne_zero hP
  have h_loc_8926 : ∀ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E t) = Q.exists_integral_tuple_nonvanishing F := by
    intro Q hQ
    rw [h_loc_7541 k F E Q t exc_101, (hS Q).2 hQ, mem_base_of_mem_dvr_localizations, mul_one]
  have h_loc_2301 : ∀ Q ∈ S, 0 < Q.exists_integral_tuple_nonvanishing F := by
    intro Q hQ
    by_contra h0
    have h_loc_23187 : Q.exists_integral_tuple_nonvanishing F = 0 := by omega
    have h_loc_11950 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E t) = 0 := by rw [h_loc_8926 Q hQ, h_loc_23187]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.valuation_exponent_inv_3 hM ((_root_.map_ne_zero _).mpr exc_101), h_loc_11950]; rfl
    have hP' := (hR k F P t⁻¹).1 ((mem_valuation_ring_iff_map_mem ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero exc_101 h
    · rw [P.valuation_exponent_inv_3 hM exc_101, mem_base_of_mem_dvr_localizations] at h; omega
  have exists_weighted_homogeneous_monic_relation := hlo_102 (algebraMap F E t) ((_root_.map_ne_zero _).mpr exc_101)
  rw [Algebra.norm_algebraMap, P.valuation_exponent_pow hM exc_101, mem_base_of_mem_dvr_localizations, mul_one] at exists_weighted_homogeneous_monic_relation
  have hsum' : ∑ Q ∈ S, (Q.exists_integral_tuple_nonvanishing F : ℤ) * (P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.exists_integral_tuple_nonvanishing F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, exists_weighted_homogeneous_monic_relation]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [h_loc_8926 Q hQ]
  have hc : ∀ Q ∈ S, P.valuation_pow_degree_le_of_total_degree_le (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := h_loc_2301 Q hQ; omega
    · omega
  rw [hlo_102 f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end w_arith.IntermediateFieldIndependence_2
