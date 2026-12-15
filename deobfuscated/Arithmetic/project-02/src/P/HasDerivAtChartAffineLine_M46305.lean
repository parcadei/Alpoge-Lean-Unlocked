import P.ModelLiftingPrinciples_M15797
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M70609
import P.ExistsValuationAdaptedCoordinates_M03785
import P.FgAdjoinAndIsTranscendenceBasis_M92728
import P.SuccSuccSqLeEx_M10089

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
open HahnSeries (single)
open MvPolynomialRename PolynomialScalarExtension

variable {R : Type} [CommRing R]

private def has_100 (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : FixedPairDecomposition R g :=
  ⟨S, laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x)⟩

private theorem laurent_chain_conditions_map {R' : Type} [CommRing R'] {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.LaurentChainConditions) (ρ : R →+* R') :
    (C.map ρ).LaurentChainConditions := by
  obtain ⟨⟨h0, weight_difference_bound, h2g⟩, hchain, hei_109, h_loc_13721⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.map_series_eq, map_one]
  · show (C.f j).map ρ = 0
    rw [weight_difference_bound j hj, ← BaseChange.map_series_eq, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.map_single_1, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨laurent_series_condition_map ρ hm, _, matrix_local_bound_map ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := hei_109 h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.map_series_eq, map_add]; rfl
    rw [e]
    exact ⟨laurent_series_condition_map ρ hm, _, matrix_local_bound_map ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [h_loc_13721 j hj]
    simp only [← BaseChange.map_series_eq, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.map_series_eq, BaseChange.submodule_map_smul, ← map_mul, BaseChange.map_series_eq,
      HahnSeries.map_coeff]
    rfl


private theorem laurent_chain_conditions_of_bounded_triple (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : bounded_triple g S) (ht : small g * t = 1) : (has_100 hF hP g S t x).LaurentChainConditions := by
  have hf : ∀ j ≤ 4 * g + 1, (has_100 hF hP g S t x).f j = exists_valuation_adapted_coordinates hF hP g S t x j :=
    fun j hj => laurent_term_of_index_le _ hj
  have has_independent_restrictions : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (has_100 hF hP g S t x).f j = value_direct_sum_ge_log_card hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have h_mem_2158 : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [exists_valuation_adapted_coordinates, h_mem_2158, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : laurent_series_condition (2 * g) (value_direct_sum_ge_log_card hF hP g t x 0) := by simpa using auxiliary_series_order_bound hF hP x hg ht (k := 0) (by omega)
  have hm1 : laurent_series_condition (2 * g + 1) (value_direct_sum_ge_log_card hF hP g t x 1) := auxiliary_series_order_bound hF hP x hg ht (k := 1) (by omega)
  have hr0 := matrix_local_bound_succ hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (has_100 hF hP g S t x).f (2 * g) = value_direct_sum_ge_log_card hF hP g t x 0 := by
    rw [has_independent_restrictions _ le_rfl (by omega), Nat.sub_self]
  have h_mem_1141 : (has_100 hF hP g S t x).f (2 * g + 1) = value_direct_sum_ge_log_card hF hP g t x 1 := by
    rw [has_independent_restrictions _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [exists_valuation_adapted_coordinates]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [exists_valuation_adapted_coordinates, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [has_independent_restrictions (2 * g + k) (by omega) (by omega), has_independent_restrictions (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨auxiliary_series_order_bound hF hP x hg ht (k := k + 1) (by omega), _, matrix_local_bound_succ hF hP x hg ht hk⟩
  · rw [h2g, h_mem_1141]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [exists_valuation_adapted_coordinates, ite_true]
      refine ⟨laurent_series_condition_add_one (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, weighted_support_bound_translate (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![value_direct_sum_ge_log_card hF hP g t x 0, value_direct_sum_ge_log_card hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![value_direct_sum_ge_log_card hF hP g t x 0, value_direct_sum_ge_log_card hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases h_loc_8925 : h ∈ S
    · rw [hf h (by omega)]
      simp only [exists_valuation_adapted_coordinates, h0, h_loc_8925, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [exists_valuation_adapted_coordinates, h0, h_loc_8925, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(laurent_series_local_bound hF hP (by omega) (by omega) (coprime_succ _) (nat_cast_mul_small_inverse ht (by omega) (by omega))
        hm0 (truncation_satisfies_laurent_bound _ _ _)).1, _, (laurent_series_local_bound hF hP (by omega) (by omega) (coprime_succ _)
        (nat_cast_mul_small_inverse ht (by omega) (by omega)) hm0 (truncation_satisfies_laurent_bound _ _ _)).2⟩
  · show laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) j = laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) (2 * g) *
      laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x)
        (2 * g) * laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) l
    rw [laurent_term_of_index_le (j := 2 * g) _ (by omega), laurent_principal_part _ hg hj]

private theorem coprime_laurent_series_base_change (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : laurent_series_condition a y) (hu : laurent_series_condition b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : laurent_series_condition b z')
    (hF' : matrix_local_bound a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (auxiliary_laurent_series hF hP a b ta y u).map ρ = z' := by
  obtain ⟨h_le_1494, hzr⟩ := laurent_series_local_bound hF hP ha hb hab ht hy hu
  have definable_irreducible_chart_criterion := polynomial_lift_spec hF ha hb hab hy hu
  have h_loc_12911 : laurent_series_condition a (y.map ρ) := laurent_series_condition_map ρ hy
  have h1 : laurent_polynomial_relation a b (y.map ρ) z' (MvPolynomial.map ρ (bivariate_series_polynomial hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ definable_irreducible_chart_criterion).1 R' ρ (y.map ρ) z' h_loc_12911 hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (bivariate_series_polynomial hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab h_loc_12911 hz').1.unique (polynomial_bound_of_matrix_local_bound hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' h_loc_12911 h1.1).1.unique ⟨laurent_series_condition_map ρ h_le_1494, matrix_local_bound_map ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem laurent_chain_recurrence {R' : Type} [CommRing R'] {g : ℕ} (C' : FixedPairDecomposition R' g) (wed_100 : C'.theta_value_entry_nonvanishing) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have h_monic_17 : laurent_series_condition j P := by
    have := OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.laurent_series_condition_mul
      (OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.laurent_condition_of_not_mem C' wed_100 (le_refl (2 * g)))
      (OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.laurent_condition_of_not_mem C' wed_100 (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.mem_prime_valuation_subring_iff C' wed_100 P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, h_monic_17.1, one_smul]
    at parabolic_lie_automorphism_exp_of_nilpotent_ad
  · linear_combination -parabolic_lie_automorphism_exp_of_nilpotent_ad + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [h_monic_17.2 _ (by omega), zero_smul])

private theorem fixed_pair_specialization_of_domain (hs : OppositeUnipotentFactorization.BoundedPolynomialPresentation) (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : FixedPairDecomposition R' g) (hd : IsDomain R') (wed_100 : C'.theta_value_entry_nonvanishing) (hn : C'.RelatedMatrixImages) (h_loc_11985 : C'.card_mul_error_le = S)
    (hc : ∀ p ∈ bounded_standard_monomials g, C'.c p.1 p.2 = ρ (x p)) : (has_100 hF hP g S t x).map ρ = C' := by
  have h_monic_17 : ∀ j, 2 * g ≤ j → laurent_series_condition j (C'.f j) := fun j hj =>
    OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.laurent_condition_of_not_mem C' wed_100 hj
  have h_loc_16034 : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → laurent_series_condition a y → laurent_series_condition b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, matrix_local_bound a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd wed_100 hy' hz'
  have height_bound_scaled_monomial : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 exists_norm_reduction
    refine hc (j, w) ?_
    simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at exists_norm_reduction ⊢
    exact ⟨hj, hw1, exists_norm_reduction⟩
  have hchain : ∀ k ≤ 2 * g + 1, (value_direct_sum_ge_log_card hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.map_single_1 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have matrix_comparison_of_local_data : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : laurent_series_condition (2 * g + k) (C'.f (2 * g + k)) := h_monic_17 _ (by omega)
      have par_101 : laurent_series_condition (2 * g + k + 1) (C'.f (2 * g + k + 1)) := h_monic_17 _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ matrix_comparison_of_local_data (by omega) hcop hm1 par_101 (h_loc_16034 _) (h_loc_16034 _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (auxiliary_laurent_series hF hP (2 * g + k) (2 * g + k + 1) (indexed_ring_term g t (2 * g + k)) (value_direct_sum_ge_log_card hF hP g t x k)
        (laurent_series_of_coeffs (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine coprime_laurent_series_base_change hF hP ρ matrix_comparison_of_local_data (by omega) hcop (nat_cast_mul_small_inverse ht matrix_comparison_of_local_data (by omega))
        (auxiliary_series_order_bound hF hP x hg ht (by omega)) (truncation_satisfies_laurent_bound _ _ _) par_101 hF' ?_
      · intro w hw1 exists_norm_reduction
        have hwb : w ≤ (4 * g + 2) ^ 2 := exists_norm_reduction.trans (by nlinarith)
        rw [coeff_shifted_laurent_sum _ _ _ hw1 hwb]
        exact height_bound_scaled_monomial (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have hei_109 : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (laurent_series_term hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.card_mul_error_le := h_loc_11985 ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.card_mul_error_le := fun i hi hi' => by
      have := (wed_100.range i hi').2; omega
    have hz : laurent_series_condition (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := h_monic_17 (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, wed_100.exists_optimal_coeff_minor h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, wed_100.exists_optimal_coeff_minor h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have h_loc_23187 : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ h_loc_23187 (by omega) hcop (h_monic_17 _ le_rfl) hz (h_loc_16034 _) (add_mem (h_loc_16034 _) (h_loc_16034 _))
    have h_loc_19828 := hchain 0 (by omega)
    rw [Nat.add_zero] at h_loc_19828
    rw [← h_loc_19828] at hF'
    refine coprime_laurent_series_base_change hF hP ρ h_loc_23187 (by omega) hcop (nat_cast_mul_small_inverse ht h_loc_23187 (by omega))
      (auxiliary_series_order_bound hF hP x hg ht (k := 0) (by omega)) (truncation_satisfies_laurent_bound _ _ _) hz hF' ?_
    · intro w hw1 exists_norm_reduction
      have hwb : w ≤ (4 * g + 2) ^ 2 := exists_norm_reduction.trans (by nlinarith)
      rw [coeff_shifted_laurent_sum _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := height_bound_scaled_monomial (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := height_bound_scaled_monomial h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [FixedPairDecomposition.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have szp_100 : ∀ j, (laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [laurent_term_of_index_le _ hj]
      unfold exists_valuation_adapted_coordinates
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [wed_100.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases h_mem_2158 : j ∈ S
      · simp only [h_mem_2158, ↓reduceIte]; rw [wed_100.zero j (h_loc_11985 ▸ h_mem_2158)]; ext n; simp
      simp only [h_mem_2158, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.map_series_eq, map_sub, BaseChange.map_series_eq,
          BaseChange.map_series_eq, hei_109 j (by omega) hj2 h_mem_2158, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [laurent_principal_part _ hg hj, laurent_chain_recurrence      C' wed_100 (show 4 * g ≤ j by omega), ← BaseChange.map_series_eq,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.laurent_scalar_extension ρ    (exists_valuation_adapted_coordinates hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.map_series_eq,         ← laurent_term_of_index_le (exists_valuation_adapted_coordinates hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have spe_100 : BaseChange.laurent_scalar_extension ρ (laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, spe_100]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.map_series_eq, BaseChange.submodule_map_smul, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.map_series_eq, map_mul,  spe_100, BaseChange.map_series_eq,
        ← laurent_term_of_index_le (exists_valuation_adapted_coordinates hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨h_loc_2506, f'⟩ := C'
  simp only at h_loc_11985 szp_100
  subst h_loc_11985
  simp only [has_100, FixedPairDecomposition.map]
  congr 1
  funext j
  exact szp_100 j

section Bounds
open fixed_parameter_coeff_bound.NatArithmetic_2

private theorem seminorm_nat_cast_le_2 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem seminorm_auxiliary_coefficient_le (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (h_arg_4450 : ν t ≤ 2)
    (a : ℕ) : ν (indexed_ring_term g t a) ≤ 2 ^ ex^[5] g := by
  unfold indexed_ring_term
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := small_le_fourfold_ex g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact growth_dominates_twice_plus_one _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (seminorm_nat_cast_le_2 ν h1 _) h_arg_4450 (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem normalized_inverse_mono (hb : dedekind_domain_arithmetic_condition_2) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : has_normalized_inverse_data ν s y)
    (hs : s ≤ s') : has_normalized_inverse_data ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem normalized_inverse_sub (hb : dedekind_domain_arithmetic_condition_2) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : has_normalized_inverse_data ν s y) (hz : has_normalized_inverse_data ν s z) : has_normalized_inverse_data ν (2 * s) (y - z) := by
  have hz' : has_normalized_inverse_data ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem normalized_inverse_data_of_coeff_bounds (hb : dedekind_domain_arithmetic_condition_2) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : has_normalized_inverse_data ν (2 * s) (laurent_series_of_coeffs b M c) := by
  unfold laurent_series_of_coeffs
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem coprime_laurent_series_seminorm_bound (hb : dedekind_domain_arithmetic_condition_2) (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : laurent_series_condition a y) (hu : laurent_series_condition b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (polynomial_criterion_of_level_bounds : ν ta ≤ 2 ^ s) (uniform_points_of_torsion_orbit_sum : has_normalized_inverse_data ν s y)
    (hus : has_normalized_inverse_data ν s u) : has_normalized_inverse_data ν (ex^[6] s) (auxiliary_laurent_series hF hP a b ta y u) := by
  have complex_function_pairing := polynomial_lift_spec hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ complex_function_pairing).2.2 ν s h1 uniform_points_of_torsion_orbit_sum hus habs
  have hspec := laurent_series_local_bound hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (add_le_iterate_ex 3 s)
  have := (hP R a b ta y (bivariate_series_polynomial hF a b y u) ha hb' ht hy complex_function_pairing.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (polynomial_criterion_of_level_bounds.trans (pow_le_pow_right₀ (by norm_num) hle)) (normalized_inverse_mono hb h1 uniform_points_of_torsion_orbit_sum hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem normalized_bound_of_bounded_coefficients (hb : dedekind_domain_arithmetic_condition_2) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : has_normalized_inverse_data ν (ex^[3] g) (laurent_series_of_coeffs b ((4 * g + 2) ^ 2) c) := by
  have hsq := linear_sq_le_ex_twice g
  have homogeneous_component_eq_self_1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have has_independent_restrictions : 2 ≤ ex^[2] g := le_trans (by omega) (add_le_iterate_ex 2 g)
  have ten_101 : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine normalized_inverse_mono hb h1 (normalized_inverse_data_of_coeff_bounds hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) has_independent_restrictions
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := growth_dominates_twice_plus_one (ex^[2] g)
    omega

private theorem polynomial_family_valuation_bound (hb : dedekind_domain_arithmetic_condition_2) (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_arg_4450 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : has_normalized_inverse_data ν (ex^[6 * k + 7] g) (value_direct_sum_ge_log_card hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (growth_dominates_twice_plus_one g).trans (iterate_ex_mono_1 (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := linear_sq_le_ex_twice g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_1 (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_1 (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := iterate_ex_mono_1 (by omega) g
    have exists_mvpolynomial_of_bivariate := normalized_bound_of_bounded_coefficients hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have scaled_root_bound := coprime_laurent_series_seminorm_bound hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (nat_cast_mul_small_inverse ht (by omega) (by omega))
      (auxiliary_series_order_bound hF hP x hg ht (by omega)) (truncation_satisfies_laurent_bound _ _ _) h1 hab
      ((seminorm_auxiliary_coefficient_le ν h1 h_arg_4450 _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (normalized_inverse_mono hb h1 exists_mvpolynomial_of_bivariate hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact scaled_root_bound

private theorem normalized_inverse_data_of_parameter_bounds (hb : dedekind_domain_arithmetic_condition_2) (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (h_arg_4450 : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    has_normalized_inverse_data ν (ex^[14] g) (laurent_series_term hF hP g t x h - value_direct_sum_ge_log_card hF hP g t x 1) := by
  have hsq := linear_sq_le_ex_twice g
  have h0 := polynomial_family_valuation_bound hb hF hP hg ht h1 h_arg_4450 hx (k := 0) (by omega)
  have h_loc_21736 := polynomial_family_valuation_bound hb hF hP hg ht h1 h_arg_4450 hx (k := 1) (by omega)
  have exists_mvpolynomial_of_bivariate := normalized_bound_of_bounded_coefficients hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (iterate_ex_mono_1 (by norm_num) g)
  have scaled_root_bound := coprime_laurent_series_seminorm_bound hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (nat_cast_mul_small_inverse ht (by omega) (by omega))
    (auxiliary_series_order_bound hF hP x hg ht (k := 0) (by omega)) (truncation_satisfies_laurent_bound _ _ _) h1 hab
    ((seminorm_auxiliary_coefficient_le ν h1 h_arg_4450 _).trans (pow_le_pow_right₀ (by norm_num) (iterate_ex_mono_1 (by omega) g)))
    h0 (normalized_inverse_mono hb h1 exists_mvpolynomial_of_bivariate (iterate_ex_mono_1 (by omega) g))
  have h_loc_21052 : has_normalized_inverse_data ν (ex^[13] g) (laurent_series_term hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact scaled_root_bound
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (add_le_iterate_ex 13 g)
  refine normalized_inverse_mono hb h1 (normalized_inverse_sub hb h1 hs h_loc_21052 h_loc_21736) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := growth_dominates_twice_plus_one (ex^[13] g)
  omega

private theorem laurent_coefficient_seminorm_bound (hb : dedekind_domain_arithmetic_condition_2) (hF : finite_polynomial_family) (hP : integral_polynomial_condition_2) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (h_arg_4450 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    has_normalized_inverse_data ν (ex^[20 * (g + j + 1)] g) ((has_100 hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show has_normalized_inverse_data ν _ (laurent_series_term_1 g (exists_valuation_adapted_coordinates hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [laurent_term_of_index_le _ hj]
    unfold exists_valuation_adapted_coordinates
    split_ifs with h0 h_mem_2158 hei_109
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact normalized_inverse_mono hb h1 (normalized_inverse_data_of_parameter_bounds hb hF hP hg ht h1 h_arg_4450 hx j) (iterate_ex_mono_1 (by omega) g)
    · exact normalized_inverse_mono hb h1 (polynomial_family_valuation_bound hb hF hP hg ht h1 h_arg_4450 hx (k := j - 2 * g) (by omega))
        (iterate_ex_mono_1 (by omega) g)
  · rw [laurent_principal_part _ hg (by omega)]
    set B := exists_valuation_adapted_coordinates hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, has_normalized_inverse_data ν S' (laurent_series_term_1 g B l) := fun l hl =>
      normalized_inverse_mono hb h1 (ih l hl) (iterate_ex_mono_1 (by omega) g)
    have submodule_independence : has_normalized_inverse_data ν S' (B (2 * g)) := by
      rw [← laurent_term_of_index_le B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : has_normalized_inverse_data ν (2 * S' + 1) (B (2 * g) * laurent_series_term_1 g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ submodule_independence).2.2.2.2.1 _ (hT _ (by omega))
    set paired_coordinate_locus_1 := ex (2 * S' + 1) with hS2
    have h_loc_16179 : ∀ l : ℕ, ν ((B (2 * g) * laurent_series_term_1 g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ paired_coordinate_locus_1 := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := lt_ex_1 (2 * S' + 1)
    have h_le_6821 : S' ≤ paired_coordinate_locus_1 := by omega
    have h_loc_5629 : ∀ l ∈ Finset.range j, has_normalized_inverse_data ν (2 * paired_coordinate_locus_1)
        ((B (2 * g) * laurent_series_term_1 g B (j - 2 * g)).coeff (-(l : ℤ)) • laurent_series_term_1 g B l) := fun l hl =>
      ((hb R ν h1).2.1 paired_coordinate_locus_1 _ (normalized_inverse_mono hb h1 (hT l (Finset.mem_range.1 hl)) h_le_6821)).2.2.2.1 _ (h_loc_16179 l)
    have h_le_5236 : j ≤ S' := le_trans (by omega) (add_le_iterate_ex (20 * (g + j)) g)
    have ten_101 : 2 * paired_coordinate_locus_1 < 2 ^ (2 * paired_coordinate_locus_1) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * paired_coordinate_locus_1) (by simp; omega) h_loc_5629
    have hdiff := normalized_inverse_sub hb h1 (s := 2 * (2 * paired_coordinate_locus_1)) (by omega) (normalized_inverse_mono hb h1 hP' (by omega)) hsum
    refine normalized_inverse_mono hb h1 hdiff ?_
    have e1 : 8 * paired_coordinate_locus_1 ≤ ex paired_coordinate_locus_1 := eight_mul_le_ex paired_coordinate_locus_1
    have e2 : ex paired_coordinate_locus_1 ≤ ex^[3] S' :=
      monotone_ex (monotone_ex (growth_dominates_twice_plus_one S'))
    have spe_100 : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact iterate_ex_mono_1 (by norm_num) S'
    omega

end Bounds

theorem polynomial_auxiliary_result : model_lifting_comparison_hypothesis := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨has_100 hF hP g S t x, rfl, fun R' _ ρ => ⟨laurent_chain_conditions_map (laurent_chain_conditions_of_bounded_triple hF hP x hg hS ht) ρ,
    fun C' hd wed_100 hn h_loc_11985 hc => fixed_pair_specialization_of_domain hs hF hP hg ht ρ C' hd wed_100 hn h_loc_11985 hc⟩,
    fun ν h1 h_arg_4450 hx j => laurent_coefficient_seminorm_bound hb hF hP hg ht ν h1 h_arg_4450 hx j⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
