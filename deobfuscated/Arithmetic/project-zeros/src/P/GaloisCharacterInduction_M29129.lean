module

public import P.ExistsInvolutiveConjugation_M36078
public import P.ExistsGaloisSeriesExtension_M28332
public import P.SubgroupCharacterSeriesFormula_M98843
public import P.EntireExtensionIdentity_M73415
public import P.FiniteUnramifiedAlgebraHoms_M78042
public import P.DirichletSeriesFactorization_M28572
public import P.AbsNormSpanRatInteger_M88604
public import P.HahnOrderZeroOfConstantNeZero_M02924
public import P.SumTwoIndicatorsAddConst_M14354
public import P.ExistsEntireOfOrderSumNonneg_M30959
public import P.ProdPowZpow_M82622
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem int_nonneg_of_cast_re_nonneg (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem average_induced_character_sum (hMI : subgroup_character_average_identity) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (character_order (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold character_order
  split_ifs <;> simp

theorem subgroup_character_sum_estimate {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (subgroup_character_value_1 (H i) (ψ i) 1 + ε * subgroup_character_value_1 (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem series_ne_zero_right_half_plane {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (h_monic_44 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [h_monic_44 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem character_order_weighted_identity {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (character_order (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (h_monic_44 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ character_order (ψ i) * Complex.exp (galois_series (subgroup_character_value_1 (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (galois_series χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [h_monic_44 i s hs],
    prod_zpow_mul_exp (s - 1) hs1 (fun i => character_order (ψ i)) (fun i => galois_series (subgroup_character_value_1 (H i) (ψ i)) s) n]
  have coefficient_linear_map_3 : galois_series χ s = ∑ i, (n i : ℂ) * galois_series (subgroup_character_value_1 (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g from funext hχ]
    exact FiniteModularConfigurations.galois_series_sum Finset.univ (fun i => (n i : ℂ)) (fun i => subgroup_character_value_1 (H i) (ψ i)) hs
  have hm' : ∑ i, (character_order (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [coefficient_linear_map_3, hm', zpow_natCast]

theorem complex_expansion_criterion (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (int_109 : dirichlet_series_condition) (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (h_loc_14536 : absolute_value_valuation_compatibility_6) (torsion_points : cyclic_character_sum_eq_centralizer_card_ite) (hMI : subgroup_character_average_identity)
    (hE : ∀ D : FiniteComplexExpansion (com_125.galois_prime_weight M), ∑ σ, D.exists_aeval_compatible_specialization 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.exists_aeval_compatible_specialization γ σ).re) → ∀ γ : ℝ, complex_character_condition (D.exists_aeval_compatible_specialization γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g)
    (hpos : finite_character_condition χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (galois_series χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, h_mem_1613⟩ := exists_involutive_conjugation (M := M)
  choose F hF h_monic_44 _ using fun i => exists_galois_series_extension hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_loc_23822 h_arg_11043 using fun i =>
    subgroup_character_series_formula hH hR (H i) (ψ i) (F i) (hF i) (h_monic_44 i) φ τ hτ
  have h_loc_25082 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    entire_extension_identity hH hR int_109 h_loc_1282 h_loc_14536 (H i) (ψ i) (F i) (hF i) (h_monic_44 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_loc_23822 i) (h_arg_11043 i)
  obtain ⟨D⟩ := finite_galois_prime_expansion (M := M) hH hR int_109 h_loc_1282 h_loc_14536 torsion_points hMI
  obtain ⟨constraint_indicator_product, dimension_eq, h_arg_8181, -⟩ := exists_galois_series_extension hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.exists_aeval_compatible_specialization γ σ = (analyticOrderNatAt constraint_indicator_product (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [dirichlet_series_factorization hR hMI D ⊤ 1 constraint_indicator_product dimension_eq h_arg_8181 γ]
    simp [subgroup_character_top_one]
  have h0 : ∑ σ, D.exists_aeval_compatible_specialization 0 σ = 0 := by
    rw [hθ 0]
    have eva_108 : constraint_indicator_product (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using series_ne_zero_at_half constraint_indicator_product dimension_eq h_arg_8181
    have h_loc_19828 : analyticOrderNatAt constraint_indicator_product (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact eva_108 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [h_loc_19828]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.exists_aeval_compatible_specialization γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have h_loc_22298 := hE D h0 hnn
  have h_loc_7286 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => series_ne_zero_right_half_plane (h_monic_44 i)
  have h_loc_21451 := average_induced_character_sum hMI H ψ n χ hχ
  rw [hm] at h_loc_21451
  have h_loc_17113 : ∑ i, n i * (character_order (ψ i) : ℤ) = m := by exact_mod_cast h_loc_21451.symm
  have hA := subgroup_character_sum_estimate H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := subgroup_character_sum_estimate H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := character_half_sum_nonneg χ hpos τ h_mem_1613
  have h_le_952 : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    int_nonneg_of_cast_re_nonneg _ _ (by rw [hB]; ring) hg1
  have h_measurable_7 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    int_nonneg_of_cast_re_nonneg _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have h_loc_11950 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.exists_aeval_compatible_specialization γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dirichlet_series_factorization hR hMI D (H i) (ψ i) (F i) (hF i) (h_monic_44 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact int_nonneg_of_cast_re_nonneg _ _ hsum (hpos _ (h_loc_22298 γ))
    · have key := fun i => completed_function_zero_bound (F i) (Ξ i) (character_order (ψ i)) (a i) (b i) (hF i) (h_loc_23822 i)
        (h_loc_7286 i) (h_arg_11043 i) z (h_loc_25082 i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (character_order (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ coordinate_field_const differential_coefficient_eval nat_matrix_to_real : ℤ, ∑ i, n i * (coordinate_field_const * (a i : ℤ) + differential_coefficient_eval * (b i : ℤ) - nat_matrix_to_real * (character_order (ψ i) : ℤ)) =
          coordinate_field_const * ∑ i, n i * (a i : ℤ) + differential_coefficient_eval * ∑ i, n i * (b i : ℤ) -
            nat_matrix_to_real * ∑ i, n i * (character_order (ψ i) : ℤ) := by
        intro coordinate_field_const differential_coefficient_eval nat_matrix_to_real
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, h_loc_17113]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have h_ne_zero_96 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_ne_zero_74 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_loc_10106 : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases h_loc_8439 : z = 0
        · rw [if_pos h_loc_8439, if_pos (hCA h_loc_8439)]
        · rw [if_neg h_loc_8439]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg h_ne_zero_96 h_measurable_7, mul_nonneg h_ne_zero_74 h_le_952, mul_nonneg (sub_nonneg.mpr h_loc_10106) hm0]
  obtain ⟨f, hf, hfe⟩ := exists_entire_of_order_sum_nonneg F n hF h_loc_7286 h_loc_11950
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs pairing_sub_left
    by_contra h_loc_17868
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i h_loc_23187
      apply h_loc_25082 i s h_loc_17868
      rw [h_arg_11043 i s hs, h_loc_23187, mul_zero]
    rw [hfe s hFs] at pairing_sub_left
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) pairing_sub_left
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => h_loc_7286 i s hs, character_order_weighted_identity H ψ n χ hχ m h_loc_17113 F h_monic_44 s hs]
    field_simp

theorem galois_character_induction (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (int_109 : dirichlet_series_condition) (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (h_loc_14536 : absolute_value_valuation_compatibility_6) (hMI : subgroup_character_average_identity) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ coordinate_images_linear_independent NormalizedWeightCoordinates : ℕ, (χ 1 + χ τ) / 2 = coordinate_images_linear_independent ∧
      (χ 1 - χ τ) / 2 = NormalizedWeightCoordinates ∧ m ≤ coordinate_images_linear_independent) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (galois_series χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, h_mem_1613⟩ := exists_involutive_conjugation (M := M)
  obtain ⟨coordinate_images_linear_independent, NormalizedWeightCoordinates, h_lt_359, h_loc_4948, hmN⟩ := hN τ h_mem_1613
  choose F hF h_monic_44 _ using fun i => exists_galois_series_extension hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_loc_23822 h_arg_11043 using fun i =>
    subgroup_character_series_formula hH hR (H i) (ψ i) (F i) (hF i) (h_monic_44 i) φ τ hτ
  have h_loc_25082 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    entire_extension_identity hH hR int_109 h_loc_1282 h_loc_14536 (H i) (ψ i) (F i) (hF i) (h_monic_44 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_loc_23822 i) (h_arg_11043 i)
  have h_loc_21451 := average_induced_character_sum hMI H ψ n χ hχ
  rw [hm] at h_loc_21451
  have h_loc_17113 : ∑ i, n i * (character_order (ψ i) : ℤ) = m := by exact_mod_cast h_loc_21451.symm
  have hA := subgroup_character_sum_estimate H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := subgroup_character_sum_estimate H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have h_le_1240 : ∑ i, n i * (a i : ℤ) = coordinate_images_linear_independent := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((coordinate_images_linear_independent : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← h_lt_359]
      ring
    exact_mod_cast h1
  have h_mem_481 : ∑ i, n i * (b i : ℤ) = NormalizedWeightCoordinates := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((NormalizedWeightCoordinates : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← h_loc_4948]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, h_loc_4569⟩ := exists_entire_inv_gamma_factor m coordinate_images_linear_independent NormalizedWeightCoordinates hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (h_loc_23822 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (h_loc_25082 i 2 (by norm_num))
  · intro s hs
    by_contra h_loc_17868
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_loc_25082 i s h_loc_17868)) hs
  · intro s hs pairing_sub_left
    by_contra h_loc_17868
    rcases mul_eq_zero.mp pairing_sub_left with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_loc_25082 i s h_loc_17868)) h
    · exact (h_loc_4569 s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have h_loc_17868 : s.re ≠ 1 / 2 := by intro h; linarith
    have h_ne_zero_360 : ∀ i, Ξ i s ≠ 0 := fun i => h_loc_25082 i s h_loc_17868
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have log_height_le_of_size_bound : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have continuous_matrix_eq : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have differential_eq : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := prod_div_prod_eq_prod_zpow (fun i => Ξ i s) h_ne_zero_360 n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (coordinate_images_linear_independent : ℤ) * Complex.Gammaℝ (s + 1) ^ (NormalizedWeightCoordinates : ℤ) *
        ((s - 1) ^ m * Complex.exp (galois_series χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [h_arg_11043 i s hs0],
        prod_zpow_factorization s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) log_height_le_of_size_bound continuous_matrix_eq differential_eq (fun i => character_order (ψ i)) a b
          (fun i => F i s) n, character_order_weighted_identity H ψ n χ hχ m h_loc_17113 F h_monic_44 s hs]
      have e1 : ∑ i, (character_order (ψ i) : ℤ) * n i = m := by
        rw [← h_loc_17113]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = coordinate_images_linear_independent := by
        rw [← h_le_1240]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have spe_100 : ∑ i, (b i : ℤ) * n i = NormalizedWeightCoordinates := by
        rw [← h_mem_481]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, spe_100]
    have hWs := (h_loc_4569 s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_ne_zero_360 i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ coordinate_images_linear_independent * Complex.Gammaℝ (s + 1) ^ NormalizedWeightCoordinates ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ log_height_le_of_size_bound) (pow_ne_zero _ continuous_matrix_eq)) (pow_ne_zero _ differential_eq)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end ExtendedRiemannHypothesis_1.ideal_growth_bound
