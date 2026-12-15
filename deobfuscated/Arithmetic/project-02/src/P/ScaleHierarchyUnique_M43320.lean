import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.FiniteValuation_1
open Genus_1
open HahnSeries (single)

private theorem filtered_family_of_gap_basis (hS : OppositeUnipotentFactorization.BoundedPolynomialPresentation) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : O)) {E : FixedPairDecomposition K g} (hE : E.theta_value_entry_nonvanishing)
    {z : ℕ → K⸨X⸩} (hz : filtered_submodule_condition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), BoundedFiltration ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_loc_23913 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_loc_18716.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_loc_23913 hE).1 z hz hzw
  by_cases weight_difference_bound : h ∈ E.card_mul_error_le
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h weight_difference_bound, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have analytic_polynomial_condition_of_special_linear : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), analytic_polynomial_condition_of_special_linear, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (smul_mem_subalgebra _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.card_mul_error_le := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.exists_optimal_coeff_minor h weight_difference_bound m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl


private theorem value_single_neg {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    value_1 p (single (-(k : ℤ)) 1) = p k := by
  unfold value_1
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

private theorem scale_hierarchy_unique {R : Type} [CommRing R] {g : ℕ} {C C' C'' : FixedPairDecomposition R g} {μ : Rˣ}
    (h' : C.ScaleHierarchy μ C') (h'' : C.ScaleHierarchy μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [FixedPairDecomposition.c, add_sub_cancel_right] at a b
  rw [a, b]


theorem valuation_ideal_of_small_unit (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) (auxiliary_condition_16 : ArithmeticCoordinateBounds)
    (admissibility_condition_2 : pairing_absolute_value_hypothesis) (initial_condition_2 : exists_integral_gap_model_with_scale)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : O)) {M : CyclicInvariantDivisor K g n}
    {M' : ι → CyclicInvariantDivisor K g n} (hM : M.theta_value_entry_nonvanishing) (exists_bounded_automorphy_factor_1 : M.pair_decomposition_compatibility M') {E : CyclicInvariantDivisor K g n} (hE : E.theta_value_entry_nonvanishing) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.OrderedFamilyIso E ν Φ) {z : ℕ → K⸨X⸩} (hz : filtered_submodule_condition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (com_102 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : CyclicInvariantDivisor O g n), D.theta_value_entry_nonvanishing ∧ (M' a).ScaleHierarchy ν (D.map (algebraMap O K)) := by
  classical
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  have h_loc_23913 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_loc_18716.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.toFixedPairDecomposition hg h_loc_23913 hE.1).1 z hz hzw
  obtain ⟨D₀, h_loc_8654, h_loc_16034, -⟩ := finite_condition_of_radial_contraction.cells.model O K g E.toFixedPairDecomposition hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => filtered_family_of_gap_basis hS hg h_loc_18716 hE.1 hz hzw h hh)
  have h_loc_24217 : (D₀.map (algebraMap O K)).theta_value_entry_nonvanishing :=
    ((hS.core_identity_2 O g D₀ h_loc_8654).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.toFixedPairDecomposition.OrderedFamilyIso (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.submodule_eq_2 K).1, ?_⟩
    rw [h_loc_16034]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, ∃ p₀ : ℕ → O, DifferentialGenericPoint D₀ p₀ ∧
      ∀ j, E.val i j = value_1 (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (finite_valuation_data K g E.toFixedPairDecomposition hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', h_arg_341⟩, -⟩, h_ne_126⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl h_loc_24217 hiso
    have h_loc_20133 : p' (2 * g) = E.val i (2 * g) := by
      have h := h_ne_126 p' hp' h_arg_341 (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = value_1 p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [value_single_neg, value_single_neg] at h
      exact h.symm
    have hmonic : laurent_series_condition (2 * g) (D₀.f (2 * g)) := (hS.core_identity_2 O g D₀ h_loc_8654).2.1 (2 * g) le_rfl
    have h_loc_302 : value_1 p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((finite_valuation_data K g _ h_loc_24217).2 p' hp').2.1 (2 * g)
      change value_1 p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, h_loc_20133]
      exact com_102 i
    obtain ⟨p₀, hp₀, h_arg_596⟩ := auxiliary_condition_16 O K g (2 * g) D₀ p' (D₀.f (2 * g)) h_loc_8654 hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic h_loc_302
    exact ⟨p₀, hp₀, fun j => by rw [h_arg_596]; exact h_arg_341 j⟩
  choose P hP hPe using exists_ad_nilpotent_eigenvector_of_row_pairings
  let D : CyclicInvariantDivisor O g n := ⟨D₀, P⟩
  have h_loc_17076 : D.theta_value_entry_nonvanishing := ⟨h_loc_8654, hP⟩
  have h_loc_21879 : (D.map (algebraMap O K)).theta_value_entry_nonvanishing := ((admissibility_condition_2 O g n D hg h_loc_17076).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_le_1681 : E.OrderedFamilyIso (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have h_loc_17268 := ((admissibility_condition_2 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl h_loc_21879 h_le_1681
  rw [mul_one] at h_loc_17268
  obtain ⟨a, D', -, hD', hs, -⟩ := initial_condition_2 O K ι g n M M' D ν _ hg h_loc_18716 hM exists_bounded_automorphy_factor_1 h_loc_17076 h_loc_17268
  exact ⟨a, D', hD', hs⟩

theorem gap_basis_over_dvr (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) (auxiliary_condition_16 : ArithmeticCoordinateBounds)
    (admissibility_condition_2 : pairing_absolute_value_hypothesis) (initial_condition_2 : exists_integral_gap_model_with_scale)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : O)) {M : CyclicInvariantDivisor K g n}
    {M' : ι → CyclicInvariantDivisor K g n} {μ : Kˣ} (hM : M.theta_value_entry_nonvanishing) (exists_bounded_automorphy_factor_1 : M.pair_decomposition_compatibility M') (a₀ : ι)
    (ha₀ : ∀ p ∈ standard_monomials g n, (μ : K) ^ p.weighted_norm_mul_le * (M' a₀).eval2_pderiv_sum_smul_map p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : CyclicInvariantDivisor O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.theta_value_entry_nonvanishing ∧ (M' a).ScaleHierarchy μ (D.map (algebraMap O K)) ∧
      M.OrderedFamilyIso (D.map (algebraMap O K)) μ Φ := by
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  obtain ⟨b, ⟨hcs, wed_100, Φ₁, hΦ₁, -⟩⟩ := exists_bounded_automorphy_factor_1.1 a₀
  obtain ⟨E, Φ₂, h_loc_24243, h_mem_2178, h_loc_24041, -⟩ := (admissibility_condition_2 K g n (M' a₀) hg wed_100).2.1 μ
  obtain ⟨E', -, -, h_ne_zero_501, -, -, -, h_arg_1947, -⟩ := (hS.core_identity_2 K g (M' a₀).toFixedPairDecomposition wed_100.1).2.2.2.2.1 μ
  have hlo_107 : (M' a₀).toFixedPairDecomposition.ScaleHierarchy μ E.toFixedPairDecomposition := ⟨h_mem_2178.1, fun j w => h_mem_2178.2 (Sum.inl (j, w))⟩
  have h_loc_13491 : E.toFixedPairDecomposition.RelatedMatrixImages := by
    rw [scale_hierarchy_unique hlo_107 h_ne_zero_501]
    exact h_arg_1947 hcs.2.1
  have h_loc_9518 := hS.core_identity_2 K g E.toFixedPairDecomposition h_loc_24243.1
  have hchain : filtered_submodule_condition g E.ring E.f :=
    ⟨h_loc_13491.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_loc_9518.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      laurent_coeff_condition ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_loc_9518.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : sta_100 n) ∈ standard_monomials g n := by
        rw [standard_monomials, Finset.inl_mem_disjSum, Genus_1.standard_monomials, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := h_mem_2178.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have h_ne_126 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : sta_100 n) ∈ standard_monomials g n := by
      rw [standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := h_mem_2178.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have h_le_5382 := ((admissibility_condition_2 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ wed_100 hΦ₁).2.2.2 E μ Φ₂ h_loc_24243 h_loc_24041
  rw [one_mul] at h_le_5382
  obtain ⟨a, D, hD, hDs⟩ := valuation_ideal_of_small_unit finite_condition_of_radial_contraction finite_valuation_data auxiliary_condition_16 admissibility_condition_2 initial_condition_2 hg h_loc_18716
    hM exists_bounded_automorphy_factor_1 h_loc_24243 h_le_5382 hchain hzw h_ne_126
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨M'', h_arg_12023, h_arg_7497, h_le_1065, h_le_4506, -⟩ := (admissibility_condition_2 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (admissibility_condition_2 K g n (M' a) hg hv').2.2.1 μ _ _ h_le_1065 hDs
  subst heq
  have h_loc_17268 := ((admissibility_condition_2 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ h_arg_12023 h_arg_7497 h_le_4506
  rw [one_mul] at h_loc_17268
  exact ⟨a, D, _, hD, hDs, h_loc_17268⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.FiniteValuation_1
