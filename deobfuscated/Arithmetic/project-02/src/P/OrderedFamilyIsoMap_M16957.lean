import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open HahnSeries (single)

private theorem map_map_1 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : FixedPairDecomposition R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem ordered_family_iso_trans (hL : mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : FixedPairDecomposition R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.OrderedFamilyIso C' μ Φ) (h₂ : C'.OrderedFamilyIso C'' ν Ψ) : C.OrderedFamilyIso C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem ordered_family_iso_map (hS : BoundedPolynomialPresentation) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : FixedPairDecomposition R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) (h : C.OrderedFamilyIso C' μ Φ) :
    ∃ Φ', (C.map ρ).OrderedFamilyIso (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((hS.submodule_eq_2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.core_identity_2 R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h_analytic_55 hcomm⟩

private theorem gap_basis_of_compatible_decomposition (hS : BoundedPolynomialPresentation) (special_linear : number_field_size_condition) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (h_loc_18716 : IsUnit (small g : K)) {C : FixedPairDecomposition K g} {C' : ι → FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    (h : C.pair_decomposition_compatibility C') : (C.map ρ).pair_decomposition_compatibility (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hme_100⟩ := h.1 a
    have wed_100 : (C' a).theta_value_entry_nonvanishing := hme_100.1.2.1
    have hm := (hS.core_identity_2 K g (C' a) wed_100).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((special_linear K g C hg h_loc_18716 hC).1 _ _ _ hme_100.1).2.2 K' ρ, hm.2.2.1 hme_100.2.1, ?_⟩
    rw [hm.2.1]
    exact hme_100.2.2.map ρ
  · rw [map_map_1] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, map_map_1]⟩

private theorem filtered_family_of_gap_basis (hS : BoundedPolynomialPresentation) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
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

private theorem valuation_ideal_of_small_unit (hS : BoundedPolynomialPresentation) (h_arg_12706 : ProjectiveImageCriterion) (h_loc_2838 : valuation_compatible_subalgebra) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_loc_18716 : IsUnit (small g : O)) {C : FixedPairDecomposition K g} {C' : ι → FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) (exists_bounded_automorphy_factor_1 : C.pair_decomposition_compatibility C')
    {E : FixedPairDecomposition K g} (hE : E.theta_value_entry_nonvanishing) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.OrderedFamilyIso E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : filtered_submodule_condition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : FixedPairDecomposition O g), D.theta_value_entry_nonvanishing ∧ (C' a).ScaleHierarchy ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).BlockNormalForm := by
  have h_loc_23913 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_loc_18716.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_loc_23913 hE).1 z hz hzw
  obtain ⟨D₀, h_loc_8654, h_loc_16034, -⟩ := h_arg_12706 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => filtered_family_of_gap_basis hS hg h_loc_18716 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    h_loc_2838 O K ι g C C' D₀ ν Φ hg h_loc_18716 hC exists_bounded_automorphy_factor_1 h_loc_8654 ⟨hΦ.1, hΦ.2.trans h_loc_16034.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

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

private theorem exists_ordered_family_iso_1 (hS : BoundedPolynomialPresentation) {R : Type} [CommRing R] {g : ℕ} {C C' : FixedPairDecomposition R g} {μ : Rˣ}
    (hC : C.theta_value_entry_nonvanishing) (h : C.ScaleHierarchy μ C') : ∃ Φ, C.OrderedFamilyIso C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.core_identity_2 R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, scale_hierarchy_unique hs h ▸ hi⟩

private theorem gap_basis_over_dvr (hS : BoundedPolynomialPresentation) (h_arg_12706 : ProjectiveImageCriterion) (h_loc_2838 : valuation_compatible_subalgebra) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (h_loc_18716 : IsUnit (small g : O)) {C : FixedPairDecomposition K g} {C' : ι → FixedPairDecomposition K g} {μ : Kˣ} (hC : C.theta_value_entry_nonvanishing)
    (exists_bounded_automorphy_factor_1 : C.pair_decomposition_compatibility C') (a₀ : ι) (ha₀ : ∀ p ∈ standard_monomials g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : FixedPairDecomposition O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.theta_value_entry_nonvanishing ∧ (C' a).ScaleHierarchy μ (D.map (algebraMap O K)) ∧
      C.OrderedFamilyIso (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, wed_100, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := exists_bounded_automorphy_factor_1.1 a₀
  obtain ⟨E, Φ₂, h_loc_24243, h_mem_2178, h_loc_24041, -, -, h_loc_13491, -⟩ := (hS.core_identity_2 K g (C' a₀) wed_100).2.2.2.2.1 μ
  have h_loc_9518 := hS.core_identity_2 K g E h_loc_24243
  have hchain : filtered_submodule_condition g E.ring E.f := by
    refine ⟨(h_loc_13491 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_loc_9518.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      laurent_coeff_condition ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (h_loc_9518.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := h_mem_2178.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ standard_monomials g := by
        simp only [standard_monomials, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := valuation_ideal_of_small_unit hS h_arg_12706 h_loc_2838 hg h_loc_18716 hC exists_bounded_automorphy_factor_1 h_loc_24243
    (by simpa using ordered_family_iso_trans hS.submodule_eq_2 hΦ₁ h_loc_24041) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨h_arg_12023, h_arg_7833⟩ := exists_ordered_family_iso_1 hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using ordered_family_iso_trans hS.submodule_eq_2 hΦ₃ h_arg_7833⟩

private theorem exists_fraction_ring_lift {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_loc_21869 : K →+* FractionRing O', ∀ o, h_loc_21869 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem fraction_field_base_change {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_loc_21869 : K →+* K') (hcomm : ∀ o, h_loc_21869 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_loc_21869 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem gap_basis_of_local_map (hS : BoundedPolynomialPresentation) (h_loc_13483 : exists_unit_multiplier_extension) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : FixedPairDecomposition O g} (hD : D.theta_value_entry_nonvanishing)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : has_unit_multiplier 1 Ψ)
    (hy : filtered_submodule_condition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_loc_22616 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : FixedPairDecomposition (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.theta_value_entry_nonvanishing ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).OrderedFamilyIso E ν Θ ∧ ∃ z, filtered_submodule_condition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          laurent_coeff_condition ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irred_37⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_mem_1101 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irred_37
  have uniformizer_ne_zero_1 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irred_37.ne_zero
  set ν : K'ˣ := (Units.mk0 _ uniformizer_ne_zero_1)⁻¹ with hν
  have h_loc_7486 : algebraMap O' K' π * ν = 1 := by simp [hν, uniformizer_ne_zero_1]
  have hL := hS.submodule_eq_2
  obtain ⟨h_loc_7724, h_loc_20096, h_arg_10471⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_loc_20096
  obtain ⟨Θ, hΘ, h_loc_18456⟩ := ((hL K').2 ν).1
  have hT : has_unit_multiplier ν (h_loc_7724.trans Θ) := by
    simpa using (((hL K').2 1).2 h_loc_7724 h_loc_20096).2.1 ν Θ hΘ
  have hX := (hS.core_identity_2 O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_loc_13483 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_loc_18456, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, h_loc_7724.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irred_37.not_isUnit, h_loc_7486, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine smul_mem_subalgebra _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_arg_10471]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := h_loc_22616 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_mem_1101]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have ten_101 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [ten_101, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_loc_7486, one_pow, mul_one]
        _ = _ := by ring

private theorem map_coefficient {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem integral_matrix_ideal_condition : period_witness_of_valuation_norm_mean := by
  intro hS special_linear h_loc_13483 h_arg_3723 h_arg_12706 h_loc_2838 h_arg_8988 O K ι _ _ _ _ _ _ g C C' μ hg h_loc_18716 hC exists_bounded_automorphy_factor_1 hint h_loc_15676
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_loc_14651⟩ := gap_basis_over_dvr hS h_arg_12706 h_loc_2838 hg h_loc_18716 hC exists_bounded_automorphy_factor_1 a₀ ha₀
  by_contra hno
  have h_loc_9509 : (D.map (residue O)).CoprimeTripleSequence := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, h_loc_22616⟩ := h_arg_8988 O g D hg h_loc_18716 hD h_loc_9509
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (h_arg_3723 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_loc_21869, hcomm⟩ := exists_fraction_ring_lift (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_loc_7486, hE, hDE, z, hz, hzw⟩ := gap_basis_of_local_map hS h_loc_13483 hD ρ hle hΨ hy h_loc_22616
  have h_le_3517 : IsUnit (small g : O') := by simpa using h_loc_18716.map ρ
  have h_loc_14906 : IsUnit (small g : K) := by simpa using h_loc_18716.map (algebraMap O K)
  have h_loc_17076 : (D.map (algebraMap O K)).theta_value_entry_nonvanishing := ((hS.core_identity_2 O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have h_loc_14091 : (C.map h_loc_21869).theta_value_entry_nonvanishing := ((hS.core_identity_2 K g C hC).2.2.2.2.2.1 _ h_loc_21869).1
  obtain ⟨Φ', h_analytic_55⟩ := ordered_family_iso_map hS h_loc_21869 hC h_loc_17076 h_loc_14651
  have is_unit_of_matrix_base_change : (D.map (algebraMap O K)).map h_loc_21869 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [map_map_1]
    congr 1
    exact RingHom.ext hcomm
  rw [is_unit_of_matrix_base_change] at h_analytic_55
  have hCE := ordered_family_iso_trans hS.submodule_eq_2 h_analytic_55 hDE
  obtain ⟨a', D₃, -, h_arg_95, -⟩ := valuation_ideal_of_small_unit hS h_arg_12706 h_loc_2838 hg h_le_3517 h_loc_14091
    (gap_basis_of_compatible_decomposition hS special_linear h_loc_21869 hg h_loc_14906 hC exists_bounded_automorphy_factor_1) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := h_loc_15676 a'
  apply hpn
  apply fraction_field_base_change ρ h_loc_21869 hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := h_arg_95.2 p.1 p.2
  rw [map_coefficient, map_coefficient, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((h_loc_21869 μ) ^ n * (ν : FractionRing O') ^ n * h_loc_21869 ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((h_loc_21869 μ) ^ n * h_loc_21869 ((C' a').c p.1 n)) := by ring
    _ = (h_loc_21869 μ) ^ n * h_loc_21869 ((C' a').c p.1 n) := by rw [h_loc_7486, one_pow, one_mul]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
