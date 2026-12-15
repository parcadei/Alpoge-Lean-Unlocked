import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem map_coefficient_1 (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem map_map_1 (C : FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem ext_of_indices_and_coeffs {C₁ C₂ : FixedPairDecomposition R g} (hg : C₁.card_mul_error_le = C₂.card_mul_error_le) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [FixedPairDecomposition.c] using h

private theorem map_single_one (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_eq_of_max_weight (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem eventually_neg_coeff_eq_zero (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem exists_finite_coefficient_expansion (hS : BoundedPolynomialPresentation) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.core_identity_2 R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem mem_of_map_mem_gap_ring (hS : BoundedPolynomialPresentation) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := eventually_neg_coeff_eq_zero z
  have h_loc_22825 := ((hS.core_identity_2 R g C hC).2.2.2.2.2.1 R' φ).1
  have h_loc_22733 := exists_finite_coefficient_expansion hS h_loc_22825 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => smul_mem_subalgebra _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) h_loc_22733
  simp only [map_coeff, coeff_sum_eq_of_max_weight] at h ⊢
  rw [h, map_sum]
  simp [FixedPairDecomposition.map]

private theorem map_gap_ring_mono (hS : BoundedPolynomialPresentation) {C₁ C₂ : FixedPairDecomposition R g} (h₂ : C₂.theta_value_entry_nonvanishing) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.core_identity_2 R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem ordered_family_iso_trans (hS : BoundedPolynomialPresentation) {C₁ C₂ C₂' C₃ : FixedPairDecomposition R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.OrderedFamilyIso C₂ μ Φ) (h₂ : C₂'.OrderedFamilyIso C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.OrderedFamilyIso C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.submodule_eq_2 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem ordered_family_iso_symm (hS : BoundedPolynomialPresentation) {C₁ C₂ : FixedPairDecomposition R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.OrderedFamilyIso C₂ μ Φ) : C₂.OrderedFamilyIso C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.submodule_eq_2 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem ordered_family_iso_map (hS : BoundedPolynomialPresentation) {C₁ C₂ : FixedPairDecomposition R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.theta_value_entry_nonvanishing) (h₂ : C₂.theta_value_entry_nonvanishing) (h : C₁.OrderedFamilyIso C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).OrderedFamilyIso (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h_analytic_55, hy⟩ := (((hS.submodule_eq_2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.core_identity_2 R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h h_analytic_55 hy, hy⟩

private theorem negative_coeff_eq_zero_of_lower_vanishing (hS : BoundedPolynomialPresentation) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (he : C.BlockNormalForm) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.card_mul_error_le) (hei_109 : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => hei_109 _ (by omega)
  rw [exists_finite_coefficient_expansion hS hC hy hN, coeff_sum_eq_of_max_weight]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [FixedPairDecomposition.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem block_normal_form_of_family_iso {k : Type} [Field k] (hS : BoundedPolynomialPresentation) {C₁ C₂ : FixedPairDecomposition k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.theta_value_entry_nonvanishing) (h₂ : C₂.theta_value_entry_nonvanishing) (he : C₁.BlockNormalForm) (h_loc_11985 : C₂.card_mul_error_le = C₁.card_mul_error_le)
    (h : C₁.OrderedFamilyIso C₂ μ Φ) : C₂.BlockNormalForm := by
  intro j w hw
  by_contra eva_108
  have hy0 : C₂.f j ≠ 0 := fun h0 => eva_108 (by rw [FixedPairDecomposition.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero eva_108
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero eva_108
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.card_mul_error_le
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 h_loc_8439))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have has_independent_restrictions : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 h_loc_8439) ?_
    rw [hzi]
    exact negative_coeff_eq_zero_of_lower_vanishing hS h₁ he hz (h_loc_11985 ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.card_mul_error_le := fun h_le_8357 => hy0 (h₂.zero j h_le_8357)
    have h0 := h₂.exists_optimal_coeff_minor j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem frobenius_substitution_bound {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem local_map_residue_compatibility {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have h_loc_15463 : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 h_loc_15463 (IsUnit.of_mul_eq_one _ (hσ h1))

theorem valuative_ideal_criterion : core_local_condition := by
  intro hS special_linear h_loc_13483 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg h_loc_18716 h_loc_14091 exists_bounded_automorphy_factor_1 h_loc_17076 hiso
  classical
  have h_loc_12207 := hS.core_identity_2
  have intermediate_field_matrix_2 := hS.submodule_eq_2
  set φ := algebraMap O K with h_loc_3056
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have h_loc_18421 := (h_loc_12207 O g D h_loc_17076).2.2.2.2.2.1 K φ
  have h_loc_15302 := h_loc_18421.1
  obtain ⟨D₀, h_arg_11691, h_arg_7737, h_arg_5404⟩ := hM O K g (D.map φ) hg h_loc_15302
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (h_loc_12207 K g _ h_loc_15302).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have h_loc_8550 := ((h_loc_12207 O g D₀ h_arg_11691).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, h_integrable_55, h_le_5234, -⟩ := (hE O).1
  have h_mem_835 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    h_le_5234 ▸ Ideal.mem_map_of_mem ρ hx
  have h_mem_1792 : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have h_loc_4096 := (h_loc_12207 O g D₀ h_arg_11691).2.2.2.2.2.1 O' ρ
  have h_le_3517 : IsUnit (small g : O') := by simpa using h_loc_18716.map ρ
  have h_loc_21837 : ((D₀.map ρ).map (residue O')).BlockNormalForm := by
    intro j w hw
    have h0 := h_arg_5404 j w hw
    rw [map_coefficient_1, residue_eq_zero_iff] at h0 ⊢
    exact h_mem_835 _ h0
  obtain ⟨b, E, ⟨⟨-, h_loc_24243, h_le_943, Φ₁, hΦ₁, -⟩, h_loc_13491, h_loc_1884⟩⟩ := hH O' g (D₀.map ρ) hg h_le_3517 h_loc_4096.1 h_loc_21837
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have h_lt_404 : Function.Injective (σ.comp ρ) := hσ.comp h_integrable_55
  let τ : K →+* L := IsFractionRing.lift h_lt_404
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap h_lt_404
  have h_loc_1036 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have h_loc_3776 : IsUnit (small g : L) := by simpa using h_le_3517.map σ
  have h_loc_21808 := (h_loc_12207 K g C h_loc_14091).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := ordered_family_iso_map hS h_loc_14091 h_loc_15302 hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [map_map_1 D₀ ρ σ, ← h_loc_1036, ← map_map_1]
    exact le_antisymm (map_gap_ring_mono hS h_loc_8550 h_arg_7737.ge τ) (map_gap_ring_mono hS h_loc_15302 h_arg_7737.le τ)
  obtain ⟨Φ₃, hΦ₃, h_arg_6699⟩ := ordered_family_iso_map hS h_loc_4096.1 h_loc_24243 hΦ₁ σ
  have h_loc_24591 := (h_loc_12207 O' g E h_loc_24243).2.2.2.2.2.1 L σ
  obtain ⟨G, h_arg_14000, h_loc_10308, h_le_3485, h_le_4600, -, h_le_4151, h_le_4422, -⟩ :=
    (h_loc_12207 L g (E.map σ) h_loc_24591.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have h_le_7729 : (C.map τ).OrderedFamilyIso G 1 ((Φ₂.trans Φ₃).trans h_arg_14000) :=
    ordered_family_iso_trans hS (ordered_family_iso_trans hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) h_le_4600 rfl (by simp)
  have h_loc_5763 : G.RelatedMatrixImages := h_le_4422 (h_loc_24591.2.2.1 h_loc_13491)
  obtain ⟨b', hb', -⟩ := (special_linear L g (C.map τ) hg h_loc_3776 h_loc_21808.1).2 G _ h_loc_10308 h_le_7729 h_loc_5763.1
  have h_loc_2819 : IsUnit G.exists_section_derivative_matrix := by rw [h_le_4151, h_loc_24591.2.1]; exact h_loc_1884.map σ
  obtain ⟨a, ha⟩ := exists_bounded_automorphy_factor_1.2 L τ G.card_mul_error_le b' G ⟨hb', h_loc_5763, h_loc_2819⟩
  obtain ⟨b₀, ⟨⟨-, h_loc_10454, -, h_arg_12023, h_arg_7833, -⟩, -, -⟩⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨H, h_arg_2544, h_loc_22190, hHs, h_le_618, -⟩ := (h_loc_12207 K g (C' a) h_loc_10454).2.2.2.2.1 μ
  have h_loc_1925 : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← map_coefficient_1, ← ha, h_le_3485.2 j w, map_coefficient_1, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', h_loc_15962, h_arg_3494, -⟩ := (h_loc_12207 K g H h_loc_22190).2.2.2.2.2.2 O φ hφ fun j w =>
    local_map_residue_compatibility ρ h_le_5234.le σ hσ τ hτ (h_loc_1925 j w)
  have h_loc_18070 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← map_coefficient_1 D' φ, h_arg_3494, h_loc_1925]
  have h_loc_9905 : D'.map ρ = E := by
    refine ext_of_indices_and_coeffs ?_ fun j w => h_loc_18070 j w
    change (D'.map φ).card_mul_error_le = (E.map σ).card_mul_error_le
    rw [h_arg_3494, hHs.1]
    change ((C' a).map τ).card_mul_error_le = _
    rw [← ha, h_le_3485.1]
  obtain ⟨h_arg_14428, h_arg_79, -⟩ := ordered_family_iso_map hS h_loc_4096.1 h_loc_24243 hΦ₁ (residue O')
  have h_loc_8860 : (E.map (residue O')).BlockNormalForm :=
    block_normal_form_of_family_iso hS ((h_loc_12207 O' g _ h_loc_4096.1).2.2.2.2.2.1 _ (residue O')).1
      ((h_loc_12207 O' g E h_loc_24243).2.2.2.2.2.1 _ (residue O')).1 h_loc_21837 h_le_943 h_arg_79
  have h_loc_22370 : (D'.map (residue O)).BlockNormalForm := by
    intro j w hw
    have h0 := h_loc_8860 j w hw
    rw [map_coefficient_1, residue_eq_zero_iff, ← h_loc_18070] at h0
    rw [map_coefficient_1, residue_eq_zero_iff]
    exact h_mem_1792 _ h0
  have h_loc_12066 := (h_loc_12207 O g D' h_loc_15962).2.2.2.2.2.1 K φ
  set h_loc_1656 := (Φ.symm.trans h_arg_12023).trans h_arg_2544 with h_arg_5888
  have h_loc_19580 : (D.map φ).OrderedFamilyIso (D'.map φ) 1 h_loc_1656 := by
    rw [h_arg_3494]
    exact ordered_family_iso_trans hS (ordered_family_iso_trans hS (ordered_family_iso_symm hS hiso) h_arg_7833 rfl (κ := μ⁻¹) (by simp)) h_le_618 rfl (by simp)
  obtain ⟨h_arg_6364, h_loc_7805, h_arg_14146⟩ := ordered_family_iso_map hS h_loc_15302 h_loc_12066.1 h_loc_19580 τ
  have h_loc_21215 : (D'.map φ).map τ = E.map σ := by
    rw [map_map_1, h_loc_1036, ← map_map_1, h_loc_9905]
  have h_loc_18340 : ((D.map φ).map τ).OrderedFamilyIso ((D'.map φ).map τ) 1 h_arg_6364 := by simpa using h_loc_7805
  have h_loc_6933 : ((D.map φ).map τ).OrderedFamilyIso ((D'.map φ).map τ) 1 Φ₃ := by
    rw [h_loc_21215]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have h_loc_825 : ((D.map φ).map τ).theta_value_entry_nonvanishing := ((h_loc_12207 K g _ h_loc_15302).2.2.2.2.2.1 L τ).1
  have h_loc_16972 : h_arg_6364 = Φ₃ := (h_loc_13483 L g _ 1 h_loc_825).1 _ h_arg_6364 Φ₃ hg h_loc_3776.ne_zero h_loc_18340 h_loc_6933
  have hu : ∀ n, (h_loc_1656 (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine local_map_residue_compatibility ρ h_le_5234.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (h_arg_14146 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (h_arg_6699 (single 1 1))
    simp only [map_single_one, map_coeff] at h1 h2
    rw [← h1, ← h2, h_loc_16972]
  obtain ⟨u, hu'⟩ := frobenius_substitution_bound hφ _ hu
  have h_loc_22141 := h_loc_19580.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (h_loc_1656 (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, h_loc_22141.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, h_loc_22141.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, h_loc_5081⟩, -⟩ := hS.ring_law O 1 u hu1 hu0
  obtain ⟨h_mem_516, h_arg_13337, h_arg_8096⟩ := (((intermediate_field_matrix_2 O).2 1).2 Ψ hΨ).2.2.1 K φ
  have h_loc_18907 : h_mem_516 = h_loc_1656 := by
    have hex := hS.ring_law K 1 (h_loc_1656 (single 1 1)) (by rw [h_loc_22141.2]; simp) h_loc_22141.1
    refine hex.unique ⟨by simpa using h_arg_13337, ?_⟩ ⟨h_loc_19580.1, rfl⟩
    rw [← map_single_one φ, h_arg_8096, h_loc_5081, hu', map_single_one]
  have h_loc_3029 : ∀ y, (Ψ y).map φ = h_loc_1656 (y.map φ) := fun y => by rw [← h_arg_8096, h_loc_18907]
  refine ⟨a, D', Ψ, h_loc_15962, h_arg_3494 ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, h_loc_22370⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply mem_of_map_mem_gap_ring hS h_loc_15962 hφ
    change (Ψ z).map φ ∈ _
    rw [h_loc_3029, ← h_loc_19580.2]
    exact Subalgebra.mem_map.2 ⟨_, h_loc_18421.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply mem_of_map_mem_gap_ring hS h_loc_17076 hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := h_loc_12066.2.2.2.1 y hy
      rw [← h_loc_19580.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply h_loc_1656.injective
        rw [← h_loc_3029, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
