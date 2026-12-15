import P.ModelLiftingPrinciples_M31198

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open OppositeUnipotentFactorization Cone

private theorem map_tensor_retraction {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : FixedPairDecomposition R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).exists_embedding_tensor_retraction co = ρ ∘ C.exists_embedding_tensor_retraction co := rfl

private theorem is_form_map (h_loc_12207 : absolute_polynomial_bound) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : FixedPairDecomposition R g}
    {S : Finset ℕ} (hC : C.IsForm_1 S) (ρ : R →+* R') : (C.map ρ).IsForm_1 S := by
  obtain ⟨-, -, -, -, -, is_unit_of_matrix_base_change, -⟩ := h_loc_12207 R g C hC.1
  obtain ⟨wed_100, -, hn, -⟩ := is_unit_of_matrix_base_change R' ρ
  refine ⟨wed_100, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem weighted_system_bound {g : ℕ} (h_loc_12207 : absolute_polynomial_bound) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : Isw_100 g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : FixedPairDecomposition F g} (hC : C.IsForm_1 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.UniformSectionFrameBounds (algebraMap F E ∘ C.exists_embedding_tensor_retraction co) v a) :
    a ≠ 0 ∧ ∃ (D : FixedPairDecomposition E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.theta_value_entry_nonvanishing ∧ D.RelatedMatrixImages ∧ (C.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ ∧
      ∀ p ∈ standard_monomials g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, h_le_6314⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := is_form_map h_loc_12207 hC (algebraMap F E)
  rw [← map_tensor_retraction] at hz
  obtain ⟨b, D, hme_100, hDz⟩ := (hd.filtered_piece_le_homogeneous_image E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, h_loc_17076, -, Φ', hiso, -⟩, h_exists_127, -⟩ := hme_100
  refine ⟨D, Φ', h_loc_17076, h_exists_127, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [standard_monomials, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ bounded_standard_monomials g := by
    simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have h_loc_3709 : q ∈ Q.scaled_ball_mean_le_integral := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := h_le_6314 q h_loc_3709
  rw [← hDz, hwt] at hle
  have hD : D.exists_embedding_tensor_retraction co q = D.c p.1 p.2 := by simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, hq]
  rw [hD] at hle
  rw [← map_pow]
  have ten_101 : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [ten_101] at hle

private theorem gap_basis_transport (h_loc_13265 : CoreHypotheses) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : FixedPairDecomposition F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : FixedPairDecomposition E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.theta_value_entry_nonvanishing)
    (h_exists_127 : D.RelatedMatrixImages) (hCD : (C.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, local_series_growth g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, local_series_growth g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, aev_102, -⟩ := h_loc_13265.specializes_to_endomorphism_polynomial.core_identity_2 E g D hD
  obtain ⟨D', Θ, h_loc_15962, hDs, -, -, -, h_loc_12341, -⟩ := aev_102 (Units.mk0 a ha)⁻¹
  have h_loc_16179 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_le_1486 : ∀ p ∈ standard_monomials g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := height_bound_scaled_monomial p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_loc_16179, map_mul, map_pow] at h
    have ten_101 : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := h_loc_13265.specializes_to_endomorphism_polynomial.finite_absolute_value_bound E v g D' hg h_loc_15962 (h_loc_12341 h_exists_127) h_le_1486
  have eval2_smul_of_is_homogeneous : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun wed_100 => ?_, fun wed_100 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have polynomial_span_condition_holds : v (2 : E) = 2 := by simpa using wed_100 2
    have h_loc_2970 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, polynomial_span_condition_holds]
    refine h_loc_13265.ring_identity F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [wed_100]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [h_loc_16179, heq, map_mul, map_inv₀, map_pow, h_loc_2970, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine h_loc_13265.ring_identity F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 eval2_smul_of_is_homogeneous) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 wed_100
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [h_loc_16179, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem infinite_place_apply_nat_cast {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finite_place_log_sum_nat {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem log_small_bound (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem base_condition_holds_1 : valuation_derivation_of_height_transfer := by
  intro h_loc_13265 _ h_arg_10887 hlo_168 g r ε B hg h_loc_8005 F _ _ hr A S hA h_loc_10644
  obtain ⟨C, Φ, h_loc_14091, hCe, h_le_1542, h_loc_18780, hΦ, hAC, orbit_height⟩ := h_loc_13265.natural_index_condition_1 F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_loc_8005 C.card_mul_error_le ⟨h_loc_14091.card, h_loc_14091.range⟩
  have complex_function_pairing : C.IsForm_1 C.card_mul_error_le := ⟨h_loc_14091, hCe, h_le_1542, rfl⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint (C.exists_embedding_tensor_retraction co) := ((h_arg_10887 g C.card_mul_error_le Q co cell hg hdesc F).1 C complex_function_pairing).1.2 h_loc_18780
  have hoff : Q.ThetaValueCompatibility (C.exists_embedding_tensor_retraction co) (S : Set (FinitePlace F)) :=
    hlo_168 g C.card_mul_error_le Q co cell hg hdesc F C S complex_function_pairing fun w hw => orbit_height w (h_loc_10644 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.exists_embedding_tensor_retraction co) S exists_ad_nilpotent_eigenvector_of_row_pairings S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, local_series_growth g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_127, hCD, height_bound_scaled_monomial⟩ := weighted_system_bound h_loc_13265.specializes_to_endomorphism_polynomial.core_identity_2 hdesc complex_function_pairing v.1 (a v) (ha v)
    exact (gap_basis_transport h_loc_13265 hg h_loc_14091 hΦ hAC hD h_exists_127 hCD v.1 ha0 height_bound_scaled_monomial).1 (infinite_place_apply_nat_cast v)
  have h_finite_82 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, local_series_growth g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_127, hCD, height_bound_scaled_monomial⟩ := weighted_system_bound h_loc_13265.specializes_to_endomorphism_polynomial.core_identity_2 hdesc complex_function_pairing v.1 (b v) (hb v)
    exact (gap_basis_transport h_loc_13265 hg h_loc_14091 hΦ hAC hD h_exists_127 hCD v.1 ha0 height_bound_scaled_monomial).2 fun x y => FinitePlace.add_le v x y
  have eval2_smul_of_is_homogeneous : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have h_loc_13799 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 eval2_smul_of_is_homogeneous
  obtain ⟨hsupp, height_bound_prod⟩ := finite_place_log_sum_nat (E := E) eval2_smul_of_is_homogeneous
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have analytic_polynomial_condition_of_special_linear : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have h_le_2947 : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 h_loc_13799
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have h_loc_23058 : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have polynomial_span_condition_holds : v (2 : E) = 2 := by simpa using infinite_place_apply_nat_cast v 2
    rw [map_inv₀, map_mul, map_pow, polynomial_span_condition_holds, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have h_loc_23497 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (h_le_2947 v) 2).ne' (inv_pos.2 (analytic_polynomial_condition_of_special_linear v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have h_loc_19203 : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v wed_100 => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at wed_100 ⊢
    intro h
    exact wed_100 (by rw [h, Real.log_one])
  have h_mem_2128 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_loc_19043 : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [h_loc_23058, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h_mem_2128]
    ring
  have h_loc_12545 : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [h_loc_23497]
    rw [finsum_sub_distrib (hsupp.subset fun v wed_100 => right_ne_zero_of_mul wed_100) h_loc_19203, ← mul_finsum,
      height_bound_prod]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 eval2_smul_of_is_homogeneous)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (log_small_bound g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, h_finite_82, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport h_loc_13799)).subset fun v wed_100 => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at wed_100 ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply wed_100
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [h_loc_19043, h_loc_12545]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
