import P.ModelLiftingPrinciples_M30599

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1 OppositeUnipotentFactorization Cone

variable {g n : ℕ}

private theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] (M : CyclicInvariantDivisor R g n) (ρ : R →+* R') :
    (M.map ρ).eval2_pderiv_sum_smul_map = ρ ∘ M.eval2_pderiv_sum_smul_map := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem standard_monomial_mem_bounded (hg : 0 < g) {p : sta_100 n} (hp : p ∈ standard_monomials g n) : p ∈ bounded_standard_monomials g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [standard_monomials, bounded_standard_monomials, Finset.inl_mem_disjSum, Genus_1.standard_monomials, Genus_1.bounded_standard_monomials, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [standard_monomials, bounded_standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem standard_monomial_weight_pos (hg : 0 < g) {p : sta_100 n} (hp : p ∈ standard_monomials g n) : 0 < p.weighted_norm_mul_le := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [standard_monomials, Finset.inl_mem_disjSum, Genus_1.standard_monomials, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl]
    omega
  · simp only [standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inr]
    omega

private theorem is_form_map (h_loc_12207 : absolute_polynomial_bound) (hML : pairing_absolute_value_hypothesis) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : CyclicInvariantDivisor R g n} {S : Finset ℕ} (hM : M.IsForm_1 S) (ρ : R →+* R') : (M.map ρ).IsForm_1 S := by
  obtain ⟨-, -, -, -, -, is_unit_of_matrix_base_change, -⟩ := h_loc_12207 R g M.toFixedPairDecomposition hM.1.1
  obtain ⟨wed_100, -, hn, -⟩ := is_unit_of_matrix_base_change R' ρ
  refine ⟨⟨wed_100, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem polynomial_system_estimate_1 (h_loc_12207 : absolute_polynomial_bound) (hML : pairing_absolute_value_hypothesis) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → sta_100 n} {cell : Fin Q.r → Finset ℕ} (hd : Isw_100 g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : CyclicInvariantDivisor F g n} (hM : M.IsForm_1 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.UniformSectionFrameBounds (algebraMap F E ∘ M.eval2_pderiv_sum_smul_map ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : CyclicInvariantDivisor E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.theta_value_entry_nonvanishing ∧ D.RelatedMatrixImages ∧
      (M.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ ∧ ∀ p ∈ standard_monomials g n, v (D.eval2_pderiv_sum_smul_map p) ≤ v a ^ p.weighted_norm_mul_le.toNat := by
  obtain ⟨ha0, z, hz, h_le_6314⟩ := ha
  refine ⟨ha0, ?_⟩
  have h_le_5382 := is_form_map h_loc_12207 hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.eval2_pderiv_sum_smul_map ∘ co = (M.map (algebraMap F E)).eval2_pderiv_sum_smul_map ∘ co := by
    rw [coordinate_factor_map]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, hme_100, hDz⟩ := (hd.filtered_piece_le_homogeneous_image E (M.map (algebraMap F E)) h_le_5382 z).1 hz
  obtain ⟨⟨-, h_exists_127, -⟩, h_loc_17076, Ψ, hiso, -⟩ := hme_100
  refine ⟨D, Ψ, h_loc_17076, h_exists_127, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (standard_monomial_mem_bounded hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := h_le_6314 q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (standard_monomial_weight_pos hg hp).le]
  exact hle

private theorem cyclic_divisor_presentation_bound (hS : BoundedPolynomialPresentation) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : CyclicInvariantDivisor F g n}
    (hdisc : ∀ (D : CyclicInvariantDivisor E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.theta_value_entry_nonvanishing →
      (M.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v ι μ)
    {D : CyclicInvariantDivisor E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.theta_value_entry_nonvanishing) (h_exists_127 : D.RelatedMatrixImages)
    (h_loc_17268 : (M.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (height_bound_scaled_monomial : ∀ p ∈ standard_monomials g n, v (D.eval2_pderiv_sum_smul_map p) ≤ v a ^ p.weighted_norm_mul_le.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, aev_102, -⟩ := hS.core_identity_2 E g D.toFixedPairDecomposition hD.1
  obtain ⟨D', Θ, h_loc_15962, hDs, -, -, -, h_loc_12341, -⟩ := aev_102 (Units.mk0 a ha)⁻¹
  have h_loc_16179 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have h_le_1486 : ∀ p ∈ Genus_1.standard_monomials g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := height_bound_scaled_monomial (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [h_loc_16179, map_mul, map_pow] at h
    have ten_101 : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have com_102 : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : sta_100 n) ∈ standard_monomials g n := by
      simp only [standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := height_bound_scaled_monomial _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.finite_absolute_value_bound E v g D' hg h_loc_15962 (h_loc_12341 h_exists_127) h_le_1486
  have eval2_smul_of_is_homogeneous : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun wed_100 => ?_, fun wed_100 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have polynomial_span_condition_holds : v (2 : E) = 2 := by simpa using wed_100 2
    have h_loc_2970 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, polynomial_span_condition_holds]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD h_loc_17268 (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [wed_100]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [h_loc_16179, heq, map_mul, map_inv₀, map_pow, h_loc_2970, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := com_102 i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, h_loc_2970, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100
    refine hdisc D Ψ _ v hD h_loc_17268 (mul_ne_zero (pow_ne_zero 2 eval2_smul_of_is_homogeneous) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 wed_100
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [h_loc_16179, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := com_102 i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem infinite_place_apply_nat_cast {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finite_place_log_sum_nat {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w m)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w m) = -(finrank ℚ E * Real.log m) := by
  have hx : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : (Function.mulSupport fun w : FinitePlace E => w m).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w m)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (m : E) = algebraMap ℚ E (m : ℚ) := by simp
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
  intro hE hML htable hlo_168 h_loc_9962 g n r ε B hg h_loc_8005 F _ _ hr A χ S hA hχ h_loc_10644
  obtain ⟨M, hMf, hMg, orbit_height, hdisc⟩ := h_loc_9962 F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := h_loc_8005 M.card_mul_error_le ⟨hMf.1.1.card, hMf.1.1.range⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint (M.eval2_pderiv_sum_smul_map ∘ co) := ((htable g n M.card_mul_error_le Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.ThetaValueCompatibility (M.eval2_pderiv_sum_smul_map ∘ co) (S : Set (FinitePlace F)) :=
    hlo_168 g n M.card_mul_error_le Q co cell hg hdesc F M S hMf fun w hw => orbit_height w (h_loc_10644 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.eval2_pderiv_sum_smul_map ∘ co) S exists_ad_nilpotent_eigenvector_of_row_pairings S.finite_toSet hoff
  have h_loc_12207 := hE.cells.specializes_to_endomorphism_polynomial.core_identity_2
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_127, h_loc_17268, height_bound_scaled_monomial⟩ := polynomial_system_estimate_1 h_loc_12207 hML hg hdesc hMf v.1 (a v) (ha v)
    exact (cyclic_divisor_presentation_bound hE.cells.specializes_to_endomorphism_polynomial hg (hdisc E) hD h_exists_127 h_loc_17268 v.1 ha0 height_bound_scaled_monomial).1
      (infinite_place_apply_nat_cast v)
  have h_finite_82 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, h_exists_127, h_loc_17268, height_bound_scaled_monomial⟩ := polynomial_system_estimate_1 h_loc_12207 hML hg hdesc hMf v.1 (b v) (hb v)
    exact (cyclic_divisor_presentation_bound hE.cells.specializes_to_endomorphism_polynomial hg (hdisc E) hD h_exists_127 h_loc_17268 v.1 ha0 height_bound_scaled_monomial).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v wed_100 => right_ne_zero_of_mul wed_100) h_loc_19203, ← mul_finsum, height_bound_prod]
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

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
