import P.ModelLiftingPrinciples_M30599

open scoped LaurentSeries
open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Cone

variable {g n : ℕ}

private lemma small_scalar_is_unit (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (Genus_1.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma is_unit_small_of_valuation_eq_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (Genus_1.small g : L) = 1) : IsUnit (Genus_1.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma is_unit_small_of_rat_mem {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (Genus_1.small g : O) := by
  have eva_108 : (Genus_1.small g : L) ≠ 0 := (small_scalar_is_unit L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(Genus_1.small g : L)⁻¹, by simpa using h (Genus_1.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [eva_108]

private lemma map_decomposition_coeff {R R' : Type} [CommRing R] [CommRing R'] (C : Genus_1.FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma ext_of_indices_and_coeffs {R : Type} [CommRing R] {C C' : Genus_1.FixedPairDecomposition R g} (hg : C.card_mul_error_le = C'.card_mul_error_le)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [Genus_1.FixedPairDecomposition.c] using hc j (n + j)

private lemma fixed_pair_map_injective {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : Genus_1.FixedPairDecomposition R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.card_mul_error_le = C'.card_mul_error_le := by simpa [Genus_1.FixedPairDecomposition.map] using congrArg Genus_1.FixedPairDecomposition.card_mul_error_le h
  exact ext_of_indices_and_coeffs hg fun j w => hρ (by rw [← map_decomposition_coeff, ← map_decomposition_coeff, h])

private lemma map_injective_1 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : CyclicInvariantDivisor R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.toFixedPairDecomposition = M'.toFixedPairDecomposition := fixed_pair_map_injective hρ (congrArg CyclicInvariantDivisor.toFixedPairDecomposition h)
  have wed_100 : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg CyclicInvariantDivisor.val h) i) j)
  cases M
  cases M'
  simp only at hc wed_100
  subst hc wed_100
  rfl

private lemma coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] (M : CyclicInvariantDivisor R g n) (ρ : R →+* R') (p : sta_100 n) :
    (M.map ρ).eval2_pderiv_sum_smul_map p = ρ (M.eval2_pderiv_sum_smul_map p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma ordered_family_iso_refl_1 (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {R : Type} [CommRing R] (C : Genus_1.FixedPairDecomposition R g) :
    C.OrderedFamilyIso C 1 AlgEquiv.refl :=
  ⟨(cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma ordered_family_iso_symm_trans (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {R : Type} [CommRing R] {C D D' : Genus_1.FixedPairDecomposition R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderedFamilyIso D 1 Φ) (h' : C.OrderedFamilyIso D' 1 Ψ) : D.OrderedFamilyIso D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1).2 Φ h.1
  have hc' := ((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma pair_decomposition_of_point_transfer {R : Type} [CommRing R] {M : CyclicInvariantDivisor R g n} (h : M.PointTransferHypotheses) :
    M.toFixedPairDecomposition.pair_decomposition_condition fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma pair_decomposition_of_form (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (admissibility_condition_2 : pairing_absolute_value_hypothesis) {L : Type} [Field L] [CharZero L]
    {M : CyclicInvariantDivisor L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.IsForm_1 S) : M.pair_decomposition_compatible_1 S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, h_loc_23753⟩ := hM
  have pairing_neg_left : M.fif_100 (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [Genus_1.FixedPairDecomposition.fif_100, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, ordered_family_iso_refl_1 cells M.toFixedPairDecomposition, pairing_neg_left⟩, hN,
    (cells.normalForm L g M.toFixedPairDecomposition hg (small_scalar_is_unit L g) hV hE).1⟩, h_loc_23753, AlgEquiv.refl,
    (admissibility_condition_2 L g n M hg h_loc_23753).1, pairing_neg_left⟩

private lemma not_coprime_triple_sequence (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (valued_polynomial_data : Genus_1.divisor_space_polynomial_system_condition) {L : Type} [Field L]
    {D : Genus_1.FixedPairDecomposition L g} (hg : 0 < g) (hD : D.theta_value_entry_nonvanishing) (hδ : D.pair_decomposition_condition fun _ : Unit => 1) : ¬ D.CoprimeTripleSequence := fun hb =>
  (valued_polynomial_data L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.finset_integral_spec L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma fixed_pair_decomposition_transport (maximal : Genus_1.intermediate_field_valuation_principle) (valued_polynomial_data : Genus_1.divisor_space_polynomial_system_condition) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (Genus_1.small g : O)) {D₀ : Genus_1.FixedPairDecomposition O g}
    {D' : Genus_1.FixedPairDecomposition L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.theta_value_entry_nonvanishing) (hδ : D₀.pair_decomposition_condition fun _ : Unit => 1)
    (hV : D'.theta_value_entry_nonvanishing) (hN : D'.RelatedMatrixImages) (hiso : (D₀.map O.subtype).OrderedFamilyIso D' 1 Φ) :
    ∃ q ∈ Genus_1.standard_monomials g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (valued_polynomial_data O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma related_matrix_images_of_scale (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {R : Type} [CommRing R] {M M' : CyclicInvariantDivisor R g n} {μ : Rˣ}
    (hV : M.toFixedPairDecomposition.theta_value_entry_nonvanishing) (hN : M.RelatedMatrixImages) (h : M.ScaleHierarchy μ M') : M'.RelatedMatrixImages := by
  obtain ⟨C', -, -, aev_102, -, -, -, hN', -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hV).2.2.2.2.1 μ
  have hC : M'.toFixedPairDecomposition = C' := ext_of_indices_and_coeffs (h.1.trans aev_102.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, Sum.elim_inl, sta_100.weighted_norm_mul_le] at hj
    rw [hj, aev_102.2]
  have hC' : C'.RelatedMatrixImages := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma standard_monomial_weight_bound {p : sta_100 n} (hp : p ∈ bounded_standard_monomials g n) : p.weighted_norm_mul_le.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [bounded_standard_monomials, Finset.inl_mem_disjSum] at hp
    simp only [Genus_1.bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [bounded_standard_monomials, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma weighted_norm_pos (hg : 0 < g) {p : sta_100 n} (hp : p ∈ standard_monomials g n) : 0 < p.weighted_norm_mul_le := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [standard_monomials, Finset.inl_mem_disjSum] at hp
    simp only [Genus_1.standard_monomials, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl]
    omega
  · rw [standard_monomials, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [sta_100.weighted_norm_mul_le, Sum.elim_inr]
    omega

private lemma cardinality_and_separated_critical_values {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → sta_100 n} {cell : Fin Q.r → Finset ℕ}
    (hQ : Isw_100 g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ Genus_1.standard_monomials g) : ∃ p ∈ Q.scaled_ball_mean_le_integral, co p = Sum.inl q := by
  have hq' : (Sum.inl q : sta_100 n) ∈ bounded_standard_monomials g n := by
    rw [bounded_standard_monomials, Finset.inl_mem_disjSum]
    simp only [Genus_1.standard_monomials, Genus_1.bounded_standard_monomials, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : sta_100 n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, standard_monomials, Finset.inl_mem_disjSum]
  exact hq

theorem polynomial_valuation_criterion_11 : tangent_condition := by
  intro finite_condition_of_radial_contraction admissibility_condition_2 table g n S₀ Q co cell hg hQ
  have cells := finite_condition_of_radial_contraction.cells
  have hwt : ∀ p, Q.wt p = (co p).weighted_norm_mul_le := hQ.box.2.1
  have hcell : ∀ p, co p ∈ bounded_standard_monomials g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.deg_101.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.deg_101.1, Genus_1.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (standard_monomial_weight_bound (hcell p)))
    · rw [hwt]
      exact weighted_norm_pos hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have hlo_168 : M.PointTransferHypotheses := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have h_loc_23921 := admissibility_condition_2 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.filtered_piece_le_homogeneous_image L M hM (Q.base, M.eval2_pderiv_sum_smul_map ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact pair_decomposition_of_form cells admissibility_condition_2 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases co_mul_vec_eq_map_of_real_mul_vec : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [co_mul_vec_eq_map_of_real_mul_vec] at hp
        simp only [sta_100.weighted_norm_mul_le, Sum.elim_inl, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.card_mul_error_le
          · left
            simp [Genus_1.FixedPairDecomposition.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [Genus_1.FixedPairDecomposition.c, h, zero_sub]
            simpa using hM.1.1.exists_optimal_coeff_minor _ hj _ hj
      · have hk := hcell p
        rw [co_mul_vec_eq_map_of_real_mul_vec, bounded_standard_monomials, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [co_mul_vec_eq_map_of_real_mul_vec] at hp
        simp only [sta_100.weighted_norm_mul_le, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have h_loc_3782 : D.theta_value_entry_nonvanishing := hD.2.1
      have h_le_2837 : D.toFixedPairDecomposition.pair_decomposition_condition fun _ : Unit => 1 :=
        pair_decomposition_of_point_transfer ((h_loc_23921.2.2.2.1 D 1 Φ h_loc_3782 hΦ).2.1 hlo_168)
      by_contra eva_108
      push Not at eva_108
      refine not_coprime_triple_sequence cells finite_condition_of_radial_contraction.scale hg h_loc_3782.1 h_le_2837
        ((cells.finset_integral_spec L g D.toFixedPairDecomposition hg h_loc_3782.1).2.1 (small_scalar_is_unit L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := cardinality_and_separated_critical_values hQ hq
      have h0 := eva_108 p hp
      rw [← hz] at h0
      simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, hcop] using h0
    · obtain ⟨M', Φ, h_loc_21732, aev_102, hiso, complex_function_pairing⟩ := h_loc_23921.2.1 (Units.mk0 μ hμ)
      have co_mul_vec_eq_map_of_real_mul_vec : M'.eval2_pderiv_sum_smul_map ∘ co = Q.eval_weighted_homogeneous_scale μ (M.eval2_pderiv_sum_smul_map ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale, aev_102.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_loc_14682 : M'.IsForm_1 S₀ := complex_function_pairing S₀ hM
      have h_loc_22669 : M'.PointTransferHypotheses := (h_loc_23921.2.2.2.1 M' _ Φ h_loc_21732 hiso).2.1 hlo_168
      refine ⟨co_mul_vec_eq_map_of_real_mul_vec ▸ ((table g n S₀ Q co cell hg hQ L).1 M' h_loc_14682).1.2 h_loc_22669, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z).1 hz
      obtain ⟨D', -, -, h_arg_9127, -⟩ := (admissibility_condition_2 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := h_loc_23921.2.2.2.2.1 _ M' D D' (cell z.1) b aev_102 h_arg_9127 hD
      rw [← co_mul_vec_eq_map_of_real_mul_vec]
      refine (hQ.filtered_piece_le_homogeneous_image L M' h_loc_14682 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale, h_arg_9127.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v wed_100
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.eq_of_coefficient_map_eq L M S b hM hS v wed_100
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z).1 hz
    rw [hQ.deg_101.1] at hW
    have hs : IsUnit (Genus_1.small g : O) := is_unit_small_of_valuation_eq_one hW
    have derivation_mem_2 : ∀ p, D.eval2_pderiv_sum_smul_map (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have h_loc_11017 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, is_unit_of_matrix_base_change, hiff⟩ := h_loc_11017.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 derivation_mem_2
    have hδ₀ : D₀.PointTransferHypotheses := hiff.1 (by rw [hz2]; exact hl)
    have h_loc_1339 : D₀.toFixedPairDecomposition.map O.subtype = D.toFixedPairDecomposition := congrArg CyclicInvariantDivisor.toFixedPairDecomposition is_unit_of_matrix_base_change
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := fixed_pair_decomposition_transport finite_condition_of_radial_contraction.maximal finite_condition_of_radial_contraction.scale hg hs h₀.1 (pair_decomposition_of_point_transfer hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [h_loc_1339]; exact ordered_family_iso_refl_1 cells D.toFixedPairDecomposition)
      obtain ⟨p, hp, hcop⟩ := cardinality_and_separated_critical_values hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, hcop] using derivation_mem_2 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
    · have hlt_103 : η ≠ 0 := by
        rintro rfl
        simp at hη
      have h_mem_780 : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, h_mem_780⟩).2 hη
      have ten_101 : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      have h_loc_23011 := admissibility_condition_2 L g n D hg hD.2.1
      obtain ⟨D', -, h_arg_5259, h_arg_9127, -⟩ := h_loc_23011.2.1 (Units.mk0 η hlt_103)
      obtain ⟨E, Ψ, h_le_6567, h_le_1629, h_arg_5619, -⟩ := (admissibility_condition_2 O g n D₀ hg h₀).2.1 u
      have h_loc_17491 : E.PointTransferHypotheses := ((admissibility_condition_2 O g n D₀ hg h₀).2.2.2.1 E u Ψ h_le_6567 h_arg_5619).2.1 hδ₀
      have hc : D'.eval2_pderiv_sum_smul_map ∘ co = Q.eval_weighted_homogeneous_scale η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale, h_arg_9127.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_mem_1451 : ∀ p, D'.eval2_pderiv_sum_smul_map (co p) ∈ O := fun p => by
        have h : (D'.eval2_pderiv_sum_smul_map ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, h_loc_4719, h_arg_14690⟩ := h_loc_11017.2.2 O D' z.1 hs h_arg_5259 (related_matrix_images_of_scale cells hD.2.1.1 hD.1.2.1 h_arg_9127)
        (h_arg_9127.1.trans hD.1.1.2.2.1) h_mem_1451
      have h_loc_1447 : E.map O.subtype = D' := by
        refine h_loc_23011.2.2.1 (Units.mk0 η hlt_103) _ _ ⟨?_, fun p => ?_⟩ h_arg_9127
        · rw [← is_unit_of_matrix_base_change]
          exact h_le_1629.1
        · rw [← is_unit_of_matrix_base_change, coordinate_factor_map, coordinate_factor_map, h_le_1629.2, map_mul, ten_101, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_loc_108 : E' = E := map_injective_1 (ρ := O.subtype) Subtype.val_injective (h_loc_4719.trans h_loc_1447.symm)
      rw [h_loc_108] at h_arg_14690
      rw [← hc]
      exact h_arg_14690.2 h_loc_17491
  · rintro L _ _ x O hx h_mem_2440 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z).1 hz
    obtain ⟨b', D', hD', h_loc_9725⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z').1 hz'
    have hs : IsUnit (Genus_1.small g : O) := is_unit_small_of_rat_mem h_mem_2440
    have derivation_mem_2 : ∀ p, D.eval2_pderiv_sum_smul_map (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, is_unit_of_matrix_base_change, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 derivation_mem_2
    have hδ₀ : D₀.PointTransferHypotheses := hiff.1 (by rw [hz2]; exact hl)
    have h_loc_1339 : D₀.toFixedPairDecomposition.map O.subtype = D.toFixedPairDecomposition := congrArg CyclicInvariantDivisor.toFixedPairDecomposition is_unit_of_matrix_base_change
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := fixed_pair_decomposition_transport finite_condition_of_radial_contraction.maximal finite_condition_of_radial_contraction.scale hg hs h₀.1 (pair_decomposition_of_point_transfer hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [h_loc_1339]; exact ordered_family_iso_symm_trans cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := cardinality_and_separated_critical_values hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_loc_9725]
    simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, hcop] using not_lt.1 hnot

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
