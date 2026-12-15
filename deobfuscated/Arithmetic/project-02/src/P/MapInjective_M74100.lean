import P.ModelLiftingPrinciples_M31198

open scoped LaurentSeries
open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open OppositeUnipotentFactorization Cone

variable {g : ℕ}

private lemma small_scalar_is_unit (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma is_unit_small_of_valuation_eq_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma is_unit_small_of_rat_mem {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have eva_108 : (small g : L) ≠ 0 := (small_scalar_is_unit L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [eva_108]

private lemma map_decomposition_coeff {R R' : Type} [CommRing R] [CommRing R'] (C : FixedPairDecomposition R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma ext_of_indices_and_coeffs {R : Type} [CommRing R] {C C' : FixedPairDecomposition R g} (hg : C.card_mul_error_le = C'.card_mul_error_le)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [FixedPairDecomposition.c] using hc j (n + j)

private lemma map_injective_1 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : FixedPairDecomposition R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.card_mul_error_le = C'.card_mul_error_le := by simpa [FixedPairDecomposition.map] using congrArg FixedPairDecomposition.card_mul_error_le h
  exact ext_of_indices_and_coeffs hg fun j w => hρ (by rw [← map_decomposition_coeff, ← map_decomposition_coeff, h])

private lemma ordered_family_iso_refl_1 (cells : CoreHypotheses) {R : Type} [CommRing R] (C : FixedPairDecomposition R g) : C.OrderedFamilyIso C 1 AlgEquiv.refl :=
  ⟨(cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma pair_decomposition_of_form (cells : CoreHypotheses) {L : Type} [Field L] [CharZero L] {C : FixedPairDecomposition L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.IsForm_1 S) : C.pair_decomposition_compatible_1 S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, ordered_family_iso_refl_1 cells C, ?_⟩, hN, ?_⟩
  · simp only [FixedPairDecomposition.fif_100, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (small_scalar_is_unit L g) hV hE).1

private lemma ordered_family_iso_symm_trans (cells : CoreHypotheses) {R : Type} [CommRing R] {C D D' : FixedPairDecomposition R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.OrderedFamilyIso D 1 Φ) (h' : C.OrderedFamilyIso D' 1 Ψ) : D.OrderedFamilyIso D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1).2 Φ h.1
  have hc' := ((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma not_coprime_triple_sequence (cells : CoreHypotheses) (valued_polynomial_data : divisor_space_polynomial_system_condition) {L : Type} [Field L] {D : FixedPairDecomposition L g} (hg : 0 < g)
    (hD : D.theta_value_entry_nonvanishing) (hδ : D.pair_decomposition_condition fun _ : Unit => 1) : ¬ D.CoprimeTripleSequence := fun hb =>
  (valued_polynomial_data L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.finset_integral_spec L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma fixed_pair_decomposition_transport (maximal : intermediate_field_valuation_principle) (valued_polynomial_data : divisor_space_polynomial_system_condition) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : FixedPairDecomposition O g} {D' : FixedPairDecomposition L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.theta_value_entry_nonvanishing) (hδ : D₀.pair_decomposition_condition fun _ : Unit => 1) (hV : D'.theta_value_entry_nonvanishing) (hN : D'.RelatedMatrixImages)
    (hiso : (D₀.map O.subtype).OrderedFamilyIso D' 1 Φ) : ∃ q ∈ standard_monomials g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (valued_polynomial_data O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma cardinality_and_separated_critical_values {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : Isw_100 g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ standard_monomials g) : ∃ p ∈ Q.scaled_ball_mean_le_integral, co p = q := by
  have hq' : q ∈ (bounded_standard_monomials g : Set (ℕ × ℤ)) := by
    simp only [standard_monomials, bounded_standard_monomials, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma exists_eventual_residue_bound {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : Isw_100 g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.DifferentialGenericPoint x) :
    ∃ C : FixedPairDecomposition L g, C.IsForm_1 S₀ ∧ C.exists_embedding_tensor_retraction co = x :=
  (hQ.point L x).1 hx.1

theorem field_extension_condition_39 : core_analytic_condition_1 := by
  intro cells maximal valued_polynomial_data prime_power_bound g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ bounded_standard_monomials g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.deg_101.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.deg_101.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [standard_monomials, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := exists_eventual_residue_bound hQ hx
    have h_le_7604 : C.pair_decomposition_condition fun _ : Unit => 1 := ((prime_power_bound g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.filtered_piece_le_homogeneous_image L C hC (Q.base, C.exists_embedding_tensor_retraction co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact pair_decomposition_of_form cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [FixedPairDecomposition.exists_embedding_tensor_retraction]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.card_mul_error_le
        · left
          simp [FixedPairDecomposition.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [FixedPairDecomposition.c, h, zero_sub]
          simpa using hC.1.exists_optimal_coeff_minor _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z).1 hz
      have h_loc_3782 := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have h_le_2837 := (valued_polynomial_data L g C D hg hC.1).2.1 1 Φ h_loc_3782 hΦ h_le_7604
      by_contra eva_108
      push Not at eva_108
      refine not_coprime_triple_sequence cells valued_polynomial_data hg h_loc_3782 h_le_2837 ((cells.finset_integral_spec L g D hg h_loc_3782).2.1 (small_scalar_is_unit L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := cardinality_and_separated_critical_values hQ hq
      rw [← hz] at eva_108
      exact eva_108 p hp
    · obtain ⟨C', Φ, h_arg_932, aev_102, hiso, -, -, hN, hE⟩ :=
        (cells.specializes_to_endomorphism_polynomial.core_identity_2 L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have co_mul_vec_eq_map_of_real_mul_vec : C'.exists_embedding_tensor_retraction co = Q.eval_weighted_homogeneous_scale μ (C.exists_embedding_tensor_retraction co) := by
        funext p
        simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, System.eval_weighted_homogeneous_scale, aev_102.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_loc_18874 : C'.IsForm_1 S₀ := ⟨h_arg_932, hE hC.2.1, hN hC.2.2.1, aev_102.1.trans hC.2.2.2⟩
      have h_loc_7669 := (valued_polynomial_data L g C C' hg hC.1).2.1 _ Φ h_arg_932 hiso h_le_7604
      refine ⟨co_mul_vec_eq_map_of_real_mul_vec ▸ ((prime_power_bound g S₀ Q co cell hg hQ L).1 C' h_loc_18874).1.2 h_loc_7669, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z).1 hz
      obtain ⟨D', Ψ, h_arg_5259, h_arg_9127, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (valued_polynomial_data L g C D hg hC.1).1 _ C' D' _ b aev_102 h_arg_9127 hD
      rw [← co_mul_vec_eq_map_of_real_mul_vec]
      refine (hQ.filtered_piece_le_homogeneous_image L C' h_loc_18874 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, System.eval_weighted_homogeneous_scale, h_arg_9127.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v wed_100
    obtain ⟨C, hC, rfl⟩ := exists_eventual_residue_bound hQ hx
    exact hQ.eq_of_coefficient_map_eq L C S b hC hS v wed_100
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := exists_eventual_residue_bound hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z).1 hz
    rw [hQ.deg_101.1] at hW
    have hs : IsUnit (small g : O) := is_unit_small_of_valuation_eq_one hW
    have derivation_mem_2 : ∀ p, D.exists_embedding_tensor_retraction co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, is_unit_of_matrix_base_change, hiff⟩ :=
      (prime_power_bound g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 derivation_mem_2
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := fixed_pair_decomposition_transport maximal valued_polynomial_data hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [is_unit_of_matrix_base_change]; exact ordered_family_iso_refl_1 cells D)
      obtain ⟨p, hp, rfl⟩ := cardinality_and_separated_critical_values hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (derivation_mem_2 p)) (not_lt.1 hnot)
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
      obtain ⟨D', -, h_arg_5259, h_arg_9127, -, -, -, hN', -⟩ :=
        (cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η hlt_103)
      obtain ⟨E, Ψ, h_le_6567, h_le_1629, h_arg_5619, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D₀ h₀).2.2.2.2.1 u
      have h_loc_17491 := (valued_polynomial_data O g D₀ E hg h₀).2.1 u Ψ h_le_6567 h_arg_5619 hδ₀
      have hc : D'.exists_embedding_tensor_retraction co = Q.eval_weighted_homogeneous_scale η z.2 := by
        rw [← hz2]
        funext p
        simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, System.eval_weighted_homogeneous_scale, h_arg_9127.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_mem_1451 : ∀ p, D'.exists_embedding_tensor_retraction co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, h_loc_4719, h_arg_14690⟩ :=
        (prime_power_bound g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs h_arg_5259 (hN' hD.2.1) (h_arg_9127.1.trans hD.1.2.2.1) h_mem_1451
      have h_loc_1447 : E.map O.subtype = D' := by
        refine ext_of_indices_and_coeffs ?_ fun j w => ?_
        · rw [h_arg_9127.1, ← is_unit_of_matrix_base_change]
          exact h_le_1629.1
        · rw [map_decomposition_coeff, h_le_1629.2, map_mul, ten_101, ← map_decomposition_coeff, is_unit_of_matrix_base_change, h_arg_9127.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have h_loc_108 : E' = E := map_injective_1 (ρ := O.subtype) Subtype.val_injective (h_loc_4719.trans h_loc_1447.symm)
      rw [h_loc_108] at h_arg_14690
      rw [← hc]
      exact h_arg_14690.2 h_loc_17491
  · rintro L _ _ x O hx h_mem_2440 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := exists_eventual_residue_bound hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z).1 hz
    obtain ⟨b', D', hD', h_loc_9725⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z').1 hz'
    have hs : IsUnit (small g : O) := is_unit_small_of_rat_mem h_mem_2440
    have derivation_mem_2 : ∀ p, D.exists_embedding_tensor_retraction co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, is_unit_of_matrix_base_change, hiff⟩ :=
      (prime_power_bound g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 derivation_mem_2
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := fixed_pair_decomposition_transport maximal valued_polynomial_data hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [is_unit_of_matrix_base_change]; exact ordered_family_iso_symm_trans cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := cardinality_and_separated_critical_values hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← h_loc_9725]
    exact not_lt.1 hnot

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
