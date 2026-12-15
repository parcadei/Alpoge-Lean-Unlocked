import P.ModelLiftingPrinciples_M30599

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1

private theorem fixed_pair_decomposition_ext {R : Type} [CommRing R] {g : ℕ} {C C' : FixedPairDecomposition R g} (h₁ : C.card_mul_error_le = C'.card_mul_error_le)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [FixedPairDecomposition.c] using h₂ j (m + j)

private theorem cyclic_invariant_divisor_ext {R : Type} [CommRing R] {g n : ℕ} {M M' : CyclicInvariantDivisor R g n}
    (h₁ : M.toFixedPairDecomposition = M'.toFixedPairDecomposition) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem pair_decomposition_compatible (admissibility_condition_2 : pairing_absolute_value_hypothesis) {K ι : Type} [Field K] {g n : ℕ} (M : CyclicInvariantDivisor K g n)
    (M' : ι → CyclicInvariantDivisor K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.theta_value_entry_nonvanishing) (h : M.pair_decomposition_compatibility M') :
    M.toFixedPairDecomposition.pair_decomposition_compatibility fun a => (M' a).toFixedPairDecomposition := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨h_loc_24619, -, -⟩ := (admissibility_condition_2 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (admissibility_condition_2 L g n (M.map ρ) hg h_loc_24619).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg CyclicInvariantDivisor.toFixedPairDecomposition ha⟩

theorem field_ring_condition_holds : effective_bound_condition_4 := by
  intro finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM exists_bounded_automorphy_factor_1 hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, h_loc_1476, aev_102, hΨ, -⟩ := finite_condition_of_radial_contraction.cells.exists_center_of_affine_open O K ι g M.toFixedPairDecomposition (fun a => (M' a).toFixedPairDecomposition)
    D.toFixedPairDecomposition μ Φ hg hs hM.1 (pair_decomposition_compatible admissibility_condition_2 M M' hg hsK hM exists_bounded_automorphy_factor_1) hD.1 hiso.1
  choose p hp using fun i =>
    (((finite_valuation_data O g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ h_loc_1476 hΨ).1.exists
  let D' : CyclicInvariantDivisor O g n := ⟨Dc, p⟩
  have hD' : D'.theta_value_entry_nonvanishing := ⟨h_loc_1476, fun i => (hp i).1⟩
  have h_loc_17824 : D.OrderedFamilyIso D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, h_loc_17824⟩
  obtain ⟨h_loc_18421, -, h_arg_14212⟩ := (admissibility_condition_2 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := h_arg_14212 D' 1 Ψ hD' h_loc_17824
  rw [map_one] at hΦ₁
  obtain ⟨h_loc_12066, -, -⟩ := (admissibility_condition_2 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have h_loc_24694 := ((admissibility_condition_2 K g n M hg hM).2.2.2.1 _ μ Φ h_loc_18421 hiso).2.2.2 _ 1 Φ₁ h_loc_12066 hΦ₁
  rw [mul_one] at h_loc_24694
  obtain ⟨b, -, h_lt_686, h_loc_20005, h_analytic_2, -⟩ := exists_bounded_automorphy_factor_1.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (admissibility_condition_2 K g n (M' a) hg h_lt_686).2.1 μ
  have hMN := ((admissibility_condition_2 K g n M hg hM).2.2.2.1 _ 1 h_loc_20005 h_lt_686 h_analytic_2).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.toFixedPairDecomposition = (D'.map (algebraMap O K)).toFixedPairDecomposition := by
    refine fixed_pair_decomposition_ext (hsN.1.trans aev_102.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, Sum.elim_inl, sta_100.weighted_norm_mul_le] at this
    rw [this]
    exact (aev_102.2 j w).symm
  have h_loc_12539 : M.toFixedPairDecomposition.OrderedFamilyIso (D'.map (algebraMap O K)).toFixedPairDecomposition μ (h_loc_20005.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (finite_condition_of_radial_contraction.cells.finite_integer_condition_3 K g M.toFixedPairDecomposition μ hM.1).1 _ _ _ hg hsK.ne_zero h_loc_12539 h_loc_24694.1
  have wed_100 : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((finite_valuation_data K g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ h_loc_12066.1 h_loc_24694.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨h_loc_12066.2 i, h_loc_24694.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← cyclic_invariant_divisor_ext hc wed_100]
  exact hsN

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
