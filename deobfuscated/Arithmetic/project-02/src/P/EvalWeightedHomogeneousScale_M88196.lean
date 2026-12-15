import P.ModelLiftingPrinciples_M31198

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open OppositeUnipotentFactorization

variable {R : Type} [CommRing R] {g : ℕ}

private lemma FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound {C C' C'' : FixedPairDecomposition R g} {μ : Rˣ} (h' : C.ScaleHierarchy μ C')
    (h'' : C.ScaleHierarchy μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_loc_24954, combined_constant_le⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := combined_constant_le j (n + j)
    simp only [FixedPairDecomposition.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_loc_24954
  subst hf
  rw [hg', h_loc_24954]

private lemma FixedPairDecomposition.OrderedFamilyIso.pair_decomposition_unit (cells : CoreHypotheses) {C D : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hD : D.theta_value_entry_nonvanishing)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.OrderedFamilyIso D μ Φ) (hd : C.pair_decomposition_condition fun _ : Unit => (1 : R)) :
    D.pair_decomposition_condition fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have h_loc_19058 := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso h_analytic_55 hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← h_loc_19058.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma FixedPairDecomposition.ring_map_comp_compatible {R' R'' : Type} [CommRing R'] [CommRing R''] (C : FixedPairDecomposition R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma FixedPairDecomposition.not_coprime_triple_sequence_after_map (cells : CoreHypotheses) {C : FixedPairDecomposition R g} (hg : 0 < g) (hC : C.theta_value_entry_nonvanishing)
    (hd : C.pair_decomposition_condition fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).CoprimeTripleSequence := by
  intro h_loc_9509
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have wed_100 : (C.map ρ).theta_value_entry_nonvanishing := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).theta_value_entry_nonvanishing :=
    ((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have h_loc_5640 : (C.map (ι.comp ρ)).CoprimeTripleSequence := by
    rw [← FixedPairDecomposition.ring_map_comp_compatible]
    exact (cells.finset_integral_spec L g (C.map ρ) hg wed_100).2.2.2 _ ι h_loc_9509
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.finset_integral_spec _ g _ hg hv').1 h_loc_5640 hic

private lemma FixedPairDecomposition.pair_decomposition_compatible_1.eval_weighted_homogeneous_scale (cells : CoreHypotheses) {C D C' D' : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.ScaleHierarchy μ C') (hD' : D.ScaleHierarchy μ D')
    (hs : C.pair_decomposition_compatible_1 S b D) : ∃ b', C'.pair_decomposition_compatible_1 S b' D' := by
  obtain ⟨⟨analytic_polynomial_condition_of_special_linear, h_loc_17076, h_mem_2232, Φ, hiso, pairing_neg_left⟩, hN, h_loc_2086⟩ := hs
  obtain ⟨C₁, witt_lift_equation, -, hC₁, h_loc_4714, h_cont_19, -, -, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, h_loc_6094, h_arg_5347, h_le_6526, h_arg_6042, h_cont_57, h_arg_9232, h_loc_9999, -⟩ :=
    (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D h_loc_17076).2.2.2.2.1 μ
  obtain rfl := FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound hC' hC₁
  obtain rfl := FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound hD' h_le_6526
  have h_loc_23921 := cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R
  have hsymm := ((h_loc_23921.2 μ).2 witt_lift_equation h_loc_4714.1).1
  have h1 := ((h_loc_23921.2 1).2 Φ hiso.1).2.1 μ h_loc_6094 h_arg_6042.1
  have h2 := ((h_loc_23921.2 μ⁻¹).2 witt_lift_equation.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have eval2_smul_of_is_homogeneous : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • witt_lift_equation (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [FixedPairDecomposition.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, h_cont_19, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have weighted_product_neg_right : C'.fif_100 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • witt_lift_equation (C.fif_100 b) := by
    simp only [FixedPairDecomposition.fif_100, hf, map_add, map_sum, eval2_smul_of_is_homogeneous, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_arg_5347, ?_, witt_lift_equation.symm.trans (Φ.trans h_loc_6094), ⟨h2, ?_⟩, ?_⟩, h_loc_9999 hN, ?_⟩⟩
  · simp [analytic_polynomial_condition_of_special_linear h (hC'.1 ▸ hh)]
  · rw [hD'.1, h_mem_2232]
  · rw [← h_arg_6042.2, ← hiso.2, ← h_loc_4714.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [weighted_product_neg_right, AlgEquiv.trans_apply, AlgEquiv.trans_apply, eval2_smul_of_is_homogeneous, AlgEquiv.symm_apply_apply,
      eval2_smul_of_is_homogeneous, pairing_neg_left, eval2_smul_of_is_homogeneous]
    ext n
    rw [HahnSeries.coeff_smul, h_cont_57, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [h_arg_9232]
    exact h_loc_2086

theorem valued_ring_property : polynomial_system_of_core_hypotheses := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => FixedPairDecomposition.pair_decomposition_compatible_1.eval_weighted_homogeneous_scale cells hC hC' hD' hs,
    fun _ _ hD hiso hd => FixedPairDecomposition.OrderedFamilyIso.pair_decomposition_unit cells hC hD hiso hd,
    fun hd L _ ρ => FixedPairDecomposition.not_coprime_triple_sequence_after_map cells hg hC hd L ρ⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
