import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

namespace arithmetic_finiteness_principle_holds

theorem map_id_1 {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk card_mul_error_le f =>
    simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem witt_lift_map_id {R : Type} [CommRing R] {g n : ℕ} (M : CyclicInvariantDivisor R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.toFixedPairDecomposition.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : CyclicInvariantDivisor R g n) = M
  rw [map_id_1]
  rfl

theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CyclicInvariantDivisor R g n)
    (ρ : R →+* R') : (M.map ρ).eval2_pderiv_sum_smul_map = ρ ∘ M.eval2_pderiv_sum_smul_map := by
  funext p
  cases p <;> rfl

theorem is_form_map_1 (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : FixedPairDecomposition K g) (hC : C.IsForm_1 S₀) (ρ : K →+* R') : (C.map ρ).IsForm_1 S₀ := by
  have hm := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem is_unit_small {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem is_form_map (algebraic_coordinates_of_basis : LocalSectionAxioms) (finite_ring_data : normalized_gap_data_map) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : CyclicInvariantDivisor K g n)
    (hM : M.IsForm_1 S₀) (ρ : K →+* R') : (M.map ρ).IsForm_1 S₀ :=
  ⟨is_form_map_1 algebraic_coordinates_of_basis.cells M.toFixedPairDecomposition hM.1 ρ, (finite_ring_data g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem ordered_family_iso_symm (cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) {K : Type} [Field K] {g : ℕ} (C D : FixedPairDecomposition K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.OrderedFamilyIso D 1 Φ) : D.OrderedFamilyIso C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem ordered_family_iso_refl_1 {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) : C.OrderedFamilyIso C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem pair_decomposition_of_form (algebraic_coordinates_of_basis : LocalSectionAxioms) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : CyclicInvariantDivisor K g n) (hM : M.IsForm_1 S₀) : M.pair_decomposition_compatible_1 M.card_mul_error_le 0 M := by
  have pairing_neg_left : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.fif_100 (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, FixedPairDecomposition.fif_100, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, ordered_family_iso_refl_1 M.toFixedPairDecomposition, pairing_neg_left⟩, hM.1.2.2.1,
    (algebraic_coordinates_of_basis.cells.normalForm K g M.toFixedPairDecomposition hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨ordered_family_iso_refl_1 M.toFixedPairDecomposition, fun i j => ?_⟩, pairing_neg_left⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((algebraic_coordinates_of_basis.finite_valuation_data K g M.toFixedPairDecomposition hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end arithmetic_finiteness_principle_holds

theorem arithmetic_finiteness_principle_holds : arithmetic_finiteness_principle := by
  intro algebraic_coordinates_of_basis finite_ring_data g n S₀ Q co cell hg h_loc_3740 K _ _ r M M' formHeight_1 hP h_loc_7240
  have hsK : IsUnit (small g : K) := arithmetic_finiteness_principle_holds.is_unit_small g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.eval2_pderiv_sum_smul_map ∘ co) = (M.map ρ).eval2_pderiv_sum_smul_map ∘ co := by
      rw [arithmetic_finiteness_principle_holds.coordinate_factor_map, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (h_loc_3740.filtered_piece_le_homogeneous_image L' (M.map ρ)
      (arithmetic_finiteness_principle_holds.is_form_map algebraic_coordinates_of_basis finite_ring_data hg hsK M formHeight_1 ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_loc_7240.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := h_loc_7240.1 a
    have weight_difference_bound : (M' a).card_mul_error_le = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).eval2_pderiv_sum_smul_map ∘ co), ?_, ?_⟩
    · refine (h_loc_3740.filtered_piece_le_homogeneous_image K M formHeight_1 _).2 ⟨b', M' a, ?_, rfl⟩
      show M.pair_decomposition_compatible_1 (cell z.1) b' (M' a)
      rw [← weight_difference_bound]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).eval2_pderiv_sum_smul_map ∘ co)
      rw [← hD, arithmetic_finiteness_principle_holds.coordinate_factor_map, Function.comp_assoc]
  · obtain ⟨a, -⟩ := h_loc_7240.2 K (RingHom.id K) M.card_mul_error_le 0 M (by
      rw [arithmetic_finiteness_principle_holds.witt_lift_map_id]
      exact arithmetic_finiteness_principle_holds.pair_decomposition_of_form algebraic_coordinates_of_basis hg hsK M formHeight_1)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_loc_3740.filtered_piece_le_homogeneous_image K M formHeight_1 z).1 hz
      obtain ⟨a, ha⟩ := h_loc_7240.2 K (RingHom.id K) (cell z.1) b D
        (by rw [arithmetic_finiteness_principle_holds.witt_lift_map_id]; exact hS)
      exact ⟨a, by rw [← hD, ha, arithmetic_finiteness_principle_holds.witt_lift_map_id]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_loc_7240.1 a
      have hcell : bounded_triple g (M' a).card_mul_error_le := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).card_mul_error_le ∈ Set.range cell := by
        rw [h_loc_3740.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).eval2_pderiv_sum_smul_map ∘ co), (h_loc_3740.filtered_piece_le_homogeneous_image K M formHeight_1 _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.pair_decomposition_compatible_1 (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra eva_108
    push Not at eva_108
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, h_loc_16911, -⟩, hN, -⟩, -, -⟩ := h_loc_7240.1 a
    have hne' : ∀ p ∈ Genus_1.standard_monomials g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      eva_108 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have h_loc_16233 : (M' a).toFixedPairDecomposition.CoprimeTripleSequence :=
      (algebraic_coordinates_of_basis.cells.finset_integral_spec K g (M' a).toFixedPairDecomposition hg hVc).2.1 hsK.ne_zero hN hne'
    have h_loc_24408 : M.toFixedPairDecomposition.CoprimeTripleSequence := (algebraic_coordinates_of_basis.cells.finset_integral_spec K g (M' a).toFixedPairDecomposition hg hVc).2.2.1 M.toFixedPairDecomposition
      _ _ (arithmetic_finiteness_principle_holds.ordered_family_iso_symm algebraic_coordinates_of_basis.cells M.toFixedPairDecomposition (M' a).toFixedPairDecomposition Φ h_loc_16911) h_loc_16233
    let ι := algebraMap K (AlgebraicClosure K)
    have h_loc_17635 : (M.map ι).toFixedPairDecomposition.CoprimeTripleSequence :=
      (algebraic_coordinates_of_basis.cells.finset_integral_spec K g M.toFixedPairDecomposition hg formHeight_1.1.1).2.2.2 _ ι h_loc_24408
    have h_loc_23077 := arithmetic_finiteness_principle_holds.is_form_map algebraic_coordinates_of_basis finite_ring_data hg hsK M formHeight_1 ι
    have hnot := (algebraic_coordinates_of_basis.cells.finset_integral_spec _ g (M.map ι).toFixedPairDecomposition hg h_loc_23077.1.1).1 h_loc_17635
    have h_loc_11985 : (M.map ι).card_mul_error_le = cell Q.base := by
      rw [h_loc_3740.cells.1]
      exact h_loc_23077.1.2.2.2
    have hdisc := h_loc_3740.discr (AlgebraicClosure K) (M.map ι) Q.base
      (arithmetic_finiteness_principle_holds.is_unit_small g) h_loc_23077.2 h_loc_23077.1.2.2.1 h_loc_11985
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).eval2_pderiv_sum_smul_map ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [arithmetic_finiteness_principle_holds.coordinate_factor_map, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [arithmetic_finiteness_principle_holds.witt_lift_map_id] at hic
    exact hnot hic.1

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
