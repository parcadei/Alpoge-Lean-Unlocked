import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace valuation_independence_bound_holds

theorem witt_lift_map_id {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk card_mul_error_le f =>
    simp only [FixedPairDecomposition.map, FixedPairDecomposition.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem map_tensor_retraction {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : FixedPairDecomposition R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).exists_embedding_tensor_retraction co = ρ ∘ C.exists_embedding_tensor_retraction co :=
  rfl

theorem is_form_map (cells : CoreHypotheses) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : FixedPairDecomposition K g) (hC : C.IsForm_1 S₀) (ρ : K →+* R') : (C.map ρ).IsForm_1 S₀ := by
  have hm := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem is_unit_small {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem ordered_family_iso_symm (cells : CoreHypotheses) {K : Type} [Field K] {g : ℕ} (C D : FixedPairDecomposition K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.OrderedFamilyIso D 1 Φ) : D.OrderedFamilyIso C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end valuation_independence_bound_holds

theorem valuation_independence_bound_holds : valuation_independence_bound_2 := by
  intro cells h_arg_11890 g S₀ Q co cell hg h_loc_3740 K _ _ r C C' formHeight_1 hP h_loc_7240
  have hsK : IsUnit (small g : K) := valuation_independence_bound_holds.is_unit_small g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← valuation_independence_bound_holds.map_tensor_retraction] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (h_loc_3740.filtered_piece_le_homogeneous_image L' (C.map ρ) (valuation_independence_bound_holds.is_form_map cells C formHeight_1 ρ) z).1 hz
    obtain ⟨a, ha⟩ := h_loc_7240.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := h_loc_7240.1 a
    have weight_difference_bound : (C' a).card_mul_error_le = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).exists_embedding_tensor_retraction co), ?_, ?_⟩
    · refine (h_loc_3740.filtered_piece_le_homogeneous_image K C formHeight_1 _).2 ⟨b', C' a, ?_, rfl⟩
      show C.pair_decomposition_compatible_1 (cell z.1) b' (C' a)
      rw [← weight_difference_bound]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).exists_embedding_tensor_retraction co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK formHeight_1.1 formHeight_1.2.1).2.1
    obtain ⟨a, -⟩ := h_loc_7240.2 K (RingHom.id K) C.card_mul_error_le b D (by rw [valuation_independence_bound_holds.witt_lift_map_id]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (h_loc_3740.filtered_piece_le_homogeneous_image K C formHeight_1 z).1 hz
      obtain ⟨a, ha⟩ := h_loc_7240.2 K (RingHom.id K) (cell z.1) b D (by rw [valuation_independence_bound_holds.witt_lift_map_id]; exact hS)
      exact ⟨a, by rw [← hD, ha, valuation_independence_bound_holds.witt_lift_map_id]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h_loc_7240.1 a
      have hcell : bounded_triple g (C' a).card_mul_error_le := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).card_mul_error_le ∈ Set.range cell := by
        rw [h_loc_3740.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).exists_embedding_tensor_retraction co), (h_loc_3740.filtered_piece_le_homogeneous_image K C formHeight_1 _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.pair_decomposition_compatible_1 (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra eva_108
    push Not at eva_108
    obtain ⟨b, hSt, hN, -⟩ := h_loc_7240.1 a
    obtain ⟨-, hV', -, Φ, h_loc_16911, -⟩ := hSt
    have h_loc_16233 : (C' a).CoprimeTripleSequence := (cells.finset_integral_spec K g (C' a) hg hV').2.1 hsK.ne_zero hN eva_108
    have h_loc_24408 : C.CoprimeTripleSequence := (cells.finset_integral_spec K g (C' a) hg hV').2.2.1 C _ _
      (valuation_independence_bound_holds.ordered_family_iso_symm cells C (C' a) Φ h_loc_16911) h_loc_16233
    let ι := algebraMap K (AlgebraicClosure K)
    have h_loc_17635 : (C.map ι).CoprimeTripleSequence := (cells.finset_integral_spec K g C hg formHeight_1.1).2.2.2 _ ι h_loc_24408
    have h_loc_23077 := valuation_independence_bound_holds.is_form_map cells C formHeight_1 ι
    have hnot := (cells.finset_integral_spec _ g (C.map ι) hg h_loc_23077.1).1 h_loc_17635
    have h_loc_11985 : (C.map ι).card_mul_error_le = cell Q.base := by
      rw [h_loc_3740.cells.1]
      exact h_loc_23077.2.2.2
    have hdisc := h_loc_3740.discr (AlgebraicClosure K) (C.map ι) Q.base
      (valuation_independence_bound_holds.is_unit_small g) h_loc_23077.1 h_loc_23077.2.2.1 h_loc_11985
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.exists_embedding_tensor_retraction co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [valuation_independence_bound_holds.witt_lift_map_id] at hic
    exact hnot hic

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
