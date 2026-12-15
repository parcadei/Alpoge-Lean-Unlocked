import P.ModelLiftingPrinciples_M31198
import P.ExistsHomogeneousPowerCertificate_M86224
import P.ExistsIntegralPolynomialRelation_M86603
import P.MapLaurentSeriesEq_M82235
import P.LaurentAlgebraMapEqConstant_M53934
import P.LaurentFamilyValuationIntegrality_M32458

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open OppositeUnipotentFactorization

private lemma gap_basis_transfer_of_iso (cells : CoreHypotheses) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : FixedPairDecomposition O g)
    (D' : FixedPairDecomposition L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.theta_value_entry_nonvanishing) (hN : D'.RelatedMatrixImages) (hiso : (D.map O.subtype).OrderedFamilyIso D' 1 Φ)
    (hdisc : ∀ p ∈ standard_monomials g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ laurent_series_condition j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        matrix_local_bound j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have h_le_2929 : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (ValuedMvPolynomial.exists_integral_polynomial_relation cells D' hg hD' Ψ j h) else 0
  have h_loc_16033 : ∀ j (h : 2 * g ≤ j), matrix_local_bound j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      matrix_local_bound j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (ValuedMvPolynomial.exists_integral_polynomial_relation cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := ValuedMvPolynomial.ordered_family_tail_bound cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := h_loc_16033 j hj.1
    obtain ⟨h_ne_28, h_loc_6251⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_ne_28, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have eval2_smul_of_is_homogeneous := MvPolynomialValuation_1.laurent_series_coeff_comparison cells.specializes_to_endomorphism_polynomial.submodule_eq_2 cells.specializes_to_endomorphism_polynomial.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (ValuedMvPolynomial.ordered_family_tail_bound cells O D D' Φ hD' hiso j h_ne_28).1
      (ValuedMvPolynomial.ordered_family_tail_bound cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (ValuedMvPolynomial.gap_basis_discriminant_estimate cells O D' hg hs hD' hN hdisc j hj1)
      (ValuedMvPolynomial.gap_basis_discriminant_estimate cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => h_le_2929 j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => h_le_2929 (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, eval2_smul_of_is_homogeneous.1, eval2_smul_of_is_homogeneous.2⟩

theorem finite_condition_of_proper_reduction_1 : ring_hypothesis_1 := by
  intro cells valuation_restriction_2 pow_dvd_of_mem_sup_span L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := gap_basis_transfer_of_iso cells O D D' Φ hg hs hD' hN hiso hdisc
  have h_mem_1058 := ValuationFieldRestriction.laurent_family_integrality_of_core_hypotheses O D (fun j => Φ.symm (D'.f j)) F cells valuation_restriction_2 pow_dvd_of_mem_sup_span hg hs hD hY hF
  obtain ⟨Z, int_109, hrel⟩ := ThetaPolynomialValuation.archimedean_comparison_of_ratio_bound O cells D hD (fun j => Φ.symm (D'.f j)) hY h_mem_1058 F hF
  exact NatCastField.subalgebra_fiber_estimate _ (ThetaPolynomialValuation.residue_nat_cast_ne_zero O hs) Z int_109 hrel

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
