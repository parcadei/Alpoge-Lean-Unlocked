import P.ModelLiftingPrinciples_M31198

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuedMvPolynomial
open OppositeUnipotentFactorization

theorem laurent_condition_of_unit_multiplier {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : has_unit_multiplier 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : laurent_series_condition j y) : laurent_series_condition j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem matrix_local_bound_map {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : matrix_local_bound a b y z F) : matrix_local_bound a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem gap_basis_discriminant_estimate (cells : CoreHypotheses) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : FixedPairDecomposition L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.theta_value_entry_nonvanishing) (hN : D'.RelatedMatrixImages)
    (hdisc : ∀ p ∈ standard_monomials g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have block_diagonal_adjoint := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : filtered_submodule_condition g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, block_diagonal_adjoint.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      laurent_coeff_condition (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w h_le_4465
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(block_diagonal_adjoint.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ standard_monomials g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast h_le_4465⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.specializes_to_endomorphism_polynomial.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem ordered_family_tail_bound (cells : CoreHypotheses) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : FixedPairDecomposition O g)
    (D' : FixedPairDecomposition L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.theta_value_entry_nonvanishing) (hiso : (D.map O.subtype).OrderedFamilyIso D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    laurent_series_condition j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      laurent_series_condition j (Φ.symm (D'.f j)) := by
  have hmono := (cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : has_unit_multiplier 1 Φ.symm := by
    have := (((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, laurent_condition_of_unit_multiplier hsymm hmono⟩
  have h_loc_11548 := hmem
  rw [← hiso.2] at h_loc_11548
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp h_loc_11548
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem exists_integral_polynomial_relation (cells : CoreHypotheses) {L : Type} [Field L] {g : ℕ} (D' : FixedPairDecomposition L g) (hg : 0 < g)
    (hD' : D'.theta_value_entry_nonvanishing) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, matrix_local_bound j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      matrix_local_bound j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have block_diagonal_adjoint := cells.specializes_to_endomorphism_polynomial.core_identity_2 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.specializes_to_endomorphism_polynomial.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (block_diagonal_adjoint.2.1 j hj) (block_diagonal_adjoint.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, matrix_local_bound_map Ψ hF⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuedMvPolynomial
