import P.InseparableResidueComparison_M45289
import P.FgAdjoinAndIsTranscendenceBasis_M44991
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open MvPolynomial

theorem ideal_bound_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_arithmetic_condition_31 := by
  classical
  intro _ e N d K _ _ B vector_submodule_of_matrix
  obtain ⟨T, t1, t2⟩ := e.number_field_finset_hypothesis K B vector_submodule_of_matrix
  obtain ⟨S, s1, s2⟩ := PolynomialCoefficients_7.count_1 N d T (t2 0 (Height.logHeight₁_zero.le.trans (zero_le_one.trans vector_submodule_of_matrix)))
  refine ⟨(S.image exists_nsmul_mem_lattice_span).filter fun J => ∃ G : Set (is_polynomial_map N K), (∀ f, f ∈ J ↔ IsSaturated_1 (Ideal.span G) f) ∧
    ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B, ?_, fun J => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨G, g1, g2⟩ =>
      Finset.mem_image.2 ⟨_, s2 G fun f m => ⟨(g2 f m).1, fun α => t2 _ ((g2 f m).2 α)⟩, Ideal.ext fun f => (g1 f).symm⟩)⟩
  refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans s1))).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end ProjectiveVarieties_1.E
