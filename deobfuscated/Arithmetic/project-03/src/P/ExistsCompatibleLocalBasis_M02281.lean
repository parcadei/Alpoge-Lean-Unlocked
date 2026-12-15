module
public import P.MapFiberPolynomial_M67757

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalHeightFamily.exists_compatible_local_basis (hs : s.SeparatedBasisData) (V : LocalHeightFamily hT s d Ω) {U size_le_2 q computable_inv : V.dedekind_fiber}
    (hU : U * size_le_2 = 1) (hq : q * computable_inv = 1) :
    ∃ b : BranchCoordinateData s V.dedekind_fiber, b.U = U ∧ b.size_le_2 = size_le_2 ∧ b.q = q ∧ b.computable_inv = computable_inv ∧
      ∀ o, (V.C o).GaloisRestrictionWitness (V.f o) (b.map_abelian_variety_points (V.value_1 o)) := by
  classical
  obtain ⟨x, y, AffineLieMorphism, t, W, h_loc_9143, h_loc_1534, h_finite_79, hG, hπ, com_102, exc_101, h_le_6269, h_cont_42, h_loc_22740⟩ := V.exists_local_height_coordinates hs
  let b₀ : BranchCoordinateData s V.dedekind_fiber := ⟨x, y, AffineLieMorphism, U, size_le_2, q, computable_inv, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.branch_polynomial_identity_condition b₀ hG hπ h_loc_1534
  choose l hl using fun η => compatible_sections_subring.exists_auxiliary_section_polynomial (D η) (hD η)
  have key : ∀ η, b₀.exists_local_hypersurface_presentation (s.standard_chart η) ∣
      (Polynomial.C (Polynomial.C (b₀.exists_nonneg_error_bound η)) * b₀.auxiliary_bivariate_family η * Uc η) *
        (derivative (b₀.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (b₀.restrict_to_line η))) -
      Polynomial.C (Polynomial.C (b₀.exists_nonneg_error_bound η)) * b₀.auxiliary_bivariate_family η * Polynomial.C ((D η).comp (b₀.one_or_variable_of_coordinate η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.exists_nonneg_error_bound η)) * b₀.auxiliary_bivariate_family η)
      convert this using 1
      ring
  let b : BranchCoordinateData s V.dedekind_fiber := ⟨x, y, AffineLieMorphism, U, size_le_2, q, computable_inv,
    fun η => Polynomial.C (Polynomial.C (b₀.exists_nonneg_error_bound η)) * b₀.auxiliary_bivariate_family η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_loc_16015 : b.IsNormalizedClassScaling := ⟨h_loc_9143, h_loc_1534, h_finite_79, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨h_loc_16015.map (V.value_1 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, exc_101 o, fun c c' j => ?_⟩⟩⟩
  · exact (BranchCoordinateData.hypersurface_presentation_map _ _ c).trans (hG c o)
  · exact (PolynomialDegreeParameters.finite_family_polynomial_map _ _).trans (hπ o)
  · exact funext fun i => com_102 o i
  · have h := h_loc_22740 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.weight_basis, h_le_6269] at h
    rw [BranchCoordinateData.auxiliary_transform_map]
    exact h
  · have h := h_loc_22740 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.scaled_box_comparison.ne c' j l hl
    rw [s.σ.weight_eq_four, h_cont_42] at h
    rw [BranchCoordinateData.auxiliary_transform_map]
    exact h

end w_arith.scalar_extension_condition_1
