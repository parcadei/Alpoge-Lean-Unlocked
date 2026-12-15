import P.DifferentialExactness_M04239

namespace w_arith.IntermediateFieldIndependence_2

def finsupp_field_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  (t : Ω), TrivialPolynomialReduction L t → ∀ X : Frame Ω F, ∃ C : witt_homogeneous_certificate L F t, C.X = X

def valuation_mean_condition : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [IsCurveFunctionField Ω F] (t : Ω), TrivialPolynomialReduction L t → 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t),
    ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b.1 M ∧ S.valuative_submodule_condition ∧ S.LocalSiegelChart

def finite_support_field_condition : Prop := universal_witt_condition fun _ _ _ _ _ _ _ _ _ _ C => is_bounded_subspace (C.ν 1) (C.X.R 1 0) ∧
  weighted_subspace_height (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), weighted_subspace_height (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * weighted_subspace_height (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.differential_anticommutes_with_action

namespace Variants_1

def finsupp_linear_condition : Prop := local_section_principle fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.filtration_data_of_injective_cast → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.FilteredRationalSection 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.complex_differentiable_iff_antilinear_zero X 1 i q ≤ 1) ∧ M.cusp_norm_bounds X 1 q = y

def finsupp_field_condition_1 : Prop := universal_witt_condition fun _ _ _ _ _ _ _ _ _ _ C => is_bounded_subspace (C.ν 1) (C.X.R 1 0)

end Variants_1

end w_arith.IntermediateFieldIndependence_2
