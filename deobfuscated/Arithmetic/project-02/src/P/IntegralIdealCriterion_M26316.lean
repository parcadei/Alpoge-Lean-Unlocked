import P.CoreHypotheses_M83913
import P.ExistsLiftOfPrimeOverZero_M63542
import P.FiniteQuotientAndFinrank_M67436
import P.BasisEqOutsideExceptionalSet_M66558
import P.ExistsSeparatingLinearForms_M05359

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open DifferentialIntegration.geometrically_integrally_closed.DedekindDomain_3 DifferentialIntegration.geometrically_integrally_closed.IdealSubmodule DifferentialIntegration.geometrically_integrally_closed.IndependentGenerators
open DifferentialIntegration.geometrically_integrally_closed.MvPolynomialExpansion

theorem integral_ideal_criterion : normalized_basis_condition := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : FixedPairDecomposition L g), C.theta_value_entry_nonvanishing → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (ternary_relation_specialization s.polynomial_linear_independence C hC x hx).1
  have automorphy_function_size : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : FixedPairDecomposition L g), C.theta_value_entry_nonvanishing →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := noetherian_of_normalized_gap_basis s.core_identity_2 C hC
    exact exists_kernel_generator_mod_ideal (hfin L C hC) (not_is_field_of_normalized_gap_basis s.polynomial_linear_independence C hC)
  refine ⟨fun L _ _ C hC => ⟨automorphy_function_size L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := noetherian_of_normalized_gap_basis s.core_identity_2 C hC
    exact ker_not_le_sq (not_is_field_of_normalized_gap_basis s.polynomial_linear_independence C hC) χ
  · obtain ⟨h1, h2⟩ := ternary_relation_specialization s.polynomial_linear_independence C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact encard_zero_locus_le y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).theta_value_entry_nonvanishing := ((s.core_identity_2 R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := formally_smooth_map C hC ρ
    refine (automorphy_function_size L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := exists_kernel_element_of_prescribed_order s.core_identity_2 (C.map ρ) hC' χ
    refine exists_kernel_element_of_rank_bound χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := ternary_relation_specialization s.polynomial_linear_independence (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have ten_101 : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [ten_101, hxo, h3, Int.toNat_natCast]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
