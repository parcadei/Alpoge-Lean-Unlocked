import P.ArithmeticFunctionFamily_M02216
import P.EvalWeightedHomogeneousScale_M03660

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.product_locus_dimension_bound_1
open SiegelGeometry

theorem cartier_of_monomial_formula (f : ThetaLevelHypotheses) : product_dimension_of_stabilizer_lift := fun eval_sum_elim_eq_algebra_map_mul g j M W K l1 exists_square_decomposition_of_quartic _ _ hW => by
  have m1 := f.siegel_finite_family g M _ l1.1
  have dot_product_singleton_words := f.siegel_finite_family _ M _ exists_square_decomposition_of_quartic.1
  have n1 := (f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ m1).1).2.2.2.2
  have power_growth_estimate_of_le_pow := (f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ dot_product_singleton_words).1).2.2.2
  have H : IrreducibleChartCriterion (exi_130 g) (number_field_evaluation_estimate M) (exi_130 (j * g)) (number_field_evaluation_estimate M) (F.matrix_domain_condition (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)))
      (F.dim (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M))) (F.matrix_domain_condition (exi_130 (j * g)) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)))
      (F.dim (exi_130 (j * g)) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M))) block_diagonal_adjoint fun c i => c ∘ Sum.map (height_estimate_of_quartic_duplication i) (height_estimate_of_quartic_duplication i) := by
    refine ⟨fun W K a b => ((f.binary_polynomial_1 _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.siegel_field _ _ _ _ _ dot_product_singleton_words).1, fun W W' a => (power_growth_estimate_of_le_pow.2 W a).2 W',
      fun τ h => ⟨((eval_sum_elim_eq_algebra_map_mul g j).1 τ h).1, ((eval_sum_elim_eq_algebra_map_mul g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, height_estimate_of_quartic_duplication,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.prime_specialization_of_uniformizer hW K
  exact ⟨p, h1, h2, h4.trans (power_growth_estimate_of_le_pow.1 _ _ h3)⟩

end PolynomialMatrix_4.U.product_locus_dimension_bound_1
