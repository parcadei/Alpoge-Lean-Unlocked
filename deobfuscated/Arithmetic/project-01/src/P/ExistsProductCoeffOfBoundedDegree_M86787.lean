import P.AdditionFormulaDerivatives_M17120
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ArithmeticFunctionFamilies
open IntermediateField GT Set MvPolynomial
theorem exists_product_coeff_of_bounded_degree (exists_uniform_witnesses : UniformPoints_1.differential_valuation_polynomial_condition) : UniformPoints_1.admissible_local_sections := by
  rintro le ⟨G, cG, hG⟩ ⟨G', h_loc_16877, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := addition_formula_derivatives le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, is_term_grouped_coefficients cm, fun n w hw k K _ _ _ _ z D exists_iterate_stable_prime_subset gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l matrix_reduction_of_auxiliary_bounds ge top => ?_⟩,
    ⟨_, h_loc_16877.comp cc, fun k L _ _ _ _ _ σ N X ξ l matrix_reduction_of_auxiliary_bounds ge top W _ _ gt => scalar_tower_polynomial_comparison fun j => ?_⟩⟩
  · have g := exists_uniform_witnesses k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ exists_iterate_stable_prime_subset (m n) (hm n).1
      ((hm n).2 k K exists_iterate_stable_prime_subset (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, UniformPoints_1.IntegralFieldExtensions_3.derivation_frame_base_change (UniformBounds_1.mem_valuation_submodule_iff.1 p), UniformPoints_1.IntegralFieldExtensions_3.derivation_frame_base_change (UniformBounds_1.mem_valuation_submodule_iff.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (mat_100 (lc σ) matrix_reduction_of_auxiliary_bounds) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (mat_100 (lc σ) matrix_reduction_of_auxiliary_bounds) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end UniformPoints_1.ArithmeticFunctionFamilies
