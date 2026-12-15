import P.FgOfAdjoinRatiosEqTop_M07768
import P.IsTranscendenceBasisSumElim_M25974

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.FieldCase_1 ProjectiveVarieties_1.GeneralTypeCase_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.G

theorem ideal_condition_of_valued_frame : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_valuation_condition_31 := by
  intro o opposite_eigenvalues_mul_eq_one N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x admissible_weight_valuation_bound_1 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, weierstrass_invariants_and_torsion_mem, ge⟩, cont_diff_at_smul_fderiv_apply⟩ := h.2.2 R x admissible_weight_valuation_bound_1
  have fg := polynomial_differential_condition_18.fg_of_adjoin_ratios_eq_top admissible_weight_valuation_bound_1.2
  have f := special_linear_polynomial_derivative_bound.exists_valuation_comparison_family fg tb du
  have exists_invariant_of_bounded_degree : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ Local_1 K x ⊤ := fun x0 a => by
    obtain ⟨B, e, mollify_support_and_fderiv, -, k⟩ := opposite_eigenvalues_mul_eq_one N K R x ⊤ x0 exists_invariant_of_bounded_degree
    rw [← e]
    exact ValuationRestriction_10.all admissible_weight_valuation_bound_1.2 B (fun a m => (mollify_support_and_fderiv a m).2) (fun l analytic_at_of_local_condition => (k l analytic_at_of_local_condition).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ exists_invariant_of_bounded_degree
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (ValuationRestriction_10.eval_ne_zero_iff_eventually admissible_weight_valuation_bound_1.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := opposite_eigenvalues_mul_eq_one r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) exists_invariant_of_bounded_degree
  have x0 : x ≠ 0 := special_linear_polynomial_derivative_bound.eval_ne_zero_iff_eventually (K := K) (O := ⊤) (a := 1) (by rw [cont_diff_at_smul_fderiv_apply ⊤ exists_invariant_of_bounded_degree, ← e]; exact B.one_mem)
  obtain ⟨z', h_loc_25147, hz⟩ := ValuationRestriction_10.is_transcendence_basis_sum_elim tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [cont_diff_at_smul_fderiv_apply ⊤ exists_invariant_of_bounded_degree, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.exists_homogeneous_of_bounded_polynomial K R fg (Fin n) z' h_loc_25147
  obtain ⟨eventually_eq_of_equal_invariants, e'⟩ := q z D f
  have h_loc_7769 : ∀ j, GT.Regular_1 D' m (ψ j / eval_complexity_bound D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := weierstrass_invariants_and_torsion_mem j O a b
    exact ⟨c, u, ValuationRestriction_10.homogeneous_relations_change_basis eventually_eq_of_equal_invariants (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / eval_complexity_bound D z' ^ m, h_loc_25147, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ eventually_eq_of_equal_invariants), h_loc_7769 i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / eval_complexity_bound D z' ^ m * z' a = ψ j / eval_complexity_bound D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact h_loc_7769 j

end ProjectiveVarieties_1.G
