import P.IterateGrowthBounds_M33989
import P.ValuationPowDegreeLeOfTotalDegreeLe_M81897

set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldPresentation.W
open MvPolynomial IntermediateField Set
theorem mem_of_iterate_smul_relation (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformPoints_1.W.theta_locus_cardinality_criterion := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J blo_104 using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((blo_104 a).symm.trans ((congrArg x e).trans (blo_104 b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | UniformBounds_1.is_valuation_minimal k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (lie_102 fun O d => (derivation_of_leibniz_1 k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have reindex_sigma_of_admissible := exists_common_coordinate_indexing d u l
  have evr_100 : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := valuation_pow_degree_le_of_total_degree_le y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' reindex_sigma_of_admissible n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => evr_100 p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, entry_condition, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := exists_rescaled_parameter_bounds O d.1.1 entry_condition a0 e
    exact (evr_100 _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (diagonal_exponent_le_add_one d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨bounded_complexity_of_uniform_implication, -, -, up, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O y i d
    obtain ⟨-, D', f', c, valuation_specialization_of_integral_generator⟩ := ValuationBasis.exists_map_of_projective_relations exists_homogeneous_of_bounded_polynomial aev_100 exists_valuation_comparison_family (up π u) (by rwa [Function.update_self])
    have e := ValuationBasis.valuation_of_transcendence_basis f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (ValuationBasis.homogeneous_gradient_estimate (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ valuation_specialization_of_integral_generator a _ (hw b))
    have b := ValuationBasis.drop bounded_complexity_of_uniform_implication.2 (valuation_specialization_of_integral_generator i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans reindex_sigma_of_admissible) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end UniformPoints_1.ValuedFieldPresentation.W
