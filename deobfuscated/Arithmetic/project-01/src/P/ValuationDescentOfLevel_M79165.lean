import P.IntegralValuationPresentation_M93984
import P.ExistsColumnChoiceForDetProduct_M26259
import P.FgAdjoinAndIsTranscendenceBasis_M20665

set_option autoImplicit false
namespace ProjectiveVarieties_1.B
open multivariate_relation_bound_1
theorem valuation_descent_of_level : ArithmeticAtlasHypotheses → valuation_level_condition → valuation_descent := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s transformed_component spec_sup_to_inverse exists_valuation_comparison_family pow_mul_unit_identity lie_derivation_defects coordinate_row_pairing
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := exists_multiple_of_eigenvalue_mem _ E hE
  obtain ⟨φ₀⟩ := minimal_prime_eq_ker_aeval B spec_sup_to_inverse
  have := (Subalgebra.fg_iff_finiteType A).1 transformed_component
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.projective_module_condition ℚ K A transformed_component
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, arithmetic_parameter_bound_3, hF⟩ := algebraic_descent_of_valuation_tests (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.mem_range_of_mem_all_dvr _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.hypersurface_valuation_condition_4 Ω _ S T f) fun O l => by
    have valuation_specialization_of_integral_generator := fun b => (ValuativeIntegrality.exists_column_choice_for_det_product A (D b) (o.projective_integrality ℚ K A transformed_component _ (pow_mul_unit_identity b)) _ l.2).2
    refine (o.dvd_of_locally_bounded_ratio ℚ K fg σ z D exists_valuation_comparison_family _ ⟨l.1, (ValuativeIntegrality.exists_column_choice_for_det_product A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D u ∈ O.comap (algebraMap K Ω) := by
        rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => valuation_specialization_of_integral_generator (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s spec_sup_to_inverse d fun a => by
        obtain ⟨x, m, e⟩ := coordinate_row_pairing a
        rw [← e]
        exact ⟨l.fg_adjoin_and_is_transcendence_basis (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [lie_derivation_defects]
      exact valuation_specialization_of_integral_generator b x m
  obtain ⟨q, φ, -, rfl⟩ := arithmetic_parameter_bound_3.fin_param
  refine ⟨q, φ, fun c h O u => pow_mul_mem_of_span_mul_le (R := integralClosure A K) O (fun r => pow_mul_mem_of_span_mul_le (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end ProjectiveVarieties_1.B
