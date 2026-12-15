import P.ExistsFieldModelOfSaturation_M73817
import P.ExistsValuationAdaptedCoordinates_M93685
import P.DifferentialCoverTransform_M55939

namespace ind_102

theorem saturated_implies_padic_span_condition (p : ℕ) [Fact p.Prime] (φ : FormalPointLift) (v : ℕ → PadicAlgCl p) :
    φ.IsSaturated_1 p v ↔ φ.PolynomialTraceRealization (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | exists_polynomial_lift_with_support l φ ih => exact ih _

theorem prime_computability_2 : computable_saturated_formal_point_codes := by
  classical
  obtain ⟨affine_relation_system_and, h1, h2⟩ := exists_computable_integral_projective_family
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : FormalPointLift), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (affine_relation_system_and (p, n)).PolynomialTraceRealization P O v) → φ.PolynomialTraceRealization P O fun _ => 0) ↔ φ.IsSaturated_1 p fun _ => 0 := by
    intro p _ φ
    rw [saturated_implies_padic_span_condition]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (padic_integral_projective_family p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := cusp_derivation_estimate ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, evr_100, blm_100⟩ := cusp_derivation_estimate (padic_integral_projective_family p)
    exact (a2 φ).2 ((trace_realization_zero_iff evr_100 a1 φ).1 ((blm_100 φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := val_166.computable_pred_prime_comp Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : FormalPointLift),
      φ.exists_bounded_projection_code = x.2 ∧ φ.IsSaturated_1 x.1 fun _ => 0 :=
    (FieldCoordinates.re_pred_and hp.to_re (re_polynomial_trace_realization h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (FieldCoordinates.re_pred_or hp.not.to_re (FieldCoordinates.re_pred_or (val_166.comp_pow_eq_pow_comp computable_projection_code_predicate Computable.snd).not.to_re
    (FieldCoordinates.re_pred_comp_computable re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := projection_code_injective (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end ind_102
