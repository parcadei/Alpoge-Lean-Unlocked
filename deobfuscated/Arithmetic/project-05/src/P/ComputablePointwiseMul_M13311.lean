module
public import P.IteratedComputableBound_M93280

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace computable_iterated_bound_of_computable

theorem computable_affine (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_pointwise_mul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end computable_iterated_bound_of_computable

open computable_iterated_bound_of_computable in
theorem computability_condition_holds_7 : computable_iterated_bound_of_computable := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computable_affine 5 4)
  have valuation_condition_of_analytic_hypotheses : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computable_pointwise_mul hk hk
  have h_le_8537 := computable_pointwise_mul valuation_condition_of_analytic_hypotheses valuation_condition_of_analytic_hypotheses
  have h := computable_pointwise_mul (computable_pointwise_mul (Computable.const 16) h_le_8537) (computable_affine 10 11)
  refine h.of_eq fun j => ?_
  simp only [iterated_computable_bound]
  ring

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
