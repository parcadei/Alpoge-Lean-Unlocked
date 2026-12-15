import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.AbelianVariety_M83666
import P.ComputableNatMul_M19748

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open NumberField in
def subgroup_bound_condition (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (σ : K →+* ℂ) (U : _)
    (t : Fin (faltings_bound A) → _) (u : _ →+ integral_realization_type A σ),
    Module.finrank ℚ K ≤ b → faltings_bound A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition A w) →
      SurjectiveSectionParametrization (U := U) t u → P u.ker

end NumberFieldEmbeddings_1
