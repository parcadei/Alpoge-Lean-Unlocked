module
public import P.AevalSmulOfIsHomogeneous_M92958

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem induced_index_condition {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : induced_index_set (S := S) Λ j = ∅) : ((one_le_valuation_of_integral_ratios S r).symm j).2 = none ∧ Λ ((one_le_valuation_of_integral_ratios S r).symm j).1 = ∅ := by
  constructor
  · by_contra eva_108
    have : j ∈ induced_index_set (S := S) Λ j := by simp [induced_index_set, eva_108]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : one_le_valuation_of_integral_ratios S r (l, ((one_le_valuation_of_integral_ratios S r).symm j).2) ∈ induced_index_set (S := S) Λ j := by simp [induced_index_set, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem extended_system_value (ω : HomogeneousCoefficientSystem ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (one_le_valuation_of_integral_ratios S r (o, none)) = 1) (D : L → L) :
    (transport_coefficient_system S ω).value_1 (sum_index_equiv_1 S ω.g (.inl a)) (one_le_valuation_of_integral_ratios S r (o, none)) x D =
      ω.value_1 a o (fun l => x (one_le_valuation_of_integral_ratios S r (l, none))) D := by
  simp only [HomogeneousCoefficientSystem.value_1, transport_coefficient_system, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (one_le_valuation_of_integral_ratios S r)]
  simp only [Equiv.symm_apply_apply, column_relation_polynomial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem normalized_coefficient_value (ω : HomogeneousCoefficientSystem ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (one_le_valuation_of_integral_ratios S r (o, none)) = 1) (D : Derivation k L L) :
    (transport_coefficient_system S ω).value_1 (sum_index_equiv_1 S ω.g (.inr (s, j))) (one_le_valuation_of_integral_ratios S r (o, none)) x D =
      x (one_le_valuation_of_integral_ratios S r (o, den s j)) * D (x (one_le_valuation_of_integral_ratios S r (o, exists_exponential_counting_parameters s j))) := by
  simp only [HomogeneousCoefficientSystem.value_1, transport_coefficient_system, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (one_le_valuation_of_integral_ratios S r)]
  simp only [Equiv.symm_apply_apply]
  have eva_108 : ((o, none) : Fin (r + 1) × column_condition S) ≠ (o, exists_exponential_counting_parameters s j) := by simp [exists_exponential_counting_parameters]
  rw [Fintype.sum_eq_add (o, none) (o, exists_exponential_counting_parameters s j) eva_108]
  · have h1 : (exists_exponential_counting_parameters s j : column_condition S) ≠ none := by simp [exists_exponential_counting_parameters]
    simp [column_constraint_polynomial, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [column_constraint_polynomial, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem chart_cross_product_identity {o : Fin (r + 1)} (ho : x (one_le_valuation_of_integral_ratios S r (o, none)) = 1) (l : Fin (r + 1)) (κ : column_condition S) :
    x (one_le_valuation_of_integral_ratios S r (l, κ)) = x (one_le_valuation_of_integral_ratios S r (l, none)) * x (one_le_valuation_of_integral_ratios S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem auxiliary_coordinate_add (l : Fin (r + 1)) (s : S) :
    x (one_le_valuation_of_integral_ratios S r (l, some (s, 0))) * x (one_le_valuation_of_integral_ratios S r (l, some (s, 1))) = x (one_le_valuation_of_integral_ratios S r (l, none)) ^ 2 ∧
    x (one_le_valuation_of_integral_ratios S r (l, some (s, 2))) + x (one_le_valuation_of_integral_ratios S r (l, some (s, 0))) = x (one_le_valuation_of_integral_ratios S r (l, none)) ∧
    x (one_le_valuation_of_integral_ratios S r (l, some (s, 2))) * x (one_le_valuation_of_integral_ratios S r (l, some (s, 3))) = x (one_le_valuation_of_integral_ratios S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, rational_shadow_estimate, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
