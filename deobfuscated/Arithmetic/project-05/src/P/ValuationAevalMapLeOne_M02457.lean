module
public import P.IntermediateFieldCondition_M54019
public import P.SpecializationComparison_M44924
public import P.ExistsLipschitzRemainder_M18779
public import P.RightEqOneOfMulEqOne_M07964

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
open scoped WithZero

namespace derivation_vanishes

theorem valuation_aeval_map_le_one {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end derivation_vanishes

theorem derivation_vanishes_holds : derivation_vanishes := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact IntegralExtensions_2.derivation_zero_of_algebraic_3 (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, hle_121, hws, hres, hD, hc, h_loc_1476⟩ :=
    derivation_vanishes.exists_valuation_uniformizer_derivation hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_mem_1405, h_arg_14049, h_mem_15⟩ := derivation_vanishes.derivation_bound_of_algebraic_residue w hπ hle_121 hres hD hc h_loc_1476
  have h_loc_23993 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hle_121 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_loc_23993 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have analytic_polynomial_condition_of_special_linear : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior_1 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using analytic_polynomial_condition_of_special_linear)).mpr (hb l)
  let h_loc_4078 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have com_102 : ∀ a, w (ω.value_1 a o ξ h_loc_4078) ≤ 1 := fun a => by
    rw [HomogeneousCoefficientSystem.value_eq_affine_derivative_sum hρ ho analytic_polynomial_condition_of_special_linear a h_loc_4078]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (derivation_vanishes.valuation_aeval_map_le_one w hk _ hx _) ?_
    split_ifs with hl
    · exact h_arg_14049 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b analytic_polynomial_condition_of_special_linear l hl) analytic_polynomial_condition_of_special_linear)
    · exact h_mem_1405 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_loc_23993 _) (com_102 a)
  exact (h_mem_15 s hws).not_ge hle

end Corollaries_1.LogCotangent_1
