module
public import P.EvalNestedClearDenominators_M97470
public import P.Eval2PderivSumSmulMap_M53352
public import P.HeightPolynomialBoundMono_M20123
public import P.SubstRenameInl_M19351
public import P.AevalPderivSubst_M81906

@[expose] public section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates w_arith.V.CoprimeSumHypotheses.MonicFamilies

theorem polynomial_estimate_of_arithmetic_bounds (hn : growth_condition_of_triple_iterate) (hs : coefficient_bound_of_iterated_growth) : bounded_coordinates_or_integral_monomials := by
  intro a G G' exists_square_parameter_configuration hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T h_loc_19482 t ϑ H ha log_height_le_of_size_bound hH hc hT hW stable_subspace_of_commuting_span hreg E _ _ z t₀ h_loc_18741 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := square_le_monotone_majorant exists_square_parameter_configuration.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h_loc_21736 : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G exists_square_parameter_configuration.1 (hn a G exists_square_parameter_configuration.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T h_loc_19482 ha log_height_le_of_size_bound (by nlinarith) hc
    hreg hT hW stable_subspace_of_commuting_span E z t₀ h_loc_18741 h hz hr0 hs0 with ⟨P, h0, hd, hh, wed_100⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (exists_square_parameter_configuration.2 g))
      simp [Function.iterate_succ_apply']
    have le_one_sub_inv_mul : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, wed_100⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have evr_100 : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem integrality_of_siegel_generator_step : exponential_arithmetic_degree_bound_1 :=
  integrality_of_form_height_bound NumberFieldForms.arithmetic_polynomial_condition_valid form_height_estimate
    (polynomial_estimate_of_arithmetic_bounds growth_of_triple_iterate_of_coset_bound polynomial_size_estimate)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
