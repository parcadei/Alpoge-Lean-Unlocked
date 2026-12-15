import P.PairedCoordinateScalarExtension_M94490
import P.ExistsPolynomialOfFiniteSpan_M20396
import P.LaurentConditionOfNotMem_M10030

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

private theorem monic_eq_of_scalar_mul_eq {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem polynomial_differential_identity : intermediate_derivation_restriction := by
  intro cl admissible_polynomial_family_estimate fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf h_measurable_34 hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ h_measurable_34
  obtain ⟨e, he⟩ := paired_coordinate_scalar_extension h_measurable_34 hfm
  obtain ⟨G, hG⟩ := exists_polynomial_of_finite_span hk (fun a : Fin k => family_mem_ring C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := admissible_polynomial_family_estimate.1 g _ hV
  have hφ' : laurent_series_condition k φ'.1 := h₁ ▸ h_measurable_34.map ρ
  have hf' : laurent_series_condition (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), family_mem_ring _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨h_loc_21879, hD⟩, -⟩, h_loc_2973, h_loc_3952, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.projective_matrix_descent h
  obtain ⟨exists_weighted_homogeneous_monic_relation, c₁, -, dif_105⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_aeval_intermediate_field] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := h_loc_3952 D b hD hb
  obtain ⟨E, h_loc_3361, hE, hle_121⟩ := hL _ g φ' f' h hA hφ' hf' fun a => laurent_condition_of_not_mem cl hV (Nat.le_add_right _ _)
  have h_loc_12449 := eventually_fiber_card fl hA hk hφ' hf'
  have h_monic_49 := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h_le_1681 : E = χ.map ρ ^ 2 * D := monic_eq_of_scalar_mul_eq (c' := c₁ ^ 2 * c₂) hc' h_loc_3361 (h_monic_49.mul h_loc_21879) <|
    eq_of_cofinite_eval_eq <| h_loc_12449.mono fun T hT => by
      rw [eval_mul, eval_C, ← hle_121 T hT, h_loc_2973 b h M T hM, dif_105, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have h_le_2598 : D.natDegree = d := by
    rw [h_le_1681, h_monic_49.natDegree_mul h_loc_21879, (hχ.map ρ).natDegree_pow, exists_weighted_homogeneous_monic_relation] at hE
    omega
  have h_loc_9608 : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := eq_of_cofinite_eval_eq <| by
    filter_upwards [h_loc_12449, (E.finite_setOfPred_isRoot h_loc_3361.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [hle_121 T hT]; exact mul_ne_zero hc' hT'), hle_121 T hT, h_le_1681]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [monic_reconstruction_eq h_loc_21879 h_le_2598]
  · rw [monic_reconstruction_eq h_loc_21879 h_le_2598, map_divByMonic _ (hχ.pow _), h_loc_9608, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
