import P.ExistsMonicPolynomialAndInterpolator_M96066
import P.BasisChangeDeterminantIdentity_M37026
import P.LaurentConditionOfNotMem_M10030

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem polynomial_matrix_differential_identity : intermediate_derivation_basis := by
  intro hC hG hF hD h_loc_12504 h_loc_17401 g k d hk
  obtain ⟨c₀, hc₀, h_loc_17401⟩ := h_loc_17401 k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := exists_monic_polynomial_and_interpolator h_loc_12504 hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), family_mem_ring _ _⟩
  obtain ⟨M, hM⟩ := hb.projective_matrix_descent e
  obtain ⟨N, hN⟩ := hb.projective_matrix_descent h'
  obtain ⟨N', hN'⟩ := hb.projective_matrix_descent fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', dif_105, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := h_loc_17401 _ g φ' f' e hA hu.1 hu.2.1 fun a => laurent_condition_of_not_mem hC hV' (Nat.le_add_right _ _)
  have ten_101 : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← map_laurent_series_eq, map_pow, map_laurent_series_eq, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) ten_101 hN'
  refine ⟨?_, fun h0 => power_basis_determinant_of_separable hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := basis_change_determinant_identity hF hD hA hk hu hb hM (hχ.map ρ) hD' dif_105 hg hT
    rw [← hc] at this
    linear_combination (I h).eval₂ ρ T ^ 2 * this
  · rw [hE, eval_mul, eval_map, h0, mul_zero]
  · have hP : ∀ i, (N'.updateRow i (N a)).det =
        Polynomial.C c' * (I (Function.update (fun i => f ^ (i : ℕ)) i (h a))).map ρ := fun i => by
      refine hI _ (Function.update (fun i => f' ^ (i : ℕ)) i (h' a)) _ (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals rcases eq_or_ne j i with rfl | hj
      · simpa using hh a
      · simpa [hj] using pow_mem hf _
      · simpa using hh' a
      · simpa only [Function.update_of_ne hj] using ten_101 j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (aeval_det_mul_eq_sum_update_row hN' (hN a))
    rw [map_sum_aeval_mul hx, map_mul, apply_aeval_eq_eval, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
