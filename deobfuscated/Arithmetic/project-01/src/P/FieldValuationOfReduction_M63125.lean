import P.ReductionAndAtlasHypotheses_M18148
import P.ValuationComparisonOfLinearForms_M06793
import P.ValuationComparisonOfLinearForms_M56597
import P.Valuation_Integral_M37434

set_option autoImplicit false
namespace ProjectiveVarieties_1
open SmoothHypersurfaces_1 FieldBasisMatrices number_field_dedekind_domain_condition_1
theorem field_valuation_of_reduction_1 : ReductionAndAtlasHypotheses → valuation_extension_condition_100 := by
  intro o k K _ _ _ _ p m τ π h_loc_21154
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨I₀, h₀⟩ := Function.ne_iff.1 h_loc_21154
  obtain ⟨J, _, σ, r, hy, n0⟩ := conj (K := K) π h₀
  choose y hy using hy
  obtain ⟨j₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  refine ⟨(r + 1) * m, fun I => y fun ν s => I (finProdFinEquiv (ν, s)), fun z => n0 ?_, fun O Z h => ?_⟩
  · have := congrArg (algebraMap K (AlgebraicClosure K)) (congrFun z fun x => I₀ (finProdFinEquiv.symm x).2)
    rw [hy, Pi.zero_apply, map_zero] at this
    simpa only [Equiv.symm_apply_apply, Fin.prod_const] using this
  obtain ⟨h_loc_21430, e₀⟩ := analytic_slice_decomposition.ext (L := AlgebraicClosure K) O
  have c : ∀ j, (h_loc_21430.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun j => by
    rw [← e₀]
    ext x
    show σ j (algebraMap K _ x) ∈ h_loc_21430 ↔ algebraMap K _ x ∈ h_loc_21430
    rw [AlgHom.commutes]
  choose q z d M M' hz hd hD inv hs using fun j => h _ (c j)
  obtain ⟨n, e, t, h1, h2⟩ := FieldBasisMatrices.valuation_comparison_of_linear_forms j₀ O _ q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) d M M'
    (fun j x hx => ValuationSubring.mem_comap.1 ((c j).ge hx)) inv hd (fun D j b => by
      obtain ⟨D', e⟩ := ((o.smooth_hypersurface_condition_1 k (AlgebraicClosure K)).2.2 K).1 D
      simpa only [eval_eq_quadratic_remainder, e, div_one, map_div₀] using hD j D' b) (exists_integer_basis_of_coeff_bound O _)
  choose w hw weighted_idempotent_presentation using h2
  have key : ∀ j i (I : Fin m → Fin n), algebraMap K _ (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun s a => algebraMap K _ (t a (I s))) ∈
      h_loc_21430.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K) := fun j i I => by
    simp only [weighted_idempotent_presentation j, sum_bilinear_columns_mul_transpose]
    rw [sum_product_linear_combinations π (fun s => w j (I s)) (M' j), Finset.mul_sum]
    exact sum_mem fun B _ => mul_left_comm (G := AlgebraicClosure K) _ _ _ ▸ mul_mem (prod_mem fun s _ => hw j _ _) (hs j i B)
  refine ⟨n, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), fun i I => ?_⟩
  have v : algebraMap K (AlgebraicClosure K) (tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose (fun I => y fun ν s => I (finProdFinEquiv (ν, s))) fun s a => t a (I s)) =
      ∑ j, σ j (algebraMap K _ (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose (fun I => ∏ ν, π fun s => I (finProdFinEquiv (ν, s))) fun s a => algebraMap K _ (t a (I s))) := by
    simp only [sum_bilinear_columns_mul_transpose, map_mul, map_sum, hy, ← map_prod (algebraMap K (AlgebraicClosure K)), AlgHom.commutes, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← e₀, ValuationSubring.mem_comap, v]
  refine sum_mem fun j _ => (ValuationSubring.mem_comap (f := (σ j : AlgebraicClosure K →+* AlgebraicClosure K))).1 ?_
  rw [sum_bilinear_columns_mul_transpose, sum_product_eq_product_sum_blocks π fun s a => algebraMap K _ (t a (I s)), Fin.prod_univ_succ, ← mul_assoc]
  refine mul_mem (key j i _) (prod_mem fun ν _ => ?_)
  have := key j 0 fun s => I (finProdFinEquiv (ν.succ, s))
  rwa [show tendsto_of_flat_valuation_transfer τ 0 = 1 from rfl, map_one, one_mul] at this
end ProjectiveVarieties_1
