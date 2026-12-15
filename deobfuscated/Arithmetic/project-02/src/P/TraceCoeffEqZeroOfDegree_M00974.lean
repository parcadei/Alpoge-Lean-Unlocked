import P.ProdDegreeAndTopCoeff_M38611
import P.ExistsLaurentBasisDualTangent_M67535
import P.EqOfCofiniteEvalEq_M35663

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem LaurentResidueBasis.trace_coeff_eq_zero_of_degree (hb : LaurentResidueBasis n b) (hφ : laurent_series_condition k φ) (hy : laurent_order_condition_2 m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.local_approximation_of_place_bounds (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).laurent_order_of_series

theorem LaurentResidueBasis.trace_coeff_eq_rank (hb : LaurentResidueBasis n b) (hφ : laurent_series_condition k φ) (hy : laurent_series_condition (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.coeff_sum_aeval_eq_coeff (q := N l) hφ hm.laurent_order_of_series).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem differential_trace_criterion : intermediate_derivation_condition := by
  intro _ _ k m hk
  obtain ⟨c, hc, dif_105⟩ := matrix_coeff_degree_condition k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := exists_laurent_basis_dual_tangent hA hk hφ hf
  choose N hN using fun a a' => hb.projective_matrix_descent fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_aeval_intermediate_field] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, laurent_series_condition (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := dif_105 (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.trace_coeff_eq_zero_of_degree hφ (hm a a').laurent_order_of_series (hN' a a') he)
    fun a a' e he => hn.trace_coeff_eq_rank hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, sum_100]
  congr 1
  ext a a'
  simpa using fiber_sum_eq_trace hk hT (hb.relation_pairing_ne_zero hk hT) (hN a a')

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
