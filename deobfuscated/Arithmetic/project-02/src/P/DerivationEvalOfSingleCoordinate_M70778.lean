import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.PolynomialValuation_12

open Polynomial
open scoped NNReal

variable {E : Type} [Field E]

theorem derivation_eval_of_single_coordinate (D : Derivation ℤ E E) (p : E[X]) (x : E) :
    D (p.eval x) = (p.sum fun e a => D a * x ^ e) + (derivative p).eval x * D x := by
  rw [eval_eq_sum, derivative_eval, Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def,
    map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem mapped_product_eq_product {β : Valuation E ℝ≥0} {c : E} {ρ : ℝ} (hL : TaylorValuationEstimates β c ρ)
    (s : Multiset E[X]) :
    pow_dvd_of_mem_sup_span (hom_100 β) s.prod c ρ = (s.map fun p => pow_dvd_of_mem_sup_span (hom_100 β) p c ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hL.const 1
  | cons p s ih => rw [Multiset.prod_cons, hL.mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem pow_mul_multiset_prod_le {ι : Type} (κ : ℝ≥0) (f g : ι → ℝ≥0) (s : Multiset ι)
    (h : ∀ a ∈ s, κ * f a ≤ g a) : κ ^ Multiset.card s * (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    calc κ ^ Multiset.card s * κ * (f a * (s.map f).prod)
        = (κ * f a) * (κ ^ Multiset.card s * (s.map f).prod) := by ring
      _ ≤ g a * (s.map g).prod :=
        mul_le_mul' (h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

end PolynomialValuation_12

open PolynomialValuation_12 Polynomial
open scoped NNReal

theorem number_field_polynomial_bound_holds_2 : ideal_sheaf_locus_of_coefficient_condition := by
  intro hP E _ w D α R κ γ hR hα hD
  set g : E[X] := ((α ::ₘ R).map fun a => X - C a).prod with hg
  set M : ℝ≥0 := (R.map fun a => max (w α) (w a)).prod with hM
  have h_loc_174 : w α ≠ 0 := (Valuation.ne_zero_iff w).2 hα
  have hρ : (0 : ℝ) < w α := by positivity
  have hL := hP E w 0 (w α) hρ
  have hG : pow_dvd_of_mem_sup_span (hom_100 w) g 0 (w α) = ((w α * M : ℝ≥0) : ℝ) := by
    rw [hg, mapped_product_eq_product hL, Multiset.map_map, Multiset.map_cons, Multiset.prod_cons]
    simp only [Function.comp_apply, hL.lin, zero_sub, Valuation.map_neg, max_self, hM]
    push_cast
    rw [Multiset.map_map]
    rfl
  have hcoeff : ∀ e, w (g.coeff e) * w α ^ e ≤ w α * M := by
    intro e
    have := hL.coeff g e
    rw [taylor_zero, hG] at this
    exact_mod_cast this
  have has_deriv_at_radial_eval : (derivative g).eval α = (R.map fun a => α - a).prod := by
    rw [hg, Multiset.map_cons, Multiset.prod_cons, derivative_mul]
    simp [eval_multiset_prod, Multiset.map_map]
  have scaled_root_bound : g.eval α = 0 := by
    rw [hg, Multiset.map_cons, Multiset.prod_cons]
    simp
  have hsum : (derivative g).eval α * D α = -(g.sum fun e a => D a * α ^ e) := by
    have := derivation_eval_of_single_coordinate D g α
    rw [scaled_root_bound, map_zero] at this
    linear_combination -this
  have hS : γ * w (g.sum fun e a => D a * α ^ e) ≤ w α * M := by
    rcases eq_or_ne γ 0 with h0 | h0
    · simp [h0]
    rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 h0), Polynomial.sum_def]
    refine Valuation.map_sum_le w fun e _ => ?_
    rw [le_div_iff₀ (pos_iff_ne_zero.2 h0), map_mul, map_pow]
    calc w (D (g.coeff e)) * w α ^ e * γ = γ * w (D (g.coeff e)) * w α ^ e := by ring
      _ ≤ w (g.coeff e) * w α ^ e := by gcongr; exact hD e
      _ ≤ w α * M := hcoeff e
  have height_bound_prod : κ ^ Multiset.card R * M ≤ w ((derivative g).eval α) := by
    rw [has_deriv_at_radial_eval, map_multiset_prod, Multiset.map_map, hM]
    exact pow_mul_multiset_prod_le κ _ _ R hR
  have h_lt_1269 : 0 < M := by
    rw [hM, pos_iff_ne_zero]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h0
    exact h_loc_174 (le_antisymm (ha ▸ le_max_left _ _) zero_le)
  have com_102 : w ((derivative g).eval α) * w (D α) = w (g.sum fun e a => D a * α ^ e) := by
    rw [← map_mul, hsum, Valuation.map_neg]
  refine le_of_mul_le_mul_right ?_ h_lt_1269
  calc γ * κ ^ Multiset.card R * w (D α) * M
      = γ * (κ ^ Multiset.card R * M) * w (D α) := by ring
    _ ≤ γ * w ((derivative g).eval α) * w (D α) := by gcongr
    _ = γ * w (g.sum fun e a => D a * α ^ e) := by rw [mul_assoc, com_102]
    _ ≤ w α * M := hS

end w_arith.ValuedFieldExtensions_5.Val
