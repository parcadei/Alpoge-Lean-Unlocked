import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Function

namespace FiniteIndexExtension

section Extend
variable {A : MaskedCoefficientBounds} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem sum_extend_mul {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem inner_product_reindex {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    sum_100 σ' n κ (Prod.map f id p) (Prod.map f id q) = sum_100 σ n κ p q := by
  simp only [sum_100, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem sum_product_weights (S : SubobjectIntervalQuotient A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    map_111 S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, sum_100 σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold map_111
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_mul hF w _

theorem derivation_estimate_extend_zero (S : SubobjectIntervalQuotient A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S (Function.extend (Prod.map f id) w 0) 0 = g_of_lefschetz_and_symmetric_operators S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [g_of_lefschetz_and_symmetric_operators, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [sum_product_weights S hf]
  unfold map_111
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_extend_mul hF w fun y => sum_100 σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (sum_100 σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_product_reindex hf]
  ring

end Extend

section rational_matrix_bound_3
variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine_height_eq_sum (K : BlockMatrixModel A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affineHeight_1 z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold BlockMatrixModel.affineHeight_1 number_field_zeta_condition.paired_integrals_eq_diagonal
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem parameter_product_le {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (h_loc_8439 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.parameter_nonneg_4
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.exists_integral_lift_of_integer.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.re_quadratic_form_pos.le
  exact mul_le_mul h1 hz h_loc_8439 (mul_nonneg hK.re_quadratic_form_pos.le (by positivity))

theorem integral_mul_shift_bound {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.ScaleSeparationBounds_1) (R : ScaledRoundingBounds K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (p : NormalizedWeightCoordinates dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * hom_100 K dep (exists_valuation_adapted_coordinates K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id p) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.parameter_nonneg_4
  have blo_104 := hK.scale_j_pos.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg blo_104 (hK.prime_pow_pos 12).le
  have h_le_2297 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left blo_104 (hK.prime_pow_pos 12) (hK.base_pow_mono (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left blo_104 (hK.prime_pow_pos 13) (hK.base_pow_mono (by norm_num))
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith
  have h_le_8655 : 0 ≤ ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id p) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (exists_polynomial_circuit_coefficients K dep τ y).2
    unfold sum_100
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have h_ne_zero_699 : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.nat_cast_le_q
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, b)) ≤
      ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, b), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ
            (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, b), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc h_ne_zero_699
      _ = _ := by ring
  cases b with
  | true =>
    have h_loc_16777 : hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, true)) = K.prime_parameter_2 := rfl
    rw [h_loc_16777]
    have hz : K.prime_parameter_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.bounded_complexity_polynomial_locus.2.2.1
      have := hK.bounded_complexity_polynomial_locus.2.1
      linarith
    have := parameter_product_le hK hm0 hm (zero_le_one.trans hK.bounded_complexity_polynomial_locus.1) hz
    have := mul_nonneg h_ne_zero_134 h_le_8655
    linarith
  | false =>
    have h_loc_5812 := R.generators_mem_ker_of_span_eq (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    have log_height_le_of_size_bound : hom_100 K dep (exists_valuation_adapted_coordinates K dep τ (β, false)) = K.relation_scale + (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * K.L :=
      R.vanishing_order_eq_affine β _ h_loc_5812.2.1
    rw [log_height_le_of_size_bound]
    set r : ℝ := (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_loc_5629 : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, false), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => sum_100 (FiniteRelationWitnesses K dep) n K.S.κ
        (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, false), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (exists_polynomial_circuit_coefficients K dep τ y).2
          unfold sum_100
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (exists_valuation_adapted_coordinates K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.endpoint_eq_weighted_monomial, sum_100, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, weighted_monomial_index, hj, hr]
      push_cast
      ring
    have h_loc_1200 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, false), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) :=
      mul_le_mul hℓ h_loc_5629 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_ne_zero_134
    have h_loc_8439 : 0 ≤ K.relation_scale + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.bounded_complexity_polynomial_locus.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.bounded_complexity_polynomial_locus.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.bounded_complexity_polynomial_locus.1
      have := mul_nonneg hr0 (div_nonneg blo_104 (hK.prime_pow_pos 60).le)
      linarith
    have hz : K.relation_scale + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.bounded_complexity_polynomial_locus.2.2.2.2.1
      have rea_104 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast h_loc_5812.2.1
        have := hK.one_le_relation_prime_pow 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right rea_104 (div_nonneg blo_104 (hK.prime_pow_pos 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.pow_mul_div_pow K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.scaled_div_pow_le blo_104 (by norm_num)
      linarith
    have hc := parameter_product_le hK hm0 hm h_loc_8439 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.relation_scale + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.relation_scale + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end rational_matrix_bound_3

end FiniteIndexExtension

open FiniteIndexExtension in
theorem core_boundedness_holds : core_boundedness := by
  intro _ h_loc_21359 h_loc_23403 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := h_loc_21359 K dep τ hK hS
  have hG := (h_loc_23403 K dep τ hK hS).bounded_weight_comparison_1 N s t hst
  have hF : Injective (Prod.map (exists_valuation_adapted_coordinates K dep τ) (id : Fin n → Fin n)) := R.zero_one_two_injective.prodMap injective_id
  refine ⟨Function.extend (Prod.map (exists_valuation_adapted_coordinates K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [derivation_estimate_extend_zero K.S R.zero_one_two_injective]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.re_quadratic_form_pos hK.eventually_lambda_pos
    nlinarith
  · rw [sum_product_weights K.S R.zero_one_two_injective]
    have hκ := K.S.parameter_nonneg_4
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.re_quadratic_form_pos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.scale_j_pos.le (hK.prime_pow_pos 12).le))
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affineHeight_1 (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) (G.wt dep s t) =
        ∑ p : NormalizedWeightCoordinates dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * hom_100 K dep (exists_valuation_adapted_coordinates K dep τ p.1))) := by
      rw [affine_height_eq_sum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : NormalizedWeightCoordinates dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id p) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) =
        ∑ p : NormalizedWeightCoordinates dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id p) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (integral_mul_shift_bound hK R hℓ s t p) lie_103
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : NormalizedWeightCoordinates dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.eval_append_rename_right 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : NormalizedWeightCoordinates dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg lie_103 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.eval_append_rename_right 10 * K.lam * K.J) := by
            rw [hK.pow_mul_div_pow K.J (a := 2) (i := 10) (j := 12) rfl, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
            ring
    rw [mul_sub, h1, h2]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
