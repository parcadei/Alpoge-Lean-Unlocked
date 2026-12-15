import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

section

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

theorem sum_product_weights (S : SubobjectIntervalQuotient A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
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

theorem parameter_product_le {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (h_loc_8439 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.parameter_nonneg_4
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.exists_integral_lift_of_integer.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.re_quadratic_form_pos.le
  exact mul_le_mul h1 hz h_loc_8439 (mul_nonneg hK.re_quadratic_form_pos.le (by positivity))

theorem integral_mul_shift_bound {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.ScaleSeparationBounds_1)
    (R : ScaledRoundingBounds K dep τ) {ℓ : ℝ}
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
  have h_le_8655 : 0 ≤ ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id p) y *
      (exists_polynomial_circuit_coefficients K dep τ y : ℝ) := by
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
      ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, b), j)) y *
          (exists_polynomial_circuit_coefficients K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ
            (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, b), j)) y * (exists_polynomial_circuit_coefficients K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc h_ne_zero_699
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
        ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, false), j)) y *
            (exists_polynomial_circuit_coefficients K dep τ y : ℝ) := by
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
        ℓ * ∑ y, sum_100 (FiniteRelationWitnesses K dep) n K.S.κ (Prod.map (exists_valuation_adapted_coordinates K dep τ) id ((β, false), j)) y *
            (exists_polynomial_circuit_coefficients K dep τ y : ℝ) :=
      mul_le_mul hℓ h_loc_5629 (mul_nonneg (mul_nonneg hm0 hκ) hr0) h_ne_zero_134
    have h_loc_8439 : 0 ≤ K.relation_scale + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.bounded_complexity_polynomial_locus.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.bounded_complexity_polynomial_locus.2.2.2.2.2)
          (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.pow_mul_div_pow K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.scaled_div_pow_le blo_104 (by norm_num)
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
  have hF : Injective (Prod.map (exists_valuation_adapted_coordinates K dep τ) (id : Fin n → Fin n)) :=
      R.zero_one_two_injective.prodMap injective_id
  refine ⟨Function.extend (Prod.map (exists_valuation_adapted_coordinates K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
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
        ∑ p : NormalizedWeightCoordinates dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * hom_100 K dep (exists_valuation_adapted_coordinates K dep τ p.1))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg lie_103 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.eval_append_rename_right 10 * K.lam * K.J) := by
            rw [hK.pow_mul_div_pow K.J (a := 2) (i := 10) (j := 12) rfl, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
            ring
    rw [mul_sub, h1, h2]
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem convolution_valuation_eq {L : Type*} [CompleteValuedLattice L] (u w : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ w.exists_maximal_ideal_of_valuation = (u ⊞₂ w).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left,
    MetricCone.binary_sum_comm, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem square_root_error_bound_1 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem nonnegative_log_estimate : core_growth_condition := by
  intro finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity A n ι _ _ K dep τ hK hS R q m hg ω hω nonvanishing_on_closed_ball_of_frequently x hx
  have hR := finite_family_eq K dep τ hK hS
  have hG := finset_card_eq K dep τ hK hS
  have L := measure_independence_eq K hK R.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have pro_100 : K.S.Inv_100 R.F ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.F (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) R.adapted_coordinate_data hR.card.2.2).1
      (fun α => (hR.size (exists_valuation_adapted_coordinates K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.LieRepresentationData R.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (R.Θ ω) (K.eval_append_rename_right 60) 100 1 := R.lie_representation_data ω
  have h_loc_6434 := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_le_1145 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.mul_pow_le_geometric_moment (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.one_le_q_pow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_le_6935 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.mul_pow_le_geometric_moment (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have h_loc_2594 := real_identity K hK R.F _ _ _ _ _ _ _ 100 10 _ _ pro_100 hΘ h_loc_6434 (by norm_num) (by norm_num) h_le_1145
  have has_deriv_at_linear_exp_action := real_identity K hK R.F _ _ _ _ _ _ _ 10 10 _ _ pro_100 hx hx (by norm_num) (by norm_num) h_le_6935
  have h_le_1881 := real_identity K hK R.F _ _ _ _ _ _ _ 100 100 _ _ pro_100 hΘ hΘ (by norm_num) (by norm_num) q0
  have h_loc_17721 : ∀ β : FilteredNilpotentGenerators dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have exists_simultaneous_valuation_decomposition := (hG.bounded_weight_comparison_1 1 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h_loc_17721).1
  simp only [Nat.cast_one, one_smul, one_mul] at exists_simultaneous_valuation_decomposition
  have h_loc_8225 := hG.restricted_weight_condition ω hω
  have h_loc_11907 := hG.derivation_estimate_le ω
  have hQ := hK.hundred_le_scale_1
  have homogeneous_pred := hK.eventually_one_le_scale_1
  have blo_104 := hK.scale_j_pos
  have h_lt_325 := hK.length_pos_1
  have h_loc_11995 := (hK.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_loc_21515 := (hK.weighted_valuation_bound (Nat.zero_le 50)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_loc_2211 := (hK.weighted_valuation_bound (Nat.zero_le 37)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
  have h_le_6593 : 0 ≤ K.lam := hK.eventually_lambda_pos.le
  have h_le_4028 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.mul_pow_le_of_mul_le (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_6593
  have h_le_918 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.mul_pow_le_of_mul_le (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_le_6593
  have differential_coefficient_eval : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_le_6593
  have lie_adjoint_matrix : ((K.Q ^ 13 : ℕ) : ℝ) * K.eval_append_rename_right 50 = K.eval_append_rename_right 37 := by
    rw [Nat.cast_pow]; exact hK.scale_pow_mul_shift rfl
  have hnx : isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.lam := by
    have := (abs_le.1 has_deriv_at_linear_exp_action.2.2.1).2
    linarith
  have hnt : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_le_1881.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_loc_2594.1).2
    linarith
  have hdc : dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (Mri_100.dist_normalize_le_of_zero (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal) _ _).trans hD
  have h_le_3333 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation := Mri_100.filtration_value_smul _ _
  rw [h_le_3333] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have exh_100 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_loc_15828 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.bounded_complexity_polynomial_locus.1))
  have h_loc_4062 := hg.lo
  have h_loc_10895 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.eval_append_rename_right 11 * K.J := by
    simp only [BlockMatrixModel.L, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
  have h_loc_4494 : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.pow_mul_length_eq_scale
  have h_le_1568 : K.eval_append_rename_right 11 ≤ K.eval_append_rename_right 10 := hK.weighted_valuation_bound (by norm_num)
  have h_loc_2913 := hK.scale_function_pos 10
  have h_loc_145 := hK.scale_function_pos 11
  have exi_200 : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ (K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ dist (R.Θ ω).exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) +
        isi_100 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) := dist_triangle _ _ _
    rw [MetricCone.gauss_valuation_smul, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.theta_subobject q m ω) (R.field_range_le_of_ratios_generate q m) ≤ m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation := by
      unfold finite_matrix_family_condition.theta_subobject finite_matrix_family_condition.field_range_le_of_ratios_generate
      rw [MetricCone.smul_metric_cone_box]
      refine ((A.exi_101 q).filtration_projection_properties _ _).1.trans_eq ?_
      rw [← convolution_valuation_eq, dist_comm, MetricCone.dist_add_right_1, Mri_100.filtration_value_smul, MetricCone.gauss_valuation_smul,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd exh_100.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ≤ K.L * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation :=
      mul_le_mul_of_nonneg_right h_loc_15828 (matrix_norm_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left exi_200 h_lt_325.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * isi_100 x.exists_maximal_ideal_of_valuation + 8 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      rw [← h_loc_10895, ← h_loc_4494]; ring
    have h₅ : K.eval_append_rename_right 11 * K.J ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right h_le_1568 blo_104.le
    have h₆ : 0 ≤ K.eval_append_rename_right 11 * K.J := by positivity
    linarith
  ·
    unfold finite_matrix_family_condition.theta_subobject finite_matrix_family_condition.field_range_le_of_ratios_generate
    rw [MetricCone.smul_metric_cone_box]
    have g1 := K.S.exists_bihomogeneous_coordinates.twist.difference_eq_sum_self_pairings q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at g1
    have my : K.sequence_level_condition 1 R.y₀ := R.left_representation.1
    have mΘ : K.sequence_level_condition 1 (R.Θ ω) := (R.lie_representation_data ω).1
    have g2 := K.S.exists_bihomogeneous_coordinates.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hundred_le_Q]) _)
    rw [NNReal.coe_natCast] at g2
    have h_loc_3634 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      nonvanishing_on_closed_ball_of_frequently.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_loc_3634] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := square_root_error_bound_1 hK.re_quadratic_form_pos hm1 (matrix_norm_nonneg _) hcd
    have pow_mul_unit_identity : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [BlockMatrixModel.L]; field_simp
    have finite_intersection_property : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      simp only [BlockMatrixModel.L, BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
    have h_loc_4005 : K.J / (K.Q : ℝ) ^ 43 ≤ K.eval_append_rename_right 11 * K.J := by
      have h₁ : K.eval_append_rename_right 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right homogeneous_pred (by positivity)
      have h₃ : K.eval_append_rename_right 43 * K.J ≤ K.eval_append_rename_right 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.weighted_valuation_bound (by norm_num)) blo_104.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 := by
      have := matrix_norm_nonneg (R.Θ ω).exists_maximal_ideal_of_valuation
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.eval_append_rename_right 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right h_loc_15828 hS1
      have h₂ : isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ h_lt_325.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have h_loc_21909 := matrix_norm_nonneg v.exists_maximal_ideal_of_valuation
    set cd := A.B.prime_place_weight q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_arg_12545
    have h_loc_18440 : Real.log (q : ℕ) * (isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd)) ≤
        isi_100 v.exists_maximal_ideal_of_valuation * (28 / 10 * (K.eval_append_rename_right 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg exh_100.le h_loc_21909)
      have h₂ := mul_le_mul_of_nonneg_left hS2 h_loc_21909
      calc Real.log (q : ℕ) * (isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd))
          = Real.log (q : ℕ) * isi_100 v.exists_maximal_ideal_of_valuation * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * isi_100 v.exists_maximal_ideal_of_valuation *
            (m * (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12)) := h₁
        _ = isi_100 v.exists_maximal_ideal_of_valuation * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + isi_100 (R.Θ ω).exists_maximal_ideal_of_valuation / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := MetricCone.pairing_sub_le_dist_mul_norm v.exists_maximal_ideal_of_valuation (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).exists_maximal_ideal_of_valuation (R.Θ ω).exists_maximal_ideal_of_valuation
    rw [h_le_3333, MetricCone.matrix_family_bilinear_form_smul_right, cN] at hip
    have h_loc_2609 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) (R.Θ ω).exists_maximal_ideal_of_valuation ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (isi_100 v.exists_maximal_ideal_of_valuation * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.exists_maximal_ideal_of_valuation) (R.Θ ω).exists_maximal_ideal_of_valuation) ≤
        isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * (K.eval_append_rename_right 11 * K.J)) := by
      have h₁ := mul_le_mul h_loc_15828 (mul_le_mul_of_nonneg_left h_loc_2609 h_loc_21909) (mul_nonneg h_loc_21909 dist_nonneg)
        h_lt_325.le
      calc _ ≤ K.L * (isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = isi_100 v.exists_maximal_ideal_of_valuation * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [h_loc_10895]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_loc_4494]; exact mul_le_mul_of_nonneg_right h_loc_15828 (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_loc_4062 (pow_pos hK.re_quadratic_form_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [BlockMatrixModel.L]; field_simp
      linarith
    have h_lt_1230 : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos blo_104 (pow_pos hK.re_quadratic_form_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_loc_19887 := MetricCone.abs_bilinear_form_le_1 v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
    have imaginary_unit_cube : -(isi_100 v.exists_maximal_ideal_of_valuation * (K.eval_append_rename_right 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation| ≤
          K.J / (K.Q : ℝ) ^ 47 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_loc_19887.trans (mul_le_mul_of_nonneg_left hnx h_loc_21909)) (abs_nonneg _)
          h_lt_1230.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (isi_100 v.exists_maximal_ideal_of_valuation * (K.Q * K.lam)) =
          isi_100 v.exists_maximal_ideal_of_valuation * (K.eval_append_rename_right 46 * K.J) := by
        rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation)
      linarith
    have hE : K.eval_append_rename_right 46 * K.J + 36 / 10 * (K.eval_append_rename_right 11 * K.J) ≤ K.eval_append_rename_right 10 * K.J := by
      have h₁ : K.eval_append_rename_right 46 * K.J ≤ K.eval_append_rename_right 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.weighted_valuation_bound (by norm_num)) blo_104.le
      have h₂ : 100 * K.eval_append_rename_right 11 * K.J ≤ K.eval_append_rename_right 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.hundred_mul_later_le_earlier (by norm_num)) blo_104.le
      have h₃ : 0 ≤ K.eval_append_rename_right 11 * K.J := by positivity
      linarith
    have hle_121 := mul_le_mul_of_nonneg_left hE h_loc_21909
    have backward_orbit_level_compatibility := mul_le_mul_of_nonneg_left g1 exh_100.le
    have h_loc_9696 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
