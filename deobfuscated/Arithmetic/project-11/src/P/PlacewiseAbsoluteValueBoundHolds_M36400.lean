import P.Value_M39105
import P.DerivativeEvalOfIntegrality_M91713
import P.DegreeSubTwoPoints_M86631
import P.ValuationLeExpNegOne_M26334

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

private theorem exists_normalized_uniformizer {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] [has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω] {t : Ω}
    (ht : Transcendental Alg_100 t) (v : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω) (wed_100 : 0 ≤ v.valuation_pow_degree_le_of_total_degree_le t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le t → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le T := by
  classical
  set E : has_bounded_polynomial_representation.V.Isr_100 Alg_100 Ω := (2 * has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry Alg_100 Ω + 1) • (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 t)⁻ with h_arg_13479
  have h_loc_1940 : ∀ P : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le t → E P = 0 := fun P hP => by
    have h1 : (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 t)⁻ P = (has_bounded_polynomial_representation.V.exists_monic_division_degree_bound Alg_100 t P)⁻ := rfl
    rw [h_arg_13479, Finsupp.smul_apply, h1, has_bounded_polynomial_representation.V.local_order_eq_valuation_exponent, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry Alg_100 Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := has_bounded_polynomial_representation.V.degree_eq_finrank (k := Alg_100) ht
    have : FiniteDimensional Alg_100⟮t⟯ Ω := has_bounded_polynomial_representation.V.finite_dimensional_adjoin_transcendental ht
    have h2 : 0 < finrank Alg_100⟮t⟯ Ω := finrank_pos
    rw [h_arg_13479, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := ExplicitBounds_1.plane_coordinate_type.degree_sub_two_points hE v v
  have h3 := (has_bounded_polynomial_representation.V.dimension_le_point_sub_dimension_add_one E v).2
  have hnle : ¬ has_bounded_polynomial_representation.V.galois_double_theta_translate (E - has_bounded_polynomial_representation.V.field_range_le_of_ratios_generate v) ≤ has_bounded_polynomial_representation.V.galois_double_theta_translate (E - has_bounded_polynomial_representation.V.field_range_le_of_ratios_generate v - has_bounded_polynomial_representation.V.field_range_le_of_ratios_generate v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [has_bounded_polynomial_representation.V.lie_residual_commutes] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [has_bounded_polynomial_representation.V.valuation_eq_exp_divisor hT hT', Finsupp.sub_apply, h_loc_1940 v wed_100, Finsupp.single_eq_same]
    rfl
  · have h_ne_zero_976 : T ∈ has_bounded_polynomial_representation.V.galois_double_theta_translate E :=
      has_bounded_polynomial_representation.V.theta_translate_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := has_bounded_polynomial_representation.V.mem_divisor_space_iff.1 h_ne_zero_976 P
    rw [h_loc_1940 P hP, WithZero.exp_zero] at this
    exact (has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_exponent_nonneg P T).2 this

theorem placewise_absolute_value_bound_holds_1 : placewise_absolute_value_bound := by
  intro K _ _ δ Λ M i Ω _ _ commuting_span_involution_bound y v b e hgen over_object intertwine_transformed_operator
  classical
  have : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨commuting_span_involution_bound.t, commuting_span_involution_bound.transcendental, commuting_span_involution_bound.finite⟩⟩
  have : FiniteDimensional Alg_100⟮commuting_span_involution_bound.t⟯ Ω := commuting_span_involution_bound.finite
  have ht : ExplicitBounds_1.plane_coordinate_type.valuation_tuple_condition Alg_100 commuting_span_involution_bound.t := ⟨commuting_span_involution_bound.transcendental, inferInstance⟩
  let w : has_bounded_polynomial_representation.V.PadicComplexValuation Alg_100 Ω := v
  set ψ : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : Alg_100[X][X] →+* Ω := eval₂RingHom (aeval commuting_span_involution_bound.t).toRingHom y with exi_115
  have h_loc_16179 : (aeval commuting_span_involution_bound.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap Alg_100 Ω).comp i).comp (algebraMap (𝓞 K) K)) commuting_span_involution_bound.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have com_102 : ∀ P, value_1 ((algebraMap Alg_100 Ω).comp i) commuting_span_involution_bound.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [exi_115, coe_eval₂RingHom, eval₂_map, h_loc_16179]
    rfl
  set bounded_analytic_chart_of_prime : Alg_100[X][X] := M.g.map (mapRingHom ψ) with hgk
  set matrix_reindex_condition : Alg_100[X][X] := M.B.map (mapRingHom ψ) with h_le_3745
  set h_loc_9948 : Alg_100[X] := M.Δ.map ψ with h_arg_1034
  set h_loc_9237 : Ω := aeval commuting_span_involution_bound.t h_loc_9948 with h_loc_7545
  have hgm : bounded_analytic_chart_of_prime.Monic := M.monic.map _
  have hN : bounded_analytic_chart_of_prime.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev bounded_analytic_chart_of_prime = 0 := by rw [← com_102]; exact hgen.1
  have h_loc_22423 : ∀ q : Alg_100[X], ev (C q) = aeval commuting_span_involution_bound.t q := fun q => by
    rw [exi_115, coe_eval₂RingHom, eval₂_C]; rfl
  have h_loc_9513 : value_1 ((algebraMap Alg_100 Ω).comp i) commuting_span_involution_bound.t y (.C M.Δ) = h_loc_9237 := by
    rw [com_102, Polynomial.map_C, h_loc_22423]; rfl
  have h_loc_9115 : h_loc_9237 = ev matrix_reindex_condition * ev (derivative bounded_analytic_chart_of_prime) := by
    obtain ⟨Q, hQ⟩ := M.exists_integer_of_power_basis_exists_root
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← h_le_3745, h_loc_22423, sub_eq_zero] at this
    rw [this]
    rfl
  have h_inj_64 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have h_ne_zero_262 : h_loc_9948 ≠ 0 := (Polynomial.map_ne_zero_iff h_inj_64).2 M.ne_zero
  have h_ne_zero_126 : h_loc_9237 ≠ 0 := fun h => commuting_span_involution_bound.transcendental ⟨h_loc_9948, h_ne_zero_262, h⟩
  have h_loc_2761 : IsIntegral (Algebra.adjoin Alg_100 {commuting_span_involution_bound.t}) y := by
    let ρ : Alg_100[X] →+* Algebra.adjoin Alg_100 {commuting_span_involution_bound.t} :=
      (aeval (⟨commuting_span_involution_bound.t, Algebra.self_mem_adjoin_singleton Alg_100 commuting_span_involution_bound.t⟩ :
          Algebra.adjoin Alg_100 {commuting_span_involution_bound.t})).toRingHom
    refine ⟨bounded_analytic_chart_of_prime.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin Alg_100 {commuting_span_involution_bound.t}) Ω).comp ρ = (aeval commuting_span_involution_bound.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (ExplicitBounds_1.plane_coordinate_type.is_integral_iff_mem_add_closure ht y).1 h_loc_2761
  have hvt : w.1 commuting_span_involution_bound.t ≤ 1 := by
    have h1 : w.1 (commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, over_object.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (has_bounded_polynomial_representation.V.valuation_algebra_map_le_one_3 w b)
  have hvy : w.1 y ≤ 1 := (has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_exponent_nonneg w y).1 (hy w ((has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_exponent_nonneg w _).2 hvt))
  obtain ⟨T, h_lt_1271, h_loc_4031⟩ := exists_normalized_uniformizer commuting_span_involution_bound.transcendental w
      ((has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_exponent_nonneg w _).2 hvt)
  let L := Alg_100⟮commuting_span_involution_bound.t⟯
  let residue_parameter_eq : Alg_100[X] →+* L := (aeval (AdjoinSimple.gen Alg_100 commuting_span_involution_bound.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp residue_parameter_eq = (aeval commuting_span_involution_bound.t).toRingHom := RingHom.ext fun q => by
    simp [residue_parameter_eq, ← aeval_algebraMap_apply]
  set gt : L[X] := bounded_analytic_chart_of_prime.map residue_parameter_eq with hgt
  have h_loc_21108 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have h_loc_7392 : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective Alg_100
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have stable_subspace_of_commuting_span : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map residue_parameter_eq)
      (minpoly.dvd L y h_loc_21108) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, h_loc_7392,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative bounded_analytic_chart_of_prime) := by
    rw [stable_subspace_of_commuting_span, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := ExplicitBounds_1.plane_coordinate_type.derivative_eval_of_integrality ht hy hgen.2.1 T h_loc_4031
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin Alg_100 {commuting_span_involution_bound.t, y}, ∃ F : Alg_100[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [h_loc_22423, aeval_X]⟩
      · exact ⟨X, by rw [exi_115, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [h_loc_22423, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨fixed_subfield, hF0⟩ := hrep _ hE
  have hP : h_loc_9237 * T = ev (matrix_reindex_condition * fixed_subfield) := by rw [map_mul, hF0, h_loc_9115]; ring
  have h_loc_4773 : ∀ F : Alg_100[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [exi_115, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (has_bounded_polynomial_representation.V.valuation_aeval_le_one_of_le_one_1 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : Alg_100[X][X], ev F ∈ Algebra.adjoin Alg_100 {commuting_span_involution_bound.t, y} := fun F => by
    rw [exi_115, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton Alg_100 commuting_span_involution_bound.t)
    · exact Algebra.subset_adjoin (by simp)
  have h_loc_11950 : w.valuation_pow_degree_le_of_total_degree_le (commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) = e := by
    rw [has_bounded_polynomial_representation.V.order_eq_neg_exponent (n := -(e : ℤ)) over_object.2, neg_neg]
  have h_loc_4730 : w.valuation_pow_degree_le_of_total_degree_le T = 1 := by rw [has_bounded_polynomial_representation.V.order_eq_neg_exponent h_lt_1271, neg_neg]
  have adj_101 : T ≠ 0 := fun h => by simp [h, has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h_loc_4730
  have h_loc_12244 : h_loc_9948.eval b = 0 := by
    by_contra analytic_polynomial_condition_of_special_linear
    set ReductionBounds := ExplicitBounds_1.plane_coordinate_type.rat_func_derivation Alg_100 w.u with hDz
    have h_loc_7337 : w.1 h_loc_9237 = 1 := by
      have h_mem_1416 := modByMonic_add_div h_loc_9948 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at h_mem_1416
      have hsplit : h_loc_9237 = algebraMap Alg_100 Ω (h_loc_9948.eval b) +
          (commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) * aeval commuting_span_involution_bound.t (h_loc_9948 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [h_loc_7545, ← h_mem_1416]
        simp
      have h1 : w.1 (algebraMap Alg_100 Ω (h_loc_9948.eval b)) = 1 := w.2.2 _ analytic_polynomial_condition_of_special_linear
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, over_object.2]
      refine (mul_le_of_le_one_right' (has_bounded_polynomial_representation.V.valuation_aeval_le_one_of_le_one_1 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_loc_9617 : w.1 (ReductionBounds commuting_span_involution_bound.t) < 1 := by
      have h0 : commuting_span_involution_bound.t - algebraMap Alg_100 Ω b ≠ 0 := fun h => by
        have := over_object.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := ExplicitBounds_1.plane_coordinate_type.valuation_derivative_le w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, h_loc_11950] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have h_ne_zero_248 : ∀ q : Alg_100[X], w.1 (ReductionBounds (aeval commuting_span_involution_bound.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (has_bounded_polynomial_representation.V.valuation_aeval_le_one_of_le_one_1 w hvt _)).trans_lt h_loc_9617
    have hlo_117 : w.1 (ReductionBounds y) < 1 := by
      have hd := ExplicitBounds_1.plane_coordinate_type.derivation_aeval_relation_1 ReductionBounds gt y
      rw [h_loc_21108, map_zero, zero_sub, ← stable_subspace_of_commuting_span, hgy, stable_subspace_of_commuting_span] at hd
      have hsum : w.1 (ev (derivative bounded_analytic_chart_of_prime) * ReductionBounds y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval commuting_span_involution_bound.t (bounded_analytic_chart_of_prime.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (bounded_analytic_chart_of_prime.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (h_ne_zero_248 _)
      have : w.1 (h_loc_9237 * ReductionBounds y) < 1 := by
        rw [h_loc_9115, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (h_loc_4773 _)).trans_lt hsum
      rwa [map_mul, h_loc_7337, one_mul] at this
    let S : Subalgebra Alg_100 Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (ReductionBounds f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨has_bounded_polynomial_representation.V.valuation_algebra_map_le_one_3 w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have h_le_13 : Algebra.adjoin Alg_100 {commuting_span_involution_bound.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, h_loc_9617⟩
      · exact ⟨hvy, hlo_117⟩)
    have h_loc_14536 := h_le_13 (hmem (matrix_reindex_condition * fixed_subfield))
    have h_ne_zero_918 : h_loc_9237 ∈ S := by rw [h_loc_7545, ← h_loc_22423]; exact h_le_13 (hmem _)
    rw [← hP] at h_loc_14536
    have h_loc_10976 : w.1 (ReductionBounds T) = 1 := by
      obtain ⟨h1, h2⟩ := ExplicitBounds_1.plane_coordinate_type.valuation_derivative_eq_sub_one w adj_101
          (by rw [h_loc_4730, Int.cast_one]; exact one_ne_zero)
      rw [has_bounded_polynomial_representation.V.PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent w h1, h2, h_loc_4730, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * ReductionBounds h_loc_9237) < w.1 (h_loc_9237 * ReductionBounds T) := by
      rw [map_mul, map_mul, h_loc_7337, h_loc_10976, one_mul]
      have pol_110 : w.1 T ≤ 1 := by rw [h_lt_1271, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' pol_110).trans_lt h_ne_zero_918.2
    have := h_loc_14536.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      h_loc_7337, h_loc_10976, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [value_1, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact h_loc_12244
  set W : Alg_100[X] := h_loc_9948 * (X - Polynomial.C b) with hW
  have h_ne_zero_699 : W ≠ 0 := mul_ne_zero h_ne_zero_262 (X_sub_C_ne_zero b)
  have h_le_1 : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul h_ne_zero_262 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : h_loc_9948.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have h_loc_11380 : aeval commuting_span_involution_bound.t W = h_loc_9237 * (commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) := by simp [hW, h_loc_7545]
  set R := (matrix_reindex_condition * fixed_subfield) %ₘ bounded_analytic_chart_of_prime with hR
  have h_mem_1358 : bounded_analytic_chart_of_prime ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have h_loc_23105 : R.natDegree < bounded_analytic_chart_of_prime.natDegree := natDegree_modByMonic_lt _ hgm h_mem_1358
  have h_loc_16249 : ev (matrix_reindex_condition * fixed_subfield) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (matrix_reindex_condition * fixed_subfield) bounded_analytic_chart_of_prime]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range bounded_analytic_chart_of_prime.natDegree, aeval commuting_span_involution_bound.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range bounded_analytic_chart_of_prime.natDegree, aeval commuting_span_involution_bound.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval commuting_span_involution_bound.t W * h := by
    rw [exi_115, coe_eval₂RingHom, eval₂_eq_sum_range' _ h_loc_23105, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have h_loc_15832 : s / h_loc_9237 = T + -((commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) * h) := by
    have h1 : h_loc_9237 * T = s + h_loc_9237 * (commuting_span_involution_bound.t - algebraMap Alg_100 Ω b) * h := by rw [hP, h_loc_16249, hsplit, h_loc_11380]
    rw [div_eq_iff h_ne_zero_126]
    linear_combination (-1 : Ω) * h1
  have h_loc_18591 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (has_bounded_polynomial_representation.V.valuation_aeval_le_one_of_le_one_1 w hvt _) (pow_le_one' hvy _)
  have intermediate_field_valuation_condition_holds_3 : w.1 (s / h_loc_9237) = exp (-1) := by
    rw [h_loc_15832, w.1.map_add_eq_of_lt_left, h_lt_1271]
    rw [Valuation.map_neg, map_mul, show w.1 (commuting_span_involution_bound.t - _) = v.1 _ from rfl, over_object.2, h_lt_1271]
    refine (mul_le_of_le_one_right' h_loc_18591).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have h_mem_2222 : s ∈ Submodule.span Alg_100
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => commuting_span_involution_bound.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have h_lt_1156 : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have exists_weighted_homogeneous_monic_relation : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ h_ne_zero_699)).trans_le h_le_1
    rw [aeval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, h_lt_1156⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Alg_100).1 h_mem_2222
  refine ⟨c, ?_⟩
  rw [hc, h_loc_9513]
  exact intermediate_field_valuation_condition_holds_3

end ExplicitBounds_1.NumberFieldPlaces_1
