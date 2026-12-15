module
public import P.ModelLiftingPrinciples_M44629
public import P.ValueMapOfDerivationCompatibility_M42832

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin.is_adapted_family
open Polynomial IntermediateField Corollaries_1.Curves_1 Corollaries_1.PolynomialAdjoin Corollaries_1.PolynomialAdjoin.fractional_ideal_condition

namespace unit_discriminant_reduction

theorem eval_fraction_base_change {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, eval_map_eq_eval_ring_hom, eval_map, eval₂_at_apply,
    map_div₀]

theorem etale_chart_of_simple_point (evaluation_at_injective_places : dedekind_extension_condition_12) {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : IntegralProjectiveFamily P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : IsCurveFunctionField ℚ K) (hb : etale_chart_series_condition ι x y x₀ y₀)
    (hg : prime_matrix_condition_of_siegel_geometry ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, laurent_coefficient_condition ι j f := by
  obtain ⟨V, hV, hf⟩ := evaluation_at_injective_places K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end unit_discriminant_reduction

open unit_discriminant_reduction in
theorem unit_discriminant_of_bounded_representation (branch : has_ideal_factorization_1) (evaluation_at_injective_places : dedekind_extension_condition_12) (rational_or_cubic_laurent_presentation : field_algebra_condition_11)
    (fraction : bounded_rational_representation) (line : rational_generator_criterion_eq_zero) : unit_discriminant_reduction := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg exists_weighted_homogeneous_monic_relation h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases rational_or_cubic_laurent_presentation K ι hK (etale_chart_of_simple_point evaluation_at_injective_places hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, wed_100, polynomial_bound_of_arithmetic_point, commute_adjoin_of_commute_pow, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : laurent_coefficient_condition ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK exists_weighted_homogeneous_monic_relation (log_norm_coordinate_bound hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK exists_weighted_homogeneous_monic_relation (log_norm_coordinate_bound hb wed_100)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le exists_weighted_homogeneous_monic_relation.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have h_loc_8971 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with h_arg_4920
  set A := A₁ * C B₂ with h_arg_14139
  set A' := A₂ * C B₁ with h_arg_7708
  have hfA : represents_fraction (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    represents_fraction_mul_cubic hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have h_loc_15674 : represents_fraction (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := represents_fraction_mul_cubic (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [h_arg_14139, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, h_arg_4920]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_loc_19484 : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [h_arg_7708, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, h_arg_4920]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have h_loc_12429 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (auxiliary_bivariate_polynomial A A' B c) = 0 := by
    have h := cubic_fraction_identity _ h_loc_12429 hc3 hAx h_loc_19484
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have height_ratio_le := monic_remainder_zero_of_vanishing hP hm hQ
  obtain ⟨e, he, height_bound_prod⟩ := exists_splitting_generator commute_adjoin_of_commute_pow hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, represents_fraction_map hfA, represents_fraction_map h_loc_15674, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have h_le_5948 : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have h_loc_11024 : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [h_le_5948, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ h_loc_11024 h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at polynomial_bound_of_arithmetic_point
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz h_loc_8389
    have h_loc_14058 : B.eval z.1 ≠ 0 := fun h => h_loc_8389 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 h_loc_14058
    · rw [eval_fraction_base_change, eval_fraction_base_change, ← height_bound_prod, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have exi_115 : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have h_lt_65 : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ h_loc_14058]
      have h := cubic_fraction_identity _ exi_115 hc3 (h_lt_65 A) (h_lt_65 A')
      rw [← modByMonic_add_div (auxiliary_bivariate_polynomial A A' B c) P, height_ratio_le, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 h_loc_14058)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end Corollaries_1.PolynomialAdjoin.is_adapted_family
