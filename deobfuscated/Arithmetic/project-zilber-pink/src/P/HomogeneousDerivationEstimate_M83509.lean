module

public import P.IntegralFrameRootEstimate_M59760
public import P.ExistsBoundAfterMatrixMap_M00506
import P.ExistsUniformValuationBoundOfIsAlgebra_M20026

@[expose] public section


open Finset

namespace Ari_102.OrderDual

open FiniteModularCombinatorics (Cone HomogeneousDerivationPolynomial first_factor_relation_of_product WeightedRingFiltration GermExpressionBound counting_filtration_cone)

theorem iterated_cone_comparison {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.uniform_bound_of_projective_generators (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.norm_sq_mul_pow_le_sum_of_squares _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have congruent_one_pow : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.pol_100 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left congruent_one_pow (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : GrowthScale}

noncomputable def ν (O : GrowthScale) (B : (∀ v, Y v) → ℚ) (U : HomogeneousDerivationPolynomial ℚ V) : ℝ :=
  (sInf {J : ℕ | tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem homogeneous_derivation_estimate {U : HomogeneousDerivationPolynomial ℚ V} {J : ℕ} (h : tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem exists_tensor_growth_comparison (hB : Integral B) (h0 : B ≠ 0) (U : HomogeneousDerivationPolynomial ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)})
    ⟨_, tensor_growth_comparison.labelled_relation_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) (bombieri_lang_height_hypothesis.AuxiliaryPolynomialBounds.card U.f h0)⟩⟩

theorem weighted_filtration_of_integral (hB : Integral B) (h0 : B ≠ 0) : WeightedRingFiltration (ν O B) where
  mono S T h := by
    obtain ⟨J, blo_104, h'⟩ := exists_tensor_growth_comparison (O := O) hB h0 T
    rw [blo_104]
    exact homogeneous_derivation_estimate (tensor_growth_comparison.transfer_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) h h')
  add X _ F G := by
    obtain ⟨J, blo_104, h⟩ := exists_tensor_growth_comparison (O := O) hB h0 (first_factor_relation_of_product F)
    obtain ⟨J', hJ', h'⟩ := exists_tensor_growth_comparison (O := O) hB h0 (first_factor_relation_of_product G)
    have := homogeneous_derivation_estimate (U := first_factor_relation_of_product (F + G)) (exists_tensor_comparison_add hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using homogeneous_derivation_estimate (U := first_factor_relation_of_product 0) (J := 0)
          (tensor_growth_comparison.labelled_relation_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) (zero_tensor_comparison _).exists_residue_specialization))
    (by unfold ν; positivity)

theorem tensor_growth_of_kernel_comparison {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : tensor_growth_comparison O S T)
    (h' : tensor_growth_comparison O (exists_bounded_integer_kernel_generators T U) B) : tensor_growth_comparison O (exists_bounded_integer_kernel_generators S U) B := by
  obtain ⟨q, hq, h_mem_2319⟩ := exists_bounded_integral_multiplier U
  have hU := BasedComparisonFamily.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact tensor_growth_comparison.transfer_of_based_comparison hB ((BasedComparisonFamily.exists_root_reflection_matrix S).exists_bounded_integer_kernel_generators hU)
    ((h.exists_bounded_integer_kernel_generators _ h_mem_2319).trans hB (tensor_growth_comparison.transfer_of_based_comparison hB ((BasedComparisonFamily.exists_root_reflection_matrix T).exists_bounded_integer_kernel_generators (BasedComparisonFamily.smul _ U)) h'))

def growth_polynomial_pairs (O : GrowthScale) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × HomogeneousDerivationPolynomial ℚ V × ℝ × HomogeneousDerivationPolynomial ℚ V) :=
  {r | ∃ S T : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S.f T.f ∧ r = (1, S, 1, T)}

theorem valuation_inequalities_of_nonzero_tensor (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ growth_polynomial_pairs O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, blo_104, h'⟩ := exists_tensor_growth_comparison (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, blo_104]
  exact homogeneous_derivation_estimate (U := S * U) (tensor_growth_of_kernel_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) h h')

theorem tensor_power_product_valuation_bound {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : HomogeneousDerivationPolynomial ℚ V) :
    ν O (exists_uniform_valuation_bound_of_is_algebraic (m + 1) T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S) * (first_factor_relation_of_product T * W)) ≤
      ν O (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W)) := by
  obtain ⟨J, blo_104, h⟩ := exists_tensor_growth_comparison (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W))
  rw [blo_104]
  refine homogeneous_derivation_estimate (tensor_growth_comparison.transfer_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators (hT.exists_uniform_valuation_bound_of_is_algebraic _))
    (BasedComparisonFamily.sub' (S := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S) (exists_bounded_integer_kernel_generators T W.f)) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (tensor_growth_comparison.tensor_growth_trans ((integral_finset_construction _).exists_bounded_integer_kernel_generators (hT.exists_uniform_valuation_bound_of_is_algebraic _)) (h.exists_bounded_integer_kernel_generators T hT)
      (BasedComparisonFamily.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem exists_bounded_germ_functional {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬tensor_growth_comparison O S T) :
    ∃ φ : HomogeneousDerivationPolynomial ℚ V → ℝ, GermExpressionBound φ ∧ φ (first_factor_relation_of_product T) < φ (first_factor_relation_of_product S) ∧
      ∀ S' T' : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (tensor_growth_comparison.tensor_growth_of_integral hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (counting_filtration_cone (K := ℚ) (V := V)).mat_100 (growth_polynomial_pairs O V)
  have hν := fun m => And.intro (weighted_filtration_of_integral (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m))
    (valuation_inequalities_of_nonzero_tensor (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m))
  obtain ⟨f, hf, f1, exists_square_parameter_configuration⟩ := iterated_cone_comparison hC (first_factor_relation_of_product S) (first_factor_relation_of_product T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, blo_104, admissible_polynomial_condition_1⟩ := exists_tensor_growth_comparison (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic (m + 1)) (siegel_pow_ne_zero h0 (m + 1))
        (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle admissible_polynomial_condition_1
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), blo_104, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (tensor_power_product_valuation_bound S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := WeightedRingFiltration.map_aeval_eq_zero_of_ker_le hf.1 f1 (insert (Real.exp η, first_factor_relation_of_product T, 1, first_factor_relation_of_product S) (growth_polynomial_pairs O V)) (by
    rintro r (rfl | hr) U
    · simpa using exists_square_parameter_configuration U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.one_le_log_norm_discr_sum T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem exists_log_value_representation {φ : HomogeneousDerivationPolynomial ℚ V → ℝ} (hφ : GermExpressionBound φ)
    (orbit_height : ∀ S T : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S.f T.f → φ S ≤ φ T) :
    ∃ F : MonotoneTensorFunctional V, F.dist_le_of_observable_family_close O ∧ ∀ x : IsCompatibleSplitIndex V, F.val x = Real.log (φ (first_factor_relation_of_product (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.number_field_polynomial_of_local_data S y isEmptyElim).trans_le (F.number_field_polynomial_of_local_data T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_ne_zero hS0 y)
  exact Real.log_le_log (by linarith [hφ.one_le_log_norm_discr_sum _ t ht]) (orbit_height _ _ (h.push y))

theorem tensor_growth_of_value_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.dist_le_of_observable_family_close O → F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) : tensor_growth_comparison O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, orbit_height⟩ := exists_bounded_germ_functional (hT.push id) (push_ne_zero h0 id) fun h' =>
    hST (tensor_growth_comparison.transfer_of_based_comparison hT (bombieri_lang_height_hypothesis.based_comparison_push_id S) (tensor_growth_comparison.tensor_growth_trans hT h' (bombieri_lang_height_hypothesis.based_comparison_of_push_id T)))
  obtain ⟨F, hF, com_102⟩ := exists_log_value_representation hφ orbit_height
  have := h F hF
  rw [com_102, com_102] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_ne_zero h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.one_le_log_norm_discr_sum _ t ht]) hlt))

end Ari_102.OrderDual
