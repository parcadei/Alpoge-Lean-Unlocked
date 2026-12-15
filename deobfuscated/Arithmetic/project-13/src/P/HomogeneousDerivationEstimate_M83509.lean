module

public import P.IntegralFrameRootEstimate_M59760
public import P.ExistsBoundAfterMatrixMap_M00506
import P.ExistsUniformValuationBoundOfIsAlgebra_M20026

@[expose] public section

open Finset

namespace Ari_102.OrderDual

open FiniteModularCombinatorics (Cone HomogeneousDerivationPolynomial first_factor_relation_of_product WeightedRingFiltration GermExpressionBound counting_filtration_cone)

theorem iterated_cone_comparison {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.norm_sq_mul_pow_le_sum_of_squares _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.uniform_bound_of_projective_generators {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.pol_100 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have h_loc_371 := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have h_loc_18941 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have h_loc_15793 := mul_le_mul_of_nonneg_left h_loc_18941 (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : GrowthScale}

noncomputable def ν (O : GrowthScale) (B : (∀ v, Y v) → ℚ) (U : HomogeneousDerivationPolynomial ℚ V) : ℝ :=
  (sInf {J : ℕ | tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem homogeneous_derivation_estimate {U : HomogeneousDerivationPolynomial ℚ V} {J : ℕ} (h : tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem exists_tensor_growth_comparison (hB : Integral B) (h0 : B ≠ 0) (U : HomogeneousDerivationPolynomial ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | tensor_growth_comparison O U.f (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) B)})
    ⟨_, tensor_growth_comparison.labelled_relation_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) (bombieri_lang_height_hypothesis.AuxiliaryPolynomialBounds.card U.f h0)⟩⟩

theorem weighted_filtration_of_integral (hB : Integral B) (h0 : B ≠ 0) : WeightedRingFiltration (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := exists_tensor_growth_comparison (O := O) hB h0 U
    exact e ▸ homogeneous_derivation_estimate (hU.transfer_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := exists_tensor_growth_comparison (O := O) hB h0 (first_factor_relation_of_product F)
    obtain ⟨J', e', hG⟩ := exists_tensor_growth_comparison (O := O) hB h0 (first_factor_relation_of_product G)
    rw [e, e', ← Nat.cast_add]
    exact homogeneous_derivation_estimate (exists_tensor_comparison_add hB h0 hF hG)
  zero A _ := le_antisymm
    ((homogeneous_derivation_estimate (J := 0) (tensor_growth_comparison.labelled_relation_of_based_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) (zero_tensor_comparison _).exists_residue_specialization)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem tensor_growth_of_kernel_comparison {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : tensor_growth_comparison O S T) (h' : tensor_growth_comparison O (exists_bounded_integer_kernel_generators T U) B) : tensor_growth_comparison O (exists_bounded_integer_kernel_generators S U) B := by
  obtain ⟨q, hq, hU⟩ := exists_bounded_integral_multiplier U
  have back := BasedComparisonFamily.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.exists_bounded_integer_kernel_generators _ hU).trans hB (h'.transfer_of_based_comparison hB ((BasedComparisonFamily.exists_root_reflection_matrix T).exists_bounded_integer_kernel_generators (BasedComparisonFamily.smul _ U)))).transfer_of_based_comparison hB ((BasedComparisonFamily.exists_root_reflection_matrix S).exists_bounded_integer_kernel_generators back)

def growth_polynomial_pairs (O : GrowthScale) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × HomogeneousDerivationPolynomial ℚ V × ℝ × HomogeneousDerivationPolynomial ℚ V) :=
  {r | ∃ S T : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S.f T.f ∧ r = (1, S, 1, T)}

theorem valuation_inequalities_of_nonzero_tensor (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ growth_polynomial_pairs O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := exists_tensor_growth_comparison (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact homogeneous_derivation_estimate (tensor_growth_of_kernel_comparison ((integral_finset_construction _).exists_bounded_integer_kernel_generators hB) h hU)

theorem tensor_power_product_valuation_bound {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : HomogeneousDerivationPolynomial ℚ V) :
    ν O (exists_uniform_valuation_bound_of_is_algebraic (m + 1) T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S) * (first_factor_relation_of_product T * W)) ≤ ν O (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W)) := by
  obtain ⟨J, e, h⟩ := exists_tensor_growth_comparison (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * (first_factor_relation_of_product S * W))
  have hint := (integral_finset_construction (A := Fin J) univ).exists_bounded_integer_kernel_generators (hT.exists_uniform_valuation_bound_of_is_algebraic (m + 1))
  rw [e]
  refine homogeneous_derivation_estimate (((h.exists_bounded_integer_kernel_generators T hT).tensor_growth_trans hint ?_).transfer_of_based_comparison hint ?_)
  · exact (kernel_generators_assoc ..).1.exists_residue_specialization.trans ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators
      (((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators (endomorphism_product_single T).2.exists_residue_specialization).trans (matrix_pow_prod_add_single T m 1).2.exists_residue_specialization))
  · refine BasedComparisonFamily.sub' (S := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S) (exists_bounded_integer_kernel_generators T W.f)) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_succ, Fin.tail]
    ring

theorem exists_bounded_germ_functional {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬tensor_growth_comparison O S T) :
    ∃ φ : HomogeneousDerivationPolynomial ℚ V → ℝ, GermExpressionBound φ ∧ φ (first_factor_relation_of_product T) < φ (first_factor_relation_of_product S) ∧ ∀ S' T' : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, h_le_8549⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic m T)) := by
    by_contra! hcon
    exact h (tensor_growth_comparison.tensor_growth_of_integral hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => weighted_filtration_of_integral (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m)
  have hC := (counting_filtration_cone (K := ℚ) (V := V)).mat_100 (growth_polynomial_pairs O V)
  obtain ⟨f, hf, f1, hR⟩ := iterated_cone_comparison hC (first_factor_relation_of_product S) (first_factor_relation_of_product T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (exists_uniform_valuation_bound_of_is_algebraic m T) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, valuation_inequalities_of_nonzero_tensor (hT.exists_uniform_valuation_bound_of_is_algebraic m) (siegel_pow_ne_zero h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, blo_104⟩ := exists_tensor_growth_comparison (O := O) (hT.exists_uniform_valuation_bound_of_is_algebraic (m + 1)) (siegel_pow_ne_zero h0 _) (first_factor_relation_of_product (exists_uniform_valuation_bound_of_is_algebraic (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, counting_filtration_cone.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => h_le_8549 _ J m.succ_pos hc blo_104)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (tensor_power_product_valuation_bound S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := WeightedRingFiltration.map_aeval_eq_zero_of_ker_le hf.1 f1 (insert (Real.exp η, first_factor_relation_of_product T, 1, first_factor_relation_of_product S) (growth_polynomial_pairs O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.one_le_log_norm_discr_sum T t ht
  have h2 : Real.exp η * φ (first_factor_relation_of_product T) ≤ 1 * φ (first_factor_relation_of_product S) := H _ (.inl rfl)
  nlinarith

theorem exists_log_value_representation {φ : HomogeneousDerivationPolynomial ℚ V → ℝ} (hφ : GermExpressionBound φ) (orbit_height : ∀ S T : HomogeneousDerivationPolynomial ℚ V, tensor_growth_comparison O S.f T.f → φ S ≤ φ T) :
    ∃ F : MonotoneTensorFunctional V, F.dist_le_of_observable_family_close O ∧ ∀ x : IsCompatibleSplitIndex V, F.val x = Real.log (φ (first_factor_relation_of_product (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.number_field_polynomial_of_local_data S y fun v => isEmptyElim v, F.number_field_polynomial_of_local_data T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.one_le_log_norm_discr_sum _ t ht)) (orbit_height _ _ (h.push y))

theorem tensor_growth_of_value_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.dist_le_of_observable_family_close O → F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) : tensor_growth_comparison O S T := by
  by_contra hcon
  have h_loc_23187 := push_ne_zero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, orbit_height⟩ := exists_bounded_germ_functional (O := O) (S := push id S) (hT.push id) h_loc_23187 fun H =>
    hcon ((H.tensor_growth_trans hT (bombieri_lang_height_hypothesis.based_comparison_of_push_id T)).transfer_of_based_comparison hT (bombieri_lang_height_hypothesis.based_comparison_push_id S))
  obtain ⟨F, hF, com_102⟩ := exists_log_value_representation hφ orbit_height
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h_loc_23187
  have hle := h F hF
  rw [com_102, com_102] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.one_le_log_norm_discr_sum _ t ht)) hlt))

end Ari_102.OrderDual
