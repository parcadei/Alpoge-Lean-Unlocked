import Mathlib
import P.BindMapAlgebraMap_M84857
import P.AuxiliaryPolynomialBoundsMono_M16718
import P.IndependentDifferentialsCriterionHolds_M39521

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialJacobian

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem differential_index_card_bound (prime_ideal_matrix_lift : ℕ) : Fintype.card (differential_index_type prime_ideal_matrix_lift) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem card_indexed_data_le_antidiagonal (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (indexed_polynomial_data_2 J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem exists_prime_with_log_bounds (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have h_loc_9582 : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have coefficient_norm_4 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem exists_ring_model_of_galois_rat_func (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ has_scaled_derivative_denominators : ℝ, 0 ≤ has_scaled_derivative_denominators ∧ ∀ (prime_ideal_matrix_lift : ℕ) (Q : differential_index_type prime_ideal_matrix_lift → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : differential_index_type prime_ideal_matrix_lift, ∃ α ∈ supported_multiindices J'.1 d, Q J' α ≠ 0) →
      ∀ (Adj_101 : Finset ℂ) (T r η : ℝ), (Adj_101 : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ Adj_101, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ has_scaled_derivative_denominators * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ Adj_101, ∃ j, u ∈ W j) ∧
        ∀ j, AdmissiblePolynomialFamily (differential_coefficient_eval P d Q) r η (W j ∩ Adj_101) ∨ ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, analytic_geometry⟩ := EllipticFunctionArithmetic.A.finite_differential_condition_4 (translated_modular_norm S₀ E) (pol_113 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiable_on_lie_word_ball P S₀ E)
  obtain ⟨C1, integral_finset⟩ := EllipticFunctionArithmetic.A.independent_differentials_criterion_holds (translated_modular_norm S₀ E) (n * E) (pol_113 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (differentiable_on_lie_word_ball P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro prime_ideal_matrix_lift Q exists_weighted_homogeneous_monic_relation eva_108 Adj_101 T r η h_mem_2392 hT hr hr' hη complex_coordinates h_mem_2233
  have hp := differential_index_card_bound prime_ideal_matrix_lift
  have hm : ∀ J' : differential_index_type prime_ideal_matrix_lift, Fintype.card (indexed_polynomial_data_2 J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => card_indexed_data_le_antidiagonal J'.1 d
  obtain ⟨h_lt_325, hL⟩ := exists_prime_with_log_bounds T η hT hη complex_coordinates
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have first_period_eq : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have h_le_7479 : 0 ≤ max C0 0 := le_max_right _ _
  have h_loc_21332 : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases h_mem_2233 with h0 | hei_109
  ·
    let matrix_reduction_of_auxiliary_bounds : (J' : differential_index_type prime_ideal_matrix_lift) → ℂ → indexed_polynomial_data_2 J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, differential_coefficient_eval P d Q J' u = matrix_reduction_of_auxiliary_bounds J' (eval_product_coeff_relation u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (eval_product_coeff_relation u)) := by
        funext s
        simp [FinitePadicDifferentialData.β, h0 s.1 s.2]
      simp only [differential_coefficient_eval, matrix_reduction_of_auxiliary_bounds, hf]
    choose w hw using fun (J' : differential_index_type prime_ideal_matrix_lift) (α : indexed_polynomial_data_2 J'.1 d) => weighted_sum_lie_word_functional P S₀ E (Q J' α.1) (exists_weighted_homogeneous_monic_relation J' α.1)
    have hnz : ∀ J' : differential_index_type prime_ideal_matrix_lift, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, matrix_reduction_of_auxiliary_bounds J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := eva_108 J'
      obtain ⟨u, hu, wed_100⟩ := exists_nonvanishing_matrix_point P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, eval_product_coeff_relation u, relation_eval_mem_unit_ball hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact wed_100
    obtain ⟨m, W, hmN, hcov, hW⟩ := analytic_geometry (differential_index_type prime_ideal_matrix_lift) (fun J' => indexed_polynomial_data_2 J'.1 d) matrix_reduction_of_auxiliary_bounds w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη complex_coordinates
    refine ⟨m, fun j => eval_product_coeff_relation ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (eval_product_mem_closed_ball (h_mem_2392 hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ eval_product_coeff_relation, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (Adj_101.filter (fun u => u ∈ eval_product_coeff_relation ⁻¹' W j)).card ≤ 3 := by
          apply card_eval_fiber_le_three
          · intro u hu
            exact h_mem_2392 (Finset.mem_filter.1 hu).1
          · intro u hu v wed_100
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 wed_100).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : differential_index_type prime_ideal_matrix_lift) (α : indexed_polynomial_data_2 J'.1 d) => beta_eval_eq_weighted_complex_sum P S₀ E (Q J' α.1) (exists_weighted_homogeneous_monic_relation J' α.1)
    have hnz : ∀ J' : differential_index_type prime_ideal_matrix_lift, ∃ α, ∃ u ∈ matrix_point_compatibility, differential_coefficient_eval P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := eva_108 J'
      obtain ⟨u, hu, wed_100⟩ := exists_nonvanishing_matrix_point P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, wed_100⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := integral_finset (differential_index_type prime_ideal_matrix_lift) (fun J' => indexed_polynomial_data_2 J'.1 d) (differential_coefficient_eval P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη complex_coordinates hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨h_mem_2392 hu, hei_109 u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact EllipticFunctionArithmetic.A.elliptic_finiteness (differential_index_type prime_ideal_matrix_lift) _ (differential_coefficient_eval P d Q) r r η η (W j) (W j ∩ Adj_101) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (Adj_101.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end EllipticFunctionArithmetic.H.PolynomialJacobian
