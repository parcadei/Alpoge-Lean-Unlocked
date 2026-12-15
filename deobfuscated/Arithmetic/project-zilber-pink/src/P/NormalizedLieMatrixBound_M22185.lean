import P.ArithmeticFunctionFamily_M02216
import P.AevalRenameOption_M50168

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U.polynomial_degree_condition_11
open SiegelGeometry MvPolynomial

theorem subspace_height_estimate (shifted_commutator_sandwich_eq_zero : F.coordinate_field) (mul_106 : F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : F.zilber_pink_height_conjecture) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) {g M ω R : ℕ} {𝒯} {W : Set (WittCoordinateLift g)} (lv : Sig_100 g M 𝒯)
    (hR : ContainsSpecialLinear_1 R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M W) ω W) :
    is_bounded_polynomial_ideal Set.univ M (exists_ring_maps_with_nilpotent_images 11 R) W := by
  classical
  have local_congruence_of_intertwining := dyadic_quadratic_valuation_bound g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ exi_130 g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((mul_106 _ _ _ _ _ local_congruence_of_intertwining).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_loc_9589 : mollify_support_and_fderiv M W = _ := (exists_bounded_integer_kernel_generators _ _ _ _ _ local_congruence_of_intertwining).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := shifted_commutator_sandwich_eq_zero _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_loc_9589.le
  rw [← h_loc_9589] at a2
  have N : Fintype.card (FiniteRelationWitnesses g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, number_field_evaluation_estimate M τ c₀ ≠ 0 → aeval (F.exists_intermediate_field_with_indep_generators (number_field_evaluation_estimate M) c₀ τ) P = 0) → P ∈ F.vanishing_of_homogeneous_saturation (number_field_evaluation_estimate M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.vanishing_of_homogeneous_saturation (number_field_evaluation_estimate M) c₀ W = 𝔭 at pr hz hj mem
  generalize mollify_support_and_fderiv M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | CommonFormallyEtaleHypersurfaceChart Set.univ (exists_ring_maps_with_nilpotent_images 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f pair_eq_code_of_equality d hf => by_contra fun exists_map_of_commuting_action => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', evr_100, blm_100, def_100⟩ := X.algebraic_dependence_of_integral_relation (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.exists_intermediate_field_with_indep_generators, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, dot_product_singleton_words⟩, -⟩, transpose_mul_form_eq_form_mul⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, dot_product_singleton_words.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.eval_homogeneous_mul_2 dot_product_singleton_words (number_field_evaluation_estimate M τ c₀)⁻¹ (number_field_evaluation_estimate M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (number_field_evaluation_estimate M τ ∘ _) P = 0 from transpose_mul_form_eq_form_mul τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (local_congruence_of_intertwining.ne τ h.1) hf ((ev f).2 pair_eq_code_of_equality) exists_map_of_commuting_action
  refine def_100 (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), evr_100⟩, fun _ => trivial⟩, (ev f').1 blm_100⟩)
  have analytic_at_of_local_condition : ∀ i, Le i R R := fun _ => .measure_singleton_eq_zero le_rfl
  have height_one_prime_weight : ∀ i, Le i R (Fintype.card (FiniteRelationWitnesses g M)) := fun _ => .measure_singleton_eq_zero N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.measure_singleton_eq_zero (a2.trans N)) .exists_exponential_counting_parameters
  have exists_square_decomposition_of_quartic : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .exists_exponential_counting_parameters
  exact ((exists_square_decomposition_of_quartic 8).mul (((analytic_at_of_local_condition 7).pow (height_one_prime_weight 7)).mul ((Le.add (((exists_square_decomposition_of_quartic 2).mul ((exists_square_decomposition_of_quartic 1).mul .exists_exponential_counting_parameters)).mul ((height_one_prime_weight 4).mul (analytic_at_of_local_condition 4))) .exists_exponential_counting_parameters).pow
    (l1 6))))

theorem normalized_lie_matrix_bound (shifted_commutator_sandwich_eq_zero : F.coordinate_field) (mul_106 : F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : F.zilber_pink_height_conjecture) (dyadic_quadratic_valuation_bound : uniform_valuative_condition) : polynomial_degree_condition_11 := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := subspace_height_estimate shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators dyadic_quadratic_valuation_bound lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, valuation_comparison_of_relations hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end PolynomialMatrix_4.U.polynomial_degree_condition_11
