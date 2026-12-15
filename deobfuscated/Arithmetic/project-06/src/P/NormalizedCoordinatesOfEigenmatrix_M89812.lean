module
public import P.ExistsUniformTraceBound_M35499
public import P.DerivationFinsetProd_M71879

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace PrimeValuations.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : residue_ring_mod_nat p}

theorem normalized_coordinates_of_eigenmatrix {h : residue_ring_mod_nat p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : NormalizedWeightCoordinates φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [exists_uniform_residue_bound, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem bounded_correspondence_comparison {P Q Q' : DifferentialGeneratingSystem} {σ σ' : ℂ ≃+* ℂ} {M M' : residue_ring_mod_nat p} {X X' : matrix_degree_condition_1} (cm : WithoutComplexMultiplication_1 P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : admissible_field_set p P.τ) (r : Bou_100 σ P Q p M) (r' : Bou_100 σ' P Q' p M') (a : satisfies_hypersurface_equations X) (a' : satisfies_hypersurface_equations X')
    (b : PrescribedLocalFactors X P.τ Q.τ) (b' : PrescribedLocalFactors X' P.τ Q'.τ) (t : coordinate_specialization_condition φ (M⁻¹ * dist_le_of_rare_residue_error p X) X.det)
    (t' : coordinate_specialization_condition φ (M'⁻¹ * dist_le_of_rare_residue_error p X') X'.det) (e : X'.det = X.det) :
    modular_discriminant Q'.τ = modular_discriminant Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → preserves_edge_data (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := exists_rescaled_parameter_bounds hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, map_modular_discriminant r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', map_modular_discriminant r'⟩⟩) (D.hypersurface_adjugate a) a' (off_diag_pair_le_neg_one b) b' (e.trans D.det_adjugate_eq_det.symm) (by
      rw [D.det_adjugate_eq_det]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [reduce_prime_pow_mul, residue_transform_adjugate, ← mul_nonsing_inv_cancel_left M (dist_le_of_rare_residue_error p X) u, ← mul_nonsing_inv_cancel_left M' (dist_le_of_rare_residue_error p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.j_invariant_eq_lambda (g2 ▸ prescribed_local_factors_smul_2 g Q.τ) g.2).symm, fun h4 abv_100 => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.det_adjugate_eq_det, smul_mul_assoc] using this)
  obtain ⟨R, maximal_valuation_difference, coordinate_valuation_1, indexed_polynomial_parameter_condition, hR⟩ := adjoin_generator_comparison hp.one_lt r' g2
  obtain rfl := ext_of_tau_and_invariants (D.without_cm_of_prescribed_local_factors_1 cm b) maximal_valuation_difference (coordinate_valuation_1.trans h4) (indexed_polynomial_parameter_condition.trans abv_100)
  have k := bounded_correspondence_trans (hR p M' hp.one_lt r') (inverse_bounded_correspondence r)
  have y : M⁻¹ * (dist_le_of_rare_residue_error p g.1.adjugate * M') * (M'⁻¹ * dist_le_of_rare_residue_error p X') = M⁻¹ * dist_le_of_rare_residue_error p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← reduce_prime_pow_mul, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * dist_le_of_rare_residue_error p X' ≠ 0 := fun z => D.reduced_periods_ne_zero (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (dist_le_of_rare_residue_error p X') u', z, mul_zero])
  have dt : (M'⁻¹ * dist_le_of_rare_residue_error p X').det = M'⁻¹.det * X.det := by rw [det_mul, det_approx_eq, e]
  generalize M⁻¹ * (dist_le_of_rare_residue_error p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * dist_le_of_rare_residue_error p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : NormalizedWeightCoordinates φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.exists_spanning_families_of_power_bound n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.saturated_cancel_polynomial_smul d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine normalized_coordinates_of_eigenmatrix (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem modular_complexity_of_degree_bound (I : elliptic_descent_condition) (analytic_germ_over : dedekind_weierstrass_condition_5) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : DifferentialGeneratingSystem} {j : K}
    (hj : ι j = modular_discriminant P.τ) (st : ComplexityInterpretation ι P.τ φ) (c : admissible_field_set p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ preserves_edge_data σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → DifferentialGeneratingSystem) (M : (K →+* ℂ) → residue_ring_mod_nat p) (X : (K →+* ℂ) → matrix_degree_condition_1)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, Bou_100 (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬PrescribedLocalFactors Y P.τ (Q e).τ) ∨ satisfies_hypersurface_equations (X e) ∧ PrescribedLocalFactors (X e) P.τ (Q e).τ) :
    ∑ e, (if PrescribedLocalFactors (X e) P.τ (Q e).τ ∧ coordinate_specialization_condition φ ((M e)⁻¹ * dist_le_of_rare_residue_error p (X e)) (X e).det then
      (coefficient_bound_of_algebraic_independence p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, PrescribedLocalFactors Y P.τ (Q e).τ → satisfies_hypersurface_equations (X e) ∧ PrescribedLocalFactors (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have map_mul_epsilon_eq : ∀ e, modular_discriminant (Q e).τ = e j := fun e => by rw [← map_modular_discriminant (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => PrescribedLocalFactors (X e) P.τ (Q e).τ).image fun e => coefficient_bound_of_algebraic_independence p (X e)
  have adjoin_bound_of_polynomial_relation : ∀ Y : matrix_degree_condition_1, coefficient_bound_of_algebraic_independence p Y.adjugate = coefficient_bound_of_algebraic_independence p Y := fun Y => by rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, D.det_adjugate_eq_det]
  have cl : ∀ e e', PrescribedLocalFactors (X e) P.τ (Q e).τ → PrescribedLocalFactors (X e') P.τ (Q e').τ → Squarefree (coefficient_bound_of_algebraic_independence p (X e)) ∧
      coefficient_bound_of_algebraic_independence p (X e) * coefficient_bound_of_algebraic_independence p (X e') / (coefficient_bound_of_algebraic_independence p (X e)).gcd (coefficient_bound_of_algebraic_independence p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := D.exists_hypersurface_with_local_factors (prescribed_local_factors_mul_1 b' (off_diag_pair_le_neg_one b))
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, map_modular_discriminant (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, map_modular_discriminant (hr e')⟩⟩) (D.hypersurface_adjugate (pr e _ b).1) (pr e' _ b').1 map_zeta_ratio_inv_action
      (off_diag_pair_le_neg_one b) b' determinant_product_equations_of_fintype
    rw [adjoin_bound_of_polynomial_relation] at bracket_quadratic_form_le definable_formula_exists_arrays
    refine ⟨bracket_quadratic_form_le, ?_⟩
    rw [← definable_formula_exists_arrays, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero bracket_quadratic_form_le.ne_zero)) 2)]
    obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.without_cm_of_prescribed_local_factors_1 st.cm b) determinant_product_equations_of_fintype (map_modular_discriminant (inverse_bounded_correspondence (hr e))) (by rw [map_mul_epsilon_eq, map_mul_epsilon_eq]; rfl)
    obtain ⟨x1, deformed_anticommutator⟩ := pr _ _ mixed_anticommutator_eq_scaled_delta
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, deformed_anticommutator⟩, ?_⟩
    rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, ← y2, Int.dvd_antisymm deformed_anticommutator.1.le mixed_anticommutator_eq_scaled_delta.1.le (D.det_dvd_delta st.cm x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta) (D.det_dvd_delta st.cm (h_le_4472 map_zeta_ratio_inv_action) mixed_anticommutator_eq_scaled_delta deformed_anticommutator)]
  have h1 := analytic_germ_over s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' lie_bracket_eq_zero_of_ne =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 lie_bracket_eq_zero_of_ne).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have log_height_ratio_le : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (PrescribedLocalFactors (X e) P.τ (Q e).τ ∧
      coordinate_specialization_condition φ ((M e)⁻¹ * dist_le_of_rare_residue_error p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (lie_bracket_eq_zero_of_ne : e' ∈ F) => bounded_correspondence_comparison st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' lie_bracket_eq_zero_of_ne).1.1).1 (h e he).1.1 (h e' lie_bracket_eq_zero_of_ne).1.1 (h e he).1.2 (h e' lie_bracket_eq_zero_of_ne).1.2
      ((h e' lie_bracket_eq_zero_of_ne).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (modular_discriminant (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (modular_discriminant (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' lie_bracket_eq_zero_of_ne e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← j_invariant_eq_lambda, ← modular_discriminant_sub_eq_sq]
    · ext x
      have := (hf _).2 ((k e he e' lie_bracket_eq_zero_of_ne).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => coefficient_bound_of_algebraic_independence p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (log_height_ratio_le _ (p * a) fun e he => ?_) (log_height_ratio_le _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end PrimeValuations.H
