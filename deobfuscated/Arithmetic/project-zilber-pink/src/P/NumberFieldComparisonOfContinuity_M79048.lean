import P.AdditionFormulaDerivatives_M36306
import P.ExistsSimultaneousValuationWitness_M65830
import P.FiniteConjugatesOfIntegralTuple_M14735

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.PolynomialValuations
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.ValuedFieldIntegration finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
open PolynomialMethods.analytic_descent_1 (PadicComplexValuation)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem valuation_estimate_of_convex_parametrization (hm : valuation_approximation_condition_2) (number_field_evaluation_estimate : PolynomialMethods.analytic_descent_1.eval_zero_set_volume_zero) (hz : complex_valuation_condition C ζ) (m : ℕ) (G : ConvexEquivariantParametrization (Option (Option (Fin (C.r 3))))) {Z : ℕ} (definable_vector_combination : PolynomialMatrix_4.ContainsSpecialLinear_1 Z)
    (l1 : G.n ≤ Z) (exists_square_decomposition_of_quartic : G.M ≤ Z) (exi_119 : m ≤ Z) (exists_affine_fourth_power_repr : C.r 3 ≤ Z) (int : ∀ i, PolynomialMethods.analytic_descent_1.WeightedIrreducibilityBounds G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = graded_coordinate_value C ζ c₀ x o) : ∀ Y (Λ : Σ l, iterated_ratio_closure C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ PolynomialMatrix_4.E 1 (PolynomialMatrix_4.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : divisor_section_space_1 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = graded_coordinate_value C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← map_aeval_of_commuting_algebra_maps, e, map_zero]
  obtain ⟨q, hq, eq⟩ := PolynomialMethods.analytic_descent_1.exists_bounded_common_annihilator definable_vector_combination ((Fintype.card_fin _).trans_le exists_affine_fourth_power_repr) fun c => int (some (some c))
  replace number_field_evaluation_estimate := number_field_evaluation_estimate G.n Z definable_vector_combination l1
  have evr_100 : PolynomialMatrix_4.E 1 Z ≤ PolynomialMatrix_4.E 2 Z := PolynomialMatrix_4.up le_rfl
  have blm_100 : G.n ^ G.n + (m + 2) ≤ PolynomialMatrix_4.E 1 Z := PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination
  have def_100 := PolynomialMatrix_4.le_expansion 1 Z
  replace definable_vector_combination := definable_vector_combination.E 2
  generalize PolynomialMatrix_4.E 2 Z = c2 at number_field_evaluation_estimate evr_100 definable_vector_combination ⊢
  generalize PolynomialMatrix_4.E 1 Z = c1 at hq evr_100 blm_100 def_100
  have y := ((PadicComplexValuation.analytic_at_matrix_of (X := c2)).add (PadicComplexValuation.const c1)).add (PadicComplexValuation.const G.M)
  have he := ((PadicComplexValuation.const (X := c2) G.M).add ((PadicComplexValuation.analytic_at_matrix_of.mul PadicComplexValuation.analytic_at_matrix_of).mul ((((PadicComplexValuation.const (X := c2) (m + 2)).add (y.definable_coordinate_bounds.definable_coordinate_bounds.add (PadicComplexValuation.const 1))).add
    ((((((PadicComplexValuation.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex definable_vector_combination
  clear evr_100 blm_100 def_100 l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := exists_polynomial_valuation_lift Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := bounded_integer_family_estimate G.bas (Y := Y + c1 + G.M) (polynomial_valuation_bound_mono hq' (by omega)) (polynomial_valuation_bound_mono hq (by omega)) G.pos
    (padic_conjugate_estimate Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(finite_place_sum.exists_complex_lattice_realization i).mono (by omega) (one_le_two_pow_1 _), mem_matrix_submodule _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ definable_coordinate_bounds Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have exists_homogeneous_polynomial_over_algebra : ∀ a, V a ∈ divisor_section_space_1 G.x := fun a => mem_section_of_nat_mul_mem (pow_pos G.pos (definable_coordinate_bounds Y')) (mem_field_of_mem_valuation_set (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : divisor_section_space_1 G.x →+* ℂ) a b, val φ (G.M ^ definable_coordinate_bounds Y' * (V a - V b)) = G.M ^ definable_coordinate_bounds Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [residue_congr_mul φ (pow_mem (natCast_mem _ _) _) (sub_mem (exists_homogeneous_polynomial_over_algebra a) (exists_homogeneous_polynomial_over_algebra b)), valuation_bound_of_curve_expansion φ (natCast_mem _ _), val_nat_cast,
      val_sub_1 φ (exists_homogeneous_polynomial_over_algebra a) (exists_homogeneous_polynomial_over_algebra b)]
  have sp := fun x a b => spec (x := x) (A := divisor_section_space_1 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (definable_coordinate_bounds (definable_coordinate_bounds Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (mem_valuation_subring_of_over G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ definable_coordinate_bounds Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : mem_valuation_subring_of_over G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (number_field_evaluation_estimate G.K G.x (Fin m) (fun a => G.M ^ definable_coordinate_bounds Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => bounded_algebraic_integer_mono ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((adjoin_finrank_le_card G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have partial_derivative_relations : ∀ (φ : divisor_section_space_1 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← place_aeval φ G.matrix_relation_of_mem, e, place_val_zero]
    obtain ⟨s, hs⟩ := exists_automorphism_of_minpoly_root_1 hz.1 (b := val φ (G.ξ (some none))) (by
      have := partial_derivative_relations φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [map_aeval_of_commuting_algebra_maps, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_comp φ s.toRingHom _).trans hs) (partial_derivative_relations _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.matrix_relation_of_mem _) exists_homogeneous_polynomial_over_algebra c
    by_contra! z
    refine ne (g.1.injective (observable_fiber_injective Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_comp, val_comp, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 power_growth_estimate_of_le_pow using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le Nat.lt_two_pow_self.le (prod_le_two_pow_card_mul n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.matrix_relation_of_mem _) exists_homogeneous_polynomial_over_algebra c
  have matrix_sequence_hom := is_unit_of_common_dvd (dvd_mul_right _ _) u
  have h_iff_61 : ∀ y : mem_valuation_subring_of_over G.x, val φ y ∈ O := fun y => mem_valuation_intersection_iff.1 (valuation_subring_mem_map φ (coordinate_mem_generated _) (mem_field_of_mem_valuation_set y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.cont_diff_and_polynomial_of_linear_generators i
    refine mem_atlas_of_linear_generators matrix_sequence_hom ?_
    rw [← val_nat_cast φ, ← residue_congr_mul φ (natCast_mem _ _) (coordinate_mem_generated _ i), ← hf]
    exact (place_aeval φ G.matrix_relation_of_mem f).symm ▸ aeval_mem_of_integral_coeffs O d f
  let ψ : mem_valuation_subring_of_over G.x →+* O := (φ.comp (Subring.inclusion fun _ => mem_field_of_mem_valuation_set)).codRestrict O fun y => val_of_cross_mul φ (mem_field_of_mem_valuation_set y.2) ▸ h_iff_61 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [val_of_cross_mul φ (mem_field_of_mem_valuation_set y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (power_growth_estimate_of_le_pow (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, matrix_sequence_hom, one_pow, one_mul, hg, hg]
    simpa [iterated_ratio_closure.exists_ring_maps_with_nilpotent_images] using h i))
  rw [SubringClass.coe_natCast, val_nat_cast] at this
  exact this.ne (is_unit_of_common_dvd ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem number_field_comparison_of_continuity : PolynomialMethods.analytic_descent_1.continuous_measure_of_matrix_descent := by
  intro complex_linear_part_basis _ field_tower_derivation_property_of_uniformity number_field_evaluation_estimate eqn hm D C ζ hz m R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero mem_theta_addition_law_iff l Y Λ hY x a c₀ b
  classical
  have definable_vector_combination : PolynomialMatrix_4.ContainsSpecialLinear_1 R := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1
  have exists_integral_commutator_expansion := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ PolynomialMatrix_4.E 1 (PolynomialMatrix_4.E 2 (PolynomialMatrix_4.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -, g⟩ := field_tower_derivation_property_of_uniformity _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x c)⁻¹ (graded_coordinate_value C ζ c₀ x)) 0 R definable_vector_combination
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact exists_integral_commutator_expansion)
    obtain ⟨p, p1, p2, hp⟩ := PolynomialMethods.analytic_descent_1.theta_coordinate_injection_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero map_zeta_ratio_inv_action g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((ClosedProjectiveEmbedding.X none).mul (SiegelGeometry.weighted_degree_sequence_condition.I.polynomial_bounds_prod T fun c => some (some c))).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := valuation_estimate_of_convex_parametrization (c₀ := c₀) hm number_field_evaluation_estimate hz m G (definable_vector_combination.mono map_zeta_ratio_inv_action) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [map_aeval_of_commuting_algebra_maps, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = graded_coordinate_value C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, padic_conjugate_estimate n1 (Nat.pow_le_pow_right (by omega) (PolynomialMatrix_4.bound_mono_right 1 (PolynomialMatrix_4.bound_mono_right 2 determinant_product_equations_of_fintype))), fun O u d t2 =>
      power_growth_estimate_of_le_pow x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (is_integral_adjoin_iff_monic_eval_eq_zero (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 power_growth_estimate_of_le_pow using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, padic_conjugate_estimate (prod_le_two_pow_card_mul n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    power_growth_estimate_of_le_pow ⟨T, t1⟩ O (is_unit_of_common_dvd (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [PolynomialMatrix_4.exp_iterate_add, PolynomialMatrix_4.exp_iterate_add]
  have := PolynomialMatrix_4.le_expansion (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (PolynomialMethods.analytic_descent_1.map_bilinear_expression (definable_vector_combination.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((PolynomialMatrix_4.exp_iterate_add ..).le.trans (complex_linear_part_basis _ R definable_vector_combination (PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination)))
end finite_scale_index.H.PolynomialValuations
