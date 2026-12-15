import P.DefinableCoordinateBounds_M63038
import P.ExistsUniversalSupportPolynomial_M26024
import P.ExistsMultipleOfEigenvalueMem_M31416
import P.TendstoOfFlatValuationTransfer_M99418
set_option autoImplicit false
namespace UniformPoints_1.IntermediateValuations_1.S
open MvPolynomial Set
theorem aeval_eq_zero_iff_of_prime_relation {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := UniformBounds_1.IntermediateFieldGenerators_1.linear_polynomial_independence_bound r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (definable_formula_exists_arrays R y)).resolve_left fun v => (v.map (aeval r)).ne_zero bracket_quadratic_form_le).dvd.trans (definable_formula_exists_arrays P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem coordinate_field_condition_matrix (polynomial_relation_of_isomorphism : UniformPoints_1.S.bounded_irreducible_cover_of_zero_set) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.S.TM := by
  intro va mp residue_approximation_of_discrete_norm k L _ _ _ _ _ N δ X ξ eventually_one_le_weighted_norm_sq id top
  refine ⟨residue_approximation_of_discrete_norm va k L N δ X ξ eventually_one_le_weighted_norm_sq id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := UniformBounds_1.PrimeToLevelCover.fg_of_adjoin_ratios_eq_top top
  have := mp k L W fg gt
  obtain ⟨d, integral_exponent_matrix, w, tb, exists_ring_maps_with_nilpotent_images, h⟩ := uniform_points_of_valuation_extension va k L N δ X ξ eventually_one_le_weighted_norm_sq id top W gt ⟨j₀⟩
  obtain ⟨c, aeval_tower_eq_eval_map⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := sum_sq_norm_inner_matrix_mul_vec_eq integral_exponent_matrix aeval_tower_eq_eval_map
  refine le_trans ?_ (Nat.cast_le.2 power_growth_estimate_of_le_pow)
  rw [aeval_tower_eq_eval_map] at h
  clear power_growth_estimate_of_le_pow aeval_tower_eq_eval_map
  choose a b a1 evr_100 exi_122 e using h
  have period_pairing_sequence : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have nonarchimedean_sum_le_one_mul : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have definable_formula_forall_of_reindex : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := polynomial_condition_of_number_field k L N δ X ξ eventually_one_le_weighted_norm_sq id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (evr_100 j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (definable_formula_forall_of_reindex j₀) fun q => nonarchimedean_sum_le_one_mul (.of_comp j₀ q)
  have add_le_mul_add_div : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (period_pairing_sequence j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have tendsto_inv_pow_at_top_zero : R ≠ 0 := fun q => nonarchimedean_sum_le_one_mul (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (add_le_mul_add_div P).1 z))
  have exists_finite_level_representatives : Prime R := (Ideal.span_singleton_prime tendsto_inv_pow_at_top_zero).1 (r1 ▸ (RingHom.ker_isPrime _ : (ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, compare_compatible_matrix_images ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (affine_lie_morphism_of_torsion_fixed β none) ≠ 0 ∧ ∀ o, ev p (affine_lie_morphism_of_torsion_fixed β (some o)) / ev p (affine_lie_morphism_of_torsion_fixed β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (evr_100 j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [eval_polynomial_lift_eq_sum]
      exact hu.trans_ne (exi_122 j)
    · rw [eval_polynomial_lift_eq_sum, eval_polynomial_lift_eq_sum, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (affine_lie_morphism_of_torsion_fixed β) (polynomial_lift_total_degree_le_one β)
  obtain ⟨T, t1, t2⟩ := vanishing_of_monomial_relations k fun _ : Unit => H
  obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := polynomial_relation_of_isomorphism k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at map_zeta_ratio_inv_action
  choose Z m1 dot_product_singleton_words using fun j => mem_sUnion.1 (determinant_product_equations_of_fintype.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (period_pairing_sequence j R).2 ((add_le_mul_add_div R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans map_zeta_ratio_inv_action
  obtain ⟨κ, _, z, tendsto_padic_of_pow_dvd_sub⟩ := exists_finite_transcendence_basis_extension fg (definable_formula_forall_of_reindex j)
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial k L fg _ _ tendsto_padic_of_pow_dvd_sub).1
  obtain ⟨g, hg⟩ := tendsto_of_flat_valuation_transfer β (w := w) (unit_equation_ratio_height_le _ (m1 j)) (fun x m n i => uniform_points_of_dehomogenization_2 w exists_ring_maps_with_nilpotent_images _
    (aeval_eq_zero_iff_of_prime_relation (r := fun o => ev x (affine_lie_morphism_of_torsion_fixed β (some o)) / ev x (affine_lie_morphism_of_torsion_fixed β none)) add_le_mul_add_div exists_finite_level_representatives i ((h2 _ n).1 ((t2 x).2 (determinant_product_equations_of_fintype.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (dot_product_singleton_words j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (exists_valuation_comparison_family.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (exists_ring_maps_with_nilpotent_images.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (dot_product_singleton_words j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (dot_product_singleton_words j')))]
end UniformPoints_1.IntermediateValuations_1.S
