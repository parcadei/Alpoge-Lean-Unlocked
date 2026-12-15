import P.IterateGrowthBounds_M33989
import P.ExistsRootReflectionMatrix_M54842
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.PolynomialRelations.W
open MvPolynomial IntermediateField Set UniformPoints_1.ProjectiveRelations
open UniformBounds_1 (ht)
open ValuedFieldExtensions_6 (sup_coordinate_valuation)
open UniformPoints_1.W (has_normalized_inverse_data E)
theorem iterated_growth_bound_5 {b c : ℕ → ℕ} {p q s a : ℕ} (valuation_det_le_of_span : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    has_normalized_inverse_data 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : has_normalized_inverse_data 7 (0 + 1 + 1 + 1) s a := e ▸ has_normalized_inverse_data.add (has_normalized_inverse_data.add has_normalized_inverse_data.measure_singleton_eq_zero has_normalized_inverse_data.measure_singleton_eq_zero) (has_normalized_inverse_data.mul (has_normalized_inverse_data.resolution_step_of_smooth has_normalized_inverse_data.measure_singleton_eq_zero) (has_normalized_inverse_data.pow has_normalized_inverse_data.measure_singleton_eq_zero has_normalized_inverse_data.measure_singleton_eq_zero))
  exact has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.mul (has_normalized_inverse_data.mono (has_normalized_inverse_data.resolution_step_of_smooth h) (by omega)) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (cc _) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (valuation_det_le_of_span _) (has_normalized_inverse_data.mono h (by omega)))))
theorem transcendence_under_algebraic_extension (linear_dependence_of_minpoly_degree_bound : UniformPoints_1.W.valuation_extension_condition_17) (con : UniformPoints_1.W.period_tuple_condition) (exists_injective_aeval_in_adjoin : UniformPoints_1.subst_hom_valuation_extension) (etale_multiplicity_eq_mul : UniformPoints_1.substitution_valuation_extension_condition) (has_deriv_at_analytic_curve : UniformPoints_1.projective_box_power_comparison_1) (lie : UniformPoints_1.valuation_ring_condition_of_equal_heights) (exists_bounded_specializations : UniformPoints_1.projective_box_power_comparison) (ideal_tuple_iff : UniformPoints_1.coeff_mem_adjoin_and_nonzero_criterion) : UniformPoints_1.W.integer_matrix_family_condition := by
  obtain ⟨c₁, k₁, linear_dependence_of_minpoly_degree_bound⟩ := linear_dependence_of_minpoly_degree_bound
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => has_normalized_inverse_data.mono (iterated_growth_bound_5 k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, definable_formula_forall_of_reindex, distinguished_filtration, hh, int⟩ := exists_injective_aeval_in_adjoin k K (Fin M) x
  have tb := exists_integer_basis_of_coeff_bound definable_formula_forall_of_reindex top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrank_adjoin_le_of_correspondence tb top distinguished_filtration hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, Non_101, hN⟩ := etale_multiplicity_eq_mul k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => valuation_le_of_coeff_le fun α => (valuation_coeff_const_monomial_le _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds_1.log_height_le_of_comparison x O _).trans_eq (by simp)
  replace Non_101 : N.totalDegree ≤ f s := Non_101.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using linear_dependence_of_minpoly_degree_bound (f s) k _ _ _ N cd Non_101
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => exists_weighted_enumeration (Sc δ)
  have h_loc_19234 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    definable_formula_forall_of_reindex.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), CanonicalAnticommutationRelations k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      CanonicalAnticommutationRelations k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, upper_half_plane_twist⟩ := exists_bounded_integral_realization (hU i).2
    rw [← hμ] at upper_half_plane_twist
    obtain ⟨δ, dg⟩ := (ideal_tuple_iff k K fg _ ac ne _ y tb _).2.1 (lattice_combination_ne_zero (hU i).1)
    rw [← upper_half_plane_twist] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_primitive_residue_multiple h_loc_19234 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans Non_101)⟩, r), matrix_relation_of_modular_compatibility h_loc_19234 hN (im δ').le
      (fun x x' => has_deriv_at_analytic_curve k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, weighted_polynomial_degree, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, weighted_polynomial_degree, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact weighted_polynomial_degree.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, weighted_polynomial_degree, g, fun J => ?_⟩
  obtain ⟨φ, base_change_morphism, h⟩ := hg J
  refine ⟨φ, base_change_morphism, fun O b pd => ?_⟩
  have valuation_bound_of_total_degree := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O valuation_bound_of_total_degree
  rwa [polynomial_norm_pow exists_bounded_specializations, polynomial_norm_pow exists_bounded_specializations, gauss_norm_linear, gauss_norm_linear, ← hh O valuation_bound_of_total_degree.1] at this
end UniformPoints_1.PolynomialRelations.W
