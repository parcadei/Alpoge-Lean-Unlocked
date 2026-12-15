import P.FiniteMatrixBound_M82571
import P.PadicComplexValuation_M67588
import P.ArithmeticValuationConditionHolds_M06449
import P.ExistsQuarticDuplicationMatrix_M08156
import P.ExistsRingModelOfGaloisRatFunc_M70898
import P.ExistsInjectiveMatrixExtension_M74890

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
open finite_scale_index Matrix Finset AckermannBounds_1 K K.P Module IntermediateField
open finite_scale_index.Lie (complex_matrix_function_condition)
open finite_scale_index.Top (BoundedLieFiltration)
open finite_scale_index.LT.M (NormalLevelSubgroup)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining i) x) (l : i ≤ j := by omega) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x := is_dependent_over_set_mono_1 h (s.up l)
theorem exists_bounded_conjugate_cocharacter (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (h' : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) y) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (x * y) := is_dependent_over_set_mono_1 (dependent_mul h h' (exists_rescaled_parameter_bounds (s.definable_vector_combination j))) (s.optional_place_transition j 4)
theorem exi_101 (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (h' : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) y) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (x + y) := is_dependent_over_set_mono_1 (dependent_add_1 h h' (exists_rescaled_parameter_bounds (s.definable_vector_combination j))) (s.optional_place_transition j 4)
theorem cont_diff_at_smul_fderiv_apply {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.arithmetic_function_family_of_intertwining j) (h : ∀ a ∈ t, is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (f a)) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (∑ a ∈ t, f a) :=
  is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 c h) (s.optional_place_transition j 4)
theorem adjoint_conjugate_bracket_coordinates {c : ℤ} (h : |c| ≤ s.arithmetic_function_family_of_intertwining j) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (c : ℂ) := exists_int_eq_coordinate h (exists_rescaled_parameter_bounds (s.definable_vector_combination j))
theorem o153732 {c : ℕ} (h : c ≤ s.arithmetic_function_family_of_intertwining j) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ adjoint_conjugate_bracket_coordinates (by simpa using h)
theorem def_101 : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ o153732 (exists_rescaled_parameter_bounds (s.definable_vector_combination j))
theorem zero_dependent_over_transport : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) (0 : ℂ) := zero_is_dependent (exists_rescaled_parameter_bounds (s.definable_vector_combination j))
theorem exists_subst_hom_preserving_constant (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (h' : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) y) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using exi_101 (up h) (exists_bounded_conjugate_cocharacter (adjoint_conjugate_bracket_coordinates (c := -1) (by simpa using exists_rescaled_parameter_bounds (s.definable_vector_combination j) (k := 1))) h')
theorem optional_place_transition {R : ℕ} (h : is_dependent_over_set R x) : is_dependent_over_set R (star x) := dependent_map (starRingEnd ℂ) h
theorem uniform_points_of_polynomial_relations {n : ℕ} (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining j) x) (c : n ≤ s.arithmetic_function_family_of_intertwining j) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining (j + 1)) (x ^ n) := by
  simpa using is_dependent_over_set_mono_1 (dependent_finset_prod_1 (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.optional_place_transition j 4)
end
variable {F G : Sc} {R : ℕ} {E : BoundedLieFiltration}
theorem fin (h : domain_vector_condition F G) (b : ContainsSpecialLinear_1 R) (j : ℕ) (l : j ≤ 99 := by omega) : (product_coordinate_model_of_automorphic_norm h.1 b).arithmetic_function_family_of_intertwining j ≤ G R := ((product_coordinate_model_of_automorphic_norm h.1 b).up l).trans (h.2 R)
theorem determinant_equations_of_local_bounds (g : GradedFractionGenerators F) (R : ℕ) : A 1 R ≤ F R := generated_subring_le g (j := 1) (n := 1) (by omega) R
theorem lowering_eq_inv_smul_raising.up {R' : ℕ} (h : lowering_eq_inv_smul_raising R E) (l : R ≤ R') : lowering_eq_inv_smul_raising R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, is_dependent_over_set_mono_1 a.2 l⟩)

theorem gen (b : ContainsSpecialLinear_1 R) (h : lowering_eq_inv_smul_raising R E) : ∃ ζ, is_dependent_over_set (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := IntermediateFieldArithmetic_1.number_field_condition_of_arithmetic_valuation ValuedSubfields_1.arithmetic_valuation_condition_holds R {z ∈ E | is_dependent_over_set R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | is_dependent_over_set R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at unit_equation_ratio_height_le four_tuple_coordinates
  have : FiniteDimensional ℚ E := unit_equation_ratio_height_le ▸ adjoin.finiteDimensional determinant_product_equations_of_fintype.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, inferInstance, four_tuple_coordinates.1⟩
theorem exists_level_subgroup_of_basis [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : NormalLevelSubgroup E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem exists_bounded_integer_coordinates_1 {X : ℕ} (K : NormalLevelSubgroup E) (d : K.d ≤ X) (a : valuation_tuple_equivalent X K.a) (b : valuation_tuple_equivalent X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.exists_embedding_linear_combination re ε
  have galois_valuation_estimate : ∀ t z, is_dependent_over_set X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (ValuedSubfields_1.arithmetic_valuation_condition_holds X _ (dependent_map (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have valuation_det_le_of_span : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact galois_valuation_estimate t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have is_compatible_lie_extension : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ exists_uniform_valuation_bound_of_is_algebraic X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (reduced_gram_coordinate_bound X))
    have v : ((exists_uniform_valuation_bound_of_is_algebraic X : ℝ) + 2) * (exists_uniform_valuation_bound_of_is_algebraic X + 2) ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic X) := by exact_mod_cast reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos is_compatible_lie_extension] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((valuation_det_le_of_span k).trans (by linarith : _ ≤ (exists_uniform_valuation_bound_of_is_algebraic X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (galois_valuation_estimate t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : GradedFractionGenerators F) (lin : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) {j : ℕ} (h : lowering_eq_inv_smul_raising ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining j) E)
include lin h
theorem exists_map_of_projective_relations : ∃ K : NormalLevelSubgroup E, K.d ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 3) ∧ valuation_tuple_equivalent ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 3)) K.a ∧ valuation_tuple_equivalent ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 3)) K.b := by
  classical
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl, _, four_tuple_coordinates⟩ := gen ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination j) h
  have l : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining j) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 1) := (determinant_equations_of_local_bounds g _).trans ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth j).ge
  let p := adjoin.powerBasis (K := ℚ) determinant_product_equations_of_fintype.tower_top
  obtain ⟨K, d, a⟩ := exists_level_subgroup_of_basis (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (four_tuple_coordinates.trans l)
  replace a : valuation_tuple_equivalent ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (uniform_points_of_polynomial_relations (is_dependent_over_set_mono_1 map_zeta_ratio_inv_action l) (i.2.le.trans (four_tuple_coordinates.trans l)))
  refine ⟨K, d.trans (product_coordinate_model_of_automorphic_norm g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (product_coordinate_model_of_automorphic_norm g b).up)) (fun l t => dependent_map (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [def_101, zero_dependent_over_transport]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.polynomial_expression_bound_map_of_monomials y k
  replace mixed_anticommutator_eq_scaled_delta : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun mixed_anticommutator_eq_scaled_delta
  simp only [mixed_anticommutator_eq_scaled_delta, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth (j + 2)).symm ▸ dependent_of_injective_map (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem root_weight_of_positive_form (K : NormalLevelSubgroup E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := exists_map_of_projective_relations g lin b h
  choose c hc using fun t => K.local_orbit_comparison (K'.s t)
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_bounded_integer_coordinates_1 K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, cont_diff_at_smul_fderiv_apply (by simpa using d.trans (product_coordinate_model_of_automorphic_norm g b).up) fun k _ => exists_bounded_conjugate_cocharacter (adjoint_conjugate_bracket_coordinates ((bracket_quadratic_form_le k).trans (Int.ofNat_le.2 ((product_coordinate_model_of_automorphic_norm g b).optional_place_transition _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.local_orbit_comparison (K.s t)
  obtain rfl : t = c u := NormalLevelSubgroup.paired_splitting_comparison fun x v => (e x v).trans (hc u x v)
  have := definable_formula_exists_arrays u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : complex_matrix_function_condition E)
include cm
theorem partial_derivative_relations (E' : BoundedLieFiltration) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : lowering_eq_inv_smul_raising ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := exists_map_of_projective_relations g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.mem_extended_matrix_subspace_1 cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, exi_101 (a k) (optional_place_transition (a k))⟩)
theorem height_data_reindex : ∃ θ ∈ E, is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → LT.A.PadicComplexValuation E σ ρ) ∧
    ∃ T : Finset InvariantTensorStabilizer, #T ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 7) ∧ (∀ ρ : InvariantTensorStabilizer, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.exists_real_subfield E
  have h' := partial_derivative_relations g lin b h cm E' e
  obtain ⟨K, d, -⟩ := exists_map_of_projective_relations g lin b h'
  obtain ⟨θ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -⟩ := gen ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination _) h'
  have m : θ ∈ E' := unit_equation_ratio_height_le ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (unit_equation_ratio_height_le.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (is_dependent_over_set_mono_1 map_zeta_ratio_inv_action ((determinant_equations_of_local_bounds g _).trans ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth _).ge)), determinant_product_equations_of_fintype, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.local_orbit_comparison ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (NormalLevelSubgroup.paired_splitting_comparison (k _ _ w))
theorem exists_primitive_residue_multiple : ∃ α ∈ E, is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : InvariantTensorStabilizer, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := exists_map_of_projective_relations g lin b h
  obtain ⟨θ, h_le_4518, h_loc_18791, -, h_loc_8123, h_arg_12306, -⟩ := height_data_reindex g lin b h cm
  have cont_diff_at_smul_fderiv_apply := fun x => LT.A.mem_extended_matrix_subspace_1 cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ is_dependent_over_set ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (cont_diff_at_smul_fderiv_apply _ (K.mem k).1), by simp, exists_subst_hom_preserving_constant (a k) (optional_place_transition (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem h_le_4518 (_root_.natCast_mem E N)), exists_bounded_conjugate_cocharacter (up d3) (exi_101 h_loc_18791 (o153732 ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((mat_101 d d).trans (((product_coordinate_model_of_automorphic_norm g b).optional_place_transition _ 1).trans (product_coordinate_model_of_automorphic_norm g b).up))))), by simp [d2, h_loc_8123], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.local_orbit_comparison σ) (K.local_orbit_comparison τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ h_le_4518, ← p' δ d1, ← p' θ h_le_4518, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := h_arg_12306 σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (cont_diff_at_smul_fderiv_apply x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (cont_diff_at_smul_fderiv_apply x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem normal_level_subgroup_jump (h : domain_vector_condition F G) (lin : intermediate_field_elimination_condition_1 F) : prime_power_window_extension_condition G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : lowering_eq_inv_smul_raising ((product_coordinate_model_of_automorphic_norm h.1 b).arithmetic_function_family_of_intertwining 0) E := u
  refine ⟨f, d.trans ((determinant_equations_of_local_bounds h.1 R).trans (fin h b 1)), (exists_map_of_projective_relations h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => is_dependent_over_set_mono_1 (k.2.1 i) (fin h b _),
    fun i => is_dependent_over_set_mono_1 (k.2.2 i) (fin h b _)⟩, fun K w p q => (root_weight_of_positive_form h.1 lin b u K w p q).imp fun x k => ⟨k.1, is_dependent_over_set_mono_1 k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => lowering_eq_inv_smul_raising.up (partial_derivative_relations h.1 lin b u cm E' e) (fin h b _), (exists_primitive_residue_multiple h.1 lin b u cm).imp fun x k => ⟨k.1, is_dependent_over_set_mono_1 k.2.1 (fin h b _), k.2.2⟩,
      (height_data_reindex h.1 lin b u cm).imp fun x ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, T, card_orthogonal_set_le, differential_generating_system_seven⟩ => ⟨shifted_commutator_sandwich_eq_zero, is_dependent_over_set_mono_1 mul_106 (fin h b _), ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, T, card_orthogonal_set_le.trans (fin h b _), differential_generating_system_seven⟩⟩⟩

theorem scalar_tower_of_partial_relations : finite_matrix_bound := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.dyadic_weighted_fiber_estimate] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, zero_is_dependent (exists_rescaled_parameter_bounds b)]
  · rw [of_apply]; split_ifs; exacts [v _, zero_is_dependent (exists_rescaled_parameter_bounds b)]
end PolynomialMethods.prime_finset_condition_6.mv_polynomial_derivative_bound
