import P.ExistsBoundedIntegralRealization_M74948
import P.FiniteIndexSpanConditionMono_M00333

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (arithmetic_lie_lift OrthogonalMatrixSplitting complex_vector_height definable_coordinate_bounds ht TorusCoordinateRealization integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (period_endomorphism_algebra pairing_condition_of_abs_det_le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem coordinate_vector_height_bound (h0 : integral_differential_tensor_lattice) {κ : Type} [Fintype κ] {k : galois_equivariant_correspondence_growth.Equ_100} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = definable_coordinate_bounds x i) : 0 ≤ ht y ∧ complex_vector_height (definable_coordinate_bounds x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (definable_coordinate_bounds x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem torus_coordinate_action (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) {M : ℕ} {𝒯} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) : ∃ a : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : galois_equivariant_correspondence_growth.Equ_100) [NumberField k]
    y (γ : GermExpressionBound (g + r)) (X : ℕ), TorusCoordinateRealization M T k y → laurent_series_compatible γ → arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', witt_coordinate_height_condition M (arithmeticAction_1 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, local_congruence_of_intertwining⟩ := combine_algebra_blocks.mono
  refine ⟨e + 2 * Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M), fun T k _ y γ X ⟨hT, rational_box_approximation_of_definable_1, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, local_congruence_of_intertwining⟩ := local_congruence_of_intertwining γ hγ
  obtain ⟨s, -, local_congruence_of_intertwining⟩ := local_congruence_of_intertwining T hT
  replace local_congruence_of_intertwining : ∀ i, ∃ j, co M (arithmeticAction_1 γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← local_congruence_of_intertwining, Equiv.apply_symm_apply]⟩
  choose ρ local_congruence_of_intertwining using local_congruence_of_intertwining
  obtain ⟨c, hc⟩ := (combine_algebra_blocks.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (local_congruence_of_intertwining _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (arithmeticAction_1 γ.1 T) i / co M (arithmeticAction_1 γ.1 T) j = ζ (ρ i) / ζ (ρ j) * definable_coordinate_bounds (co M T) (ρ i, ρ j) := fun i j => by
    rw [local_congruence_of_intertwining, local_congruence_of_intertwining, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, definable_coordinate_bounds]
  obtain ⟨k', _, le, hz, d⟩ := exists_extension_containing_root k e0
  have : NeZero e := ⟨e0.ne'⟩
  have adjoint_conjugate_bracket_coordinates : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (ex_one_div_is_primitive_root e0).eq_pow_of_pow_eq_one (map_zeta_ratio_inv_action j)
    exact h ▸ pow_mem hz i
  have rk : ArithmeticProjectorData k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨frame_residual, b⟩ := coordinate_vector_height_bound h0 ne hy
  have blm_100 := ((h1.1 _ _ (definable_coordinate_bounds (co M (arithmeticAction_1 γ.1 T))) _ 0 (root_value_le_of_monic fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, map_zeta_ratio_inv_action, map_zeta_ratio_inv_action, div_one], q p.1 p.2⟩)).2 (parametric_data_of_nonzero h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨frame_residual, k', hT', inferInstance, le rational_box_approximation_of_definable_1, fun i j => q i j ▸ mul_mem (div_mem (adjoint_conjugate_bracket_coordinates _) (adjoint_conjugate_bracket_coordinates _)) (le (rk _ _)), ?_⟩
  push_cast at blm_100 ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M))
  have projection_eq_of_bracket_eq_zero := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 projection_eq_of_bracket_eq_zero b blm_100 d frame_residual hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 frame_residual,
    mul_nonneg p2 frame_residual, mul_nonneg p1 projection_eq_of_bracket_eq_zero, mul_nonneg p2 projection_eq_of_bracket_eq_zero]

theorem transpose_symplectic_mul_entry_bound {p q : is_admissible_matrix.is_projective_tensor_power g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (power_series_order_ideal g) ^ 2 * (a * b) :=
  (abs_dot_product_le_card_mul (f := (pᵀ * J (Fin g) ℝ) i) (fun l => abs_dot_product_le_card_mul (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem projective_realization_re_bound {c : ℝ} {T : WittCoordinateLift (g + r)} (h : period_matrix_bound_3 c T) {q p : ℕ} (q0 : 0 < q) {v : is_admissible_matrix.is_projective_tensor_power g r ℤ} (wed_100 : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(exists_bounded_homogeneous_matrix T (projective_realization_bound q v) i j).re| ≤ (1 + Fintype.card (power_series_order_ideal g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |exists_positive_trace_ratio (projective_realization_bound q v) i j| ≤ p := fun i j => by
    rw [show exists_positive_trace_ratio (projective_realization_bound q v) i j = (q : ℝ)⁻¹ * v i j by simp [exists_positive_trace_ratio, projective_realization_bound], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast wed_100 i j)
  have a1 := abs_le.1 (transpose_symplectic_mul_entry_bound b h.2.2.1 i j)
  have a2 := abs_le.1 (transpose_symplectic_mul_entry_bound h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (exists_bounded_homogeneous_matrix T (projective_realization_bound q v) i j).re = (is_semisimple_ad_of_commuting T i j).re + 2⁻¹ * (((elliptic_quotient_parameter T)ᵀ * J (Fin g) ℝ * exists_positive_trace_ratio (projective_realization_bound q v)) i j -
    ((exists_positive_trace_ratio (projective_realization_bound q v))ᵀ * J (Fin g) ℝ * elliptic_quotient_parameter T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem finite_index_span_mono_1 {U : Submodule ℚ (upper_half_plane_relation g ℚ)} {X : ℝ} {Y : ℕ} (h : MatrixSubmoduleGeometry.projective_point_field_condition (U : Set (upper_half_plane_relation g ℚ)) X) (le : X ≤ Y) : finite_index_span_condition U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem polynomial_expression_bound_of_action (x : Ext) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {N : ℕ}
    (h : finite_index_span_condition (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 T)).toSubmodule N) : PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, dot_product_singleton_words, -, -, core_condition_22, linear_independence_eq, -⟩, -⟩ := x
  have exists_coordinate_slice_degree_lt_three := ((dot_product_singleton_words g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det exists_coordinate_slice_degree_lt_three.1
  have c := normalizer_inter_integral_realization core_condition_22 linear_independence_eq exists_coordinate_slice_degree_lt_three ((linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((linear_independence_eq g r _ (linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three).1).2.2.2 (arithmetic_lie_lift ⊥ (arithmeticAction_1 γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← finite_place_chordal_distance_properties.T.germ_value_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact finite_place_chordal_distance_properties.T.extension_map_one)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 from finite_place_chordal_distance_properties.T.extension_map_one, one_mul, mul_one]
    exact h.2

theorem number_field_matrix_criterion_3 : arithmetic_matrix_compatibility_1 := by
  intro x h0 h1 number_field_condition_18 beta c2 exists_residue_relation_for_swap_matrix extension_submodule_condition submodule_condition_2 eva_110 g
  have f := x.fr
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, -, core_condition_22, linear_independence_eq, -⟩ := x.scaled_det_eq_of_mem_span
  obtain ⟨c, c0, red⟩ := f.valuation_reduction_2 g
  refine backward_orbit_mono (polynomial_backward_orbit_and (polynomial_backward_orbit_and (eva_110 g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨eva_110, beta⟩, c', 𝒯, g_of_lefschetz_and_symmetric_operators⟩ r
  obtain ⟨a, pr⟩ := torus_coordinate_action h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators)
  obtain ⟨e₁, eva_110⟩ := eva_110 r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, number_field_condition_18⟩ := number_field_condition_18 (r * r)
  obtain ⟨e₅, submodule_condition_2⟩ := submodule_condition_2 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (power_series_order_ideal g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := weighted_norm_bound.logarithmic_size_estimate (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW int_109 hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨frame_residual, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, polynomial_expression_bound_of_action x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr frame_residual g_of_lefschetz_and_symmetric_operators red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize arithmeticAction_1 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace int_109 := congrFun int_109 X
  replace hW := congrFun hW X
  beta_reduce at hp hY int_109 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, evr_100, blm_100, def_100, mU⟩ := eva_110 T' k' X hr hk
  clear eva_110
  rw [← hp] at evr_100 def_100
  replace blm_100 : ∀ i j, |v₀ i j| ≤ p := fun i j => (blm_100 i j).trans_eq (by exact_mod_cast hp.symm)
  have coordinate_condition_comp : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p def_100
  obtain ⟨n, n0, recursive_bound_iff_norm_le, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (finite_index_span_condition_mono def_100 (by omega))
    (matrix_product_mem_real_extension f.exponential_coordinates hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, transform_generated_degree, hK⟩ := exists_common_finite_extension k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * exists_bounded_homogeneous_matrix T' (projective_realization_bound q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := number_field_condition_18 K Z _ (Nat.cast_le.2 (transform_generated_degree.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta number_field_condition_18 hK transform_generated_degree
  obtain ⟨q', s₀, L, bracket_quadratic_form_le, d1, d2, d3, left_mul_linear_map⟩ := c2 (exists_bounded_homogeneous_matrix T' (projective_realization_bound q v₀)) W n n0 (by omega) (((ad_cube_apply_eq_ad_apply g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (projective_realization_re_bound hr q0 blm_100 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := extension_submodule_condition g r _ 𝔩 U L hl ⟨((f.exponential_coordinates g).2.2.2.2 _ hr.2.1.1).1.2.1, left_mul_linear_map.2.1, mU.1, left_mul_linear_map.2.2.1⟩
  obtain ⟨𝔢, h_arg_741⟩ : ∃ 𝔢 : Submodule ℚ (upper_half_plane_relation g ℚ), (𝔢 : Set (upper_half_plane_relation g ℚ)) = period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T')))), Set.ext fun a => (mem_period_algebra_iff_commutes f hr.2.1.1 a).symm⟩
  rw [← h_arg_741] at A2 s2
  refine submodule_condition_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (finite_index_span_mono_1 s1' coordinate_condition_comp) (finite_index_span_mono_1 s2 coordinate_condition_comp) (finite_index_span_condition_mono def_100 (by omega))
    (finite_index_span_condition_mono d3 (by omega)) q0 (by omega) bracket_quadratic_form_le (by omega) (fun i j => (blm_100 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [projective_realization_bound, bracket_quadratic_form_le.ne'] using left_mul_linear_map.1.apply i j
  · rw [arithmetic_lie_lift, witt_lie_lift_bot m1]
    exact (normalizer_inter_integral_realization core_condition_22 linear_independence_eq (analytic_projector_formula dot_product_singleton_words _ left_mul_linear_map.1) (exists_residue_relation_for_swap_matrix g r T' hr.1 _ U _ L mU left_mul_linear_map) A).trans (A2 _)

end is_admissible_matrix.complex_span_of_rational_vectors
