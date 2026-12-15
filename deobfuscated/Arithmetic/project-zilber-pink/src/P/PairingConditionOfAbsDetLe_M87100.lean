import P.ScaledFromColsWeightLe_M34315
import P.PadicComplexValuationPartialDeriv_M03807
import P.LocalSubgroupData_M31581
import P.ExistsUniformIntegralSpanBound_M83926
import P.AuxiliaryPolynomialBounds_M62117
import P.WittCoordinateLift_M53136

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.polynomial_map_differential_condition
open finite_scale_index Matrix
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
open K (ScaleDominates o097893)
open AdjointGeneratingTriple.polynomial_map_differential_condition (exists_polynomial_of_unit_derivative tagged_matrix_preservation_mono eventually_ring_hom_mono)
variable {D : IsHypersurfacePresentation} {R : ℕ}
theorem identity_presentation_embedding (p : 0 < R) (k : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ R) : bounded_presentation_embedding D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.trace_ratio_one).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, ContainsSpecialLinear_1 R → complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining h) R ≤ F R
variable (K : Top F)
include K
theorem iterated_matrix_growth_of_graded_generators (h : polynomial_differentiation_condition_1.polynomial_restriction_condition_1) : PolynomialGrowth.bounded_differential_witness_of_height_growth F := fun D R s a =>
  ((h D a D.n).differential_elimination_bound ⟨height_growth_bounds_iff.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem exists_padic_embedding_norm_ge (h : polynomial_differentiation_condition_1.filtered_section_vanishing_criterion) : PolynomialGrowth.bounded_valuation_witness_of_le F := fun n R b l =>
  ((h n).differential_elimination_bound ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : GradedFractionGenerators F) (emb : polynomial_differentiation_condition_1.polynomial_bound_on_tagged_preservation) (torsion_vanishing_of_degree_bound : polynomial_differentiation_condition_1.polynomial_dimension_condition_4) (exists_bounded_int_eval_ne_zero : smooth_action_condition_1.polynomial_specialization_condition_3)
include g emb torsion_vanishing_of_degree_bound exists_bounded_int_eval_ne_zero
theorem pairing_condition_of_abs_det_le (c : prime_finset_condition_6.has_valuation_pullback_bounds R D) (k : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ R) : AdjointGeneratingTriple.pairing_eq_zero_of_dot_eq_zero (mem_succ_of_bounded_iteration F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, projective_line_zero_count⟩ := exists_bounded_lattice_comparison c
  have matrix_reduction_of_auxiliary_bounds : polynomial_differentiation_condition_1.CutOutInWeight_1 D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := height_growth_bounds_iff.1 projective_line_zero_count.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have cusp_norm_bounds : R ≤ F R := (PolynomialMethods.K.P.le_expanded_bound_of_level_le 9 R).trans (g.le R)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := identity_presentation_embedding (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.determinant_product_equations D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (matrix_reduction_of_auxiliary_bounds.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (torsion_vanishing_of_degree_bound D y t matrix_reduction_of_auxiliary_bounds D.n).differential_elimination_bound ⟨projective_line_zero_count.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (exists_bounded_int_eval_ne_zero D y t cr D.n).differential_elimination_bound ⟨projective_line_zero_count, n, trivial⟩
  obtain ⟨w₀, l₀, wei_121, h₃⟩ := h₃.differential_elimination_bound ⟨projective_line_zero_count, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ wei_121 D y t matrix_reduction_of_auxiliary_bounds D.n).differential_elimination_bound (R := F R) ⟨(hypersurface_coefficient_family D y t).mono projective_line_zero_count.1 cusp_norm_bounds, n.trans cusp_norm_bounds, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 cusp_norm_bounds))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.padic_complex_valuation_partial_deriv h₂.padic_complex_valuation_partial_deriv
  replace h₁ := h₁ D 1 R t matrix_reduction_of_auxiliary_bounds.exists_limit_polynomial_system.1 le_rfl eval_eq_zero_of_aeval_eq_zero_of_indep ex
  replace h₂ := h₂ D 1 R t matrix_reduction_of_auxiliary_bounds.exists_limit_polynomial_system.1 le_rfl eval_eq_zero_of_aeval_eq_zero_of_indep ex
  replace h₃ := h₃ D 1 R t matrix_reduction_of_auxiliary_bounds.exists_limit_polynomial_system.1 le_rfl eval_eq_zero_of_aeval_eq_zero_of_indep ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ mem_succ_of_bounded_iteration F B ∧ (R + a + 2) ^ c₂ ≤ mem_succ_of_bounded_iteration F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ mem_succ_of_bounded_iteration F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ mem_succ_of_bounded_iteration F B := fun B b a l => by
    obtain ⟨s, e, -, uniform_bound_self_adjoint_integral_matrix⟩ := exists_polynomial_of_unit_derivative g (le_trans sd.1 b)
    have : ScaleDominates s B 0 := ⟨(e 0).ge⟩
    have : ScaleDominates s R 0 := ⟨b.trans (e 0).ge⟩
    have : ScaleDominates s a 0 := ⟨l.trans (e 0).ge⟩
    have : ScaleDominates s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : ScaleDominates s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : ScaleDominates s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show mem_succ_of_bounded_iteration F B = s.arithmetic_function_family_of_intertwining 99 from (e 99).symm]
    refine ⟨o097893 s _ _, o097893 s _ _, fun w u => ?_⟩
    have : ScaleDominates s w 3 := ⟨u.trans (o097893 s _ _)⟩
    exact ⟨o097893 s _ _, (ack_mono_right 6 (o097893 s _ 9)).trans ((uniform_bound_self_adjoint_integral_matrix 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => tagged_matrix_preservation_mono (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 le_one_sub_inv_mul => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 le_one_sub_inv_mul (polynomial_differential_condition_15.K.ne_zero_of_order_eq_one E a3.1.1)
  exact eventually_ring_hom_mono ⟨z0, s, s0, fun i => smooth_action_condition_1.P.exists_bounded_projective_scaling (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem polynomial_bound_of_iteration {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (matrix_subspace_decomposition : prime_finset_condition_6.hypersurface_bound_of_invariant_family E) : AdjointGeneratingTriple.bounded_field_extension_criterion (mem_succ_of_bounded_iteration F) := fun D R s h => by
  have l : E R ≤ mem_succ_of_bounded_iteration F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (PolynomialMethods.K.P.le_expanded_bound_of_level_le 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := matrix_subspace_decomposition.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => is_dependent_over_set_mono_1 (c1 i j k) l, fun i j k => is_dependent_over_set_mono_1 (c2 i j k) l,
      fun i => is_dependent_over_set_mono_1 (curve_point_vanishing_of_fiber_hypotheses i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := matrix_subspace_decomposition.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := pairing_condition_of_abs_det_le K g emb torsion_vanishing_of_degree_bound exists_bounded_int_eval_ne_zero cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, height_growth_bounds_iff.1 ((WeightedIrreducibilityBounds D').mono (height_growth_bounds_iff.2 sd) l), d.cut.exists_limit_polynomial_system.1, fun i j => is_dependent_over_set_mono_1 (q i j) l,
    ⟨is_adjoint_weight_basis.Int_101.matrix_condition_mono b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb torsion_vanishing_of_degree_bound exists_bounded_int_eval_ne_zero [Sc]
theorem graded_generators_iterate (g : GradedFractionGenerators F) (i : ℕ) : GradedFractionGenerators (mem_succ_of_bounded_iteration^[i] F) ∧ ∀ R, F R ≤ mem_succ_of_bounded_iteration^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (PolynomialMethods.K.P.le_expanded_bound_of_level_le 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [iterate_shift_le_ack]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem iterate_top_of_large_index (g : GradedFractionGenerators F) {i : ℕ} (l : 728 ≤ i) : @Top (scaled_from_cols_weight_le g) (mem_succ_of_bounded_iteration^[i] F) := fun _ _ R _ => pullback_height_le_iterate g (by omega) R
theorem matrix_growth_of_iterated_bound (g : GradedFractionGenerators F) (h : @polynomial_differentiation_condition_1.polynomial_restriction_condition_1 (scaled_from_cols_weight_le g)) : PolynomialGrowth.bounded_differential_witness_of_height_growth (mem_succ_of_bounded_iteration^[784] F) := @iterated_matrix_growth_of_graded_generators (scaled_from_cols_weight_le g) _ (iterate_top_of_large_index g (by omega)) h
theorem matrix_size_of_iterated_bound (g : GradedFractionGenerators F) (h : @polynomial_differentiation_condition_1.filtered_section_vanishing_criterion (scaled_from_cols_weight_le g)) : PolynomialGrowth.bounded_valuation_witness_of_le (mem_succ_of_bounded_iteration^[784] F) := @exists_padic_embedding_norm_ge (scaled_from_cols_weight_le g) _ (iterate_top_of_large_index g (by omega)) h
theorem generating_triple_of_matrix_growth (g : GradedFractionGenerators F) (emb : @polynomial_differentiation_condition_1.polynomial_bound_on_tagged_preservation (scaled_from_cols_weight_le g)) (torsion_vanishing_of_degree_bound : @polynomial_differentiation_condition_1.polynomial_dimension_condition_4 (scaled_from_cols_weight_le g)) (exists_bounded_int_eval_ne_zero : @smooth_action_condition_1.polynomial_specialization_condition_3 (scaled_from_cols_weight_le g)) (matrix_subspace_decomposition : prime_finset_condition_6.hypersurface_bound_of_invariant_family F) :
    AdjointGeneratingTriple.bounded_field_extension_criterion (mem_succ_of_bounded_iteration^[784] F) := (congrArg AdjointGeneratingTriple.bounded_field_extension_criterion (Function.iterate_succ_apply' mem_succ_of_bounded_iteration 783 F)).mpr
  (@polynomial_bound_of_iteration (scaled_from_cols_weight_le g) _ (iterate_top_of_large_index g (by omega)) (graded_generators_iterate g 783).1 emb torsion_vanishing_of_degree_bound exists_bounded_int_eval_ne_zero _ (graded_generators_iterate g 783).2 matrix_subspace_decomposition)

end PolynomialMethods.FiniteVariableFamily.polynomial_map_differential_condition
