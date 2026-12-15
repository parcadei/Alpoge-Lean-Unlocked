import P.CompatibleLevelOperators_M20610
import P.LeExpandedBoundOfLevelLe_M87340
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le)
open NumberFieldPolynomials_5 (polynomial_sum_range_bound algebraic_relation_of_cofinite_specializations exists_uniform_valuation_bound_of_is_algebraic exists_bounded_conjugate_cocharacter trace_mul_nilpotent_eq_zero)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : complex_coordinate_condition D.n ℝ}

theorem factorial_mul_entry_integral {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.box_parametrization_principle.arithmetic_valuation_condition_holds R (α i j) (K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem dependent_sum_of_card_le {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinear_1 R) (c : Fintype.card ι ≤ R) (h : ∀ i, is_dependent_over_set R (f i)) :
    is_dependent_over_set (A 1 R) (∑ i, f i) := is_dependent_over_set_mono (AckermannBounds_1.dependent_sum_of_card_le_1 c fun i _ => h i) (AckermannBounds_1.special_linear_small_rank b)
theorem product_preserves_dependence {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ContainsSpecialLinear_1 R) (c : Fintype.card ι ≤ R) (h : ∀ i, is_dependent_over_set R (f i)) :
    is_dependent_over_set (A 1 R) (∏ i, f i) := is_dependent_over_set_mono (AckermannBounds_1.dependent_finset_prod_1 c fun i _ => h i) (AckermannBounds_1.special_linear_small_rank b)
theorem valuation_parameter_action_bound (b : ContainsSpecialLinear_1 R) (n : D.n ≤ R) (h : IteratedIdealBounds R α) (s : dependent_automorphy_entries ℝ R y) : dependent_automorphy_entries ℝ (A 2 R) (exists_positive_trace_ratio α *ᵥ y) := fun j =>
  dependent_sum_of_card_le (R := A 1 R) (NumberFieldPolynomials_5.exi_138 b) (polynomial_sum_range_bound ((Fintype.card_fin _).trans_le n)) fun i => is_dependent_over_set_mono (AckermannBounds_1.dependent_mul
    (K.ValuedSubfields_1.dependent_map (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (AckermannBounds_1.special_linear_small_rank b)
theorem graded_generator_bound_1 (g : GradedFractionGenerators F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ mem_succ_of_bounded_iteration F B :=
  (h.trans (stage_bound_mono_1 l _)).trans ((g.le _).trans (map_mul_eq_trace_mul g (j := 4) (k := 99) (by omega) B))
theorem toF (g : GradedFractionGenerators F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (stage_bound_mono_1 l _)).trans (g.le _)
theorem auxiliary_minor_ne_zero (zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.ClosedProjectiveEmbedding) {κ : Type} [Fintype κ] {u : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : auxiliary_matrix_minor D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := zero_free_polydisc_iff_ring_bifiltration D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (analytic_on_complex_ball.P.intertwining_condition D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
