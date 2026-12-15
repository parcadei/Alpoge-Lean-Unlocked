import P.ExistsFiniteFiberOffExceptionalSet_M80123
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelGeometry.scalar_extension_condition_1
variable {D : IsHypersurfacePresentation} {w k c δ Y : ℕ} {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (EventuallyRingHom D) B] [IsScalarTower ℂ (EventuallyRingHom D) B] [Algebra.IsIntegral (EventuallyRingHom D) B]
  [FaithfulSMul (EventuallyRingHom D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (EventuallyRingHom D) B Q) = eval (t ^ w • s x) Q) (wei_121 : 0 < w)
  (spe_100 : ∀ k f, FilteredRationalSection D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : Sig_100 D Γ Y)
include e1 e2 wei_121 spe_100 l
end
theorem integral_tensor_lattice_bound (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) (bounded_aeval_int : absolute_value_hypothesis) (bp : uniform_section_norm_bound_condition) (fs : is_adjoint_weight_basis.filtered_section_integrality) (map_mul_epsilon_eq : polynomial_reduction_condition_2)
    (d0 : independent_function_family_card_sq_bound) (h0 : E.integral_differential_tensor_lattice) : polynomial_restriction_condition_1 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := map_mul_epsilon_eq n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .reindex_bounded_family <| show Int_100 _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep l a li => ?_⟩
  obtain ⟨w, r, wei_121, tez_100, z, f₁, b₁⟩ := H₁ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_uniform_norm_bound lv fs three_pos dvd_rfl wei_121 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, spe_100⟩ := integral_algebra_trace_estimate count_le_succ_height_mul_pi wei_121 (fun i => (s1 i).1) s2
  replace spe_100 := fun k f (q : FilteredRationalSection D Γ 1 k f) => spe_100 k f (filtered_section_one_iff.1 q).1 (mul_vec_eq_zero_of_det_ne_zero Γ Y k _ l (pow_succ_mem_filtered_section q w))
  have dg := fun f => @finite_fiber_interpolation_estimate D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 wei_121 spe_100 l lv cn matrix_reduction_of_auxiliary_bounds bounded_aeval_int auxiliary_polynomial_substitution_1 s1 (exi_113 e1 e2 wei_121 spe_100 l (c := c₂) (fun y m =>
    (H₂ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 3 w s three_pos dvd_rfl wei_121 s1 (fun k f => determinant_product_equations_of_pos 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((intertwining_condition D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => differential_order_growth_bound s1 (fun k j f => H₃ D ι X k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep) rfl)
  have en : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | eventually_eq_of_equal_invariants
  · exact Nat.zero_le _
  have a' : ∀ i, FilteredRationalSection D Γ 1 (w * k) fun x => f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1) := fun i => by
    rw [integral_matrix_hypotheses_transfer wei_121]; exact mul_mem_filtered_rational_section (a i) (pow_succ_mem_filtered_section (a _) _)
  choose b hb using fun i => spe_100 _ _ (a' i)
  have antilinear_part_eq : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (algebraic_of_affine_coordinates h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((minimal_relation_of_independent_eval count_le_succ_height_mul_pi _ (filtered_section_one_iff.1 (filtered_section_linear_combination a u)).1 _ (filtered_section_one_iff.1 (pow_succ_mem_filtered_section (a ⟨0, eventually_eq_of_equal_invariants⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (antilinear_part_eq u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, eventually_eq_of_equal_invariants⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (filtered_section_linear_combination a' u) (antilinear_part_eq u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (tez_100.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := mul_vec_eq_zero_of_det_ne_zero Γ Y k _ l (filtered_section_linear_combination a' u)
  have := e1 _ 0 fun x t => (ev_aeval (f := fun x => ∑ i, u i * (f i x * f ⟨0, eventually_eq_of_equal_invariants⟩ x ^ (w - 1))) e2 (antilinear_part_eq u) P x t).trans
    ((scalar_of_preserves_annihilator (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (projection_eq_of_bracket_eq_zero x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end finite_scale_index.polynomial_differentiation_condition_1.J
