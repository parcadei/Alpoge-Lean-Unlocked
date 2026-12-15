import P.FieldRangeLeOfRatiosGenerate_M83302
import P.BasePointIdeal_M66504
import P.ExistsComplementaryRankMinor_M01072
import P.CoordinateExtensionality_M29533

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.U
open finite_scale_index finite_scale_index.RationalBoxApproximation finite_scale_index.SeparatingPolynomialData MvPolynomial Set PolynomialMethods.K
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus)

theorem transport_bound_le_auxiliary_bound {R : ℕ} (b : ContainsSpecialLinear_1 R) : (is_term_fintype_sum 0 b).arithmetic_function_family_of_intertwining 20 ≤ A 1 R := by
  have k : ∀ j, (is_term_fintype_sum 0 b).arithmetic_function_family_of_intertwining j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((is_term_fintype_sum 0 b).resolution_step_of_smooth j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem finite_condition_of_theta_level (v : RationalMatrixAlgebraConditions) (ch : differential_continuity_condition_36) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) : uniform_genus_of_coordinate_control := fun D C b c _ _ _ _ g N _ _ _ _ integral_coordinate_specialization V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := arithmetic_family_of_base v B
  obtain ⟨d, d0, d1, d2, d3⟩ := PadicComplexRealization.coordinate_extensionality (Γ := D.norm_kronecker_eq_mul 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, -, com_109, mul_106, -, transform_polynomial_pair⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul 3) k f},
      ∀ B, IntegralDifferentialBasis D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := integral_coordinate_specialization δ V ⟨{P | PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := transform_polynomial_pair n (φ ^ k) ⟨pow_mem (dyadic_bound_of_normalized_inverse v.nu a1 a3) k, adic_lifting_conditions_pow a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff com_109.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff com_109.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : ContainsSpecialLinear_1 (c δ + b) := g.trans le_add_self
  have : ScaleDominates (is_term_fintype_sum 0 g') k 0 := ⟨shifted_commutator_sandwich_eq_zero.trans le_add_self⟩
  have : ScaleDominates (is_term_fintype_sum 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : ScaleDominates (is_term_fintype_sum 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (is_term_fintype_sum 0 g').arithmetic_function_family_of_intertwining 2 ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images]
    exact (o097893 (is_term_fintype_sum 0 g') _ 20).trans (transport_bound_le_auxiliary_bound g')
  unfold ValuationExtensionWithFrame domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition
  rw [show Closed_1 D.L D.y₀ (norm_kronecker_eq_mul D.L D.y₀ 3) = _ from h.e]
  refine ⟨tez_100, (Nat.cast_le.1 twm_100).trans ((o097893 (is_term_fintype_sum 0 g') _ 20).trans (transport_bound_le_auxiliary_bound g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image fx B.model o.1 (ω := (is_term_fintype_sum 0 g').arithmetic_function_family_of_intertwining 2) (o097893 _ _ _) fun i => let ⟨_, P, a, p⟩ := analytic_tensor_entry W o i
    ⟨P, p.1, CoordinateComplexityBounds.singular_etale_chart_mono_1 p.2.1 ((Nat.cast_le.1 a).trans (o097893 _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul 3) n f) ∧ ∀ y ∈ W, ∀ G, IntegralDifferentialBasis D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(definable_formula_exists_arrays.le u).1, fun f p => p.2 y u⟩) fun y u => definable_formula_exists_arrays.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := bracket_quadratic_form_le P p
  obtain ⟨S, s1, s2⟩ := B.model.exists_bounded_eliminant_of_invariant_family y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : AdicLiftingConditions D (D.norm_kronecker_eq_mul 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← ev_algebra_map_mul this]
    exact congrArg (eval · _) (funext fun l => (mul_106 l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds _).1 a (PadicComplexRealization.filtered_independent_frame v.lv ch v.nu three_pos B s1 (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (definable_formula_exists_arrays.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end PolynomialMethods.U
