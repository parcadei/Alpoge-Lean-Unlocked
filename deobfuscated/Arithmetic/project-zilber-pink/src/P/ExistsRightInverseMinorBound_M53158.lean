import P.ExistsGluedResidueData_M19028
import P.DifferentialIntegrality_M03930
import P.ExistsIndependentSubfamilySpanEq_M42312
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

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
variable {D : IsHypersurfacePresentation} {M k w j : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {Γ : Subgroup (matrix_transformation_group D.n)} {κ : Type}

theorem eventual_integrality_after_extension : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [bifiltration_and_deriv_compatibility_of_over, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem filtered_section_one_iff : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧ RationalBoxApproximation.AdicLiftingConditions D Γ k f := by
  simp only [FilteredRationalSection, polynomial_differentiation_condition_1.dist_le_of_observable_family_close, eventual_integrality_after_extension, mul_one, one_mul, forall_const]; rfl
theorem filtered_section_inf (h : D.OrthogonalTripotentDecomposition M k f) : FilteredRationalSection D (D.norm_kronecker_eq_mul M ⊓ D.norm_kronecker_eq_mul 3) 1 k f := filtered_section_one_iff.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem field_tower_polynomial_criterion (lv : F.CanonicalHeights_1) (p : 0 < M) : Sig_100 D (D.norm_kronecker_eq_mul M ⊓ D.norm_kronecker_eq_mul 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.norm_kronecker_eq_mul M ⊓ D.norm_kronecker_eq_mul 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.norm_kronecker_eq_mul 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i)).trans (fib_100.local_conjugacy_of_period_lattice.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [Sig_100, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem exi_138 {D₀ : IsHypersurfacePresentation} {ι N X} (h : ContainsSpecialLinear_1 D₀) (b : bounded_presentation_embedding D₀ D ι N X) : ContainsSpecialLinear_1 D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have exists_injective_matrix_extension : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := exists_injective_matrix_extension z
    obtain ⟨v, rfl⟩ := exists_injective_matrix_extension v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem homogeneous_eval_weight {s : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.OrthogonalTripotentDecomposition M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.OrthogonalTripotentDecomposition M (w * j) fun y => eval (s y) Q :=
  ⟨eval_mem_weight_filtration (𝓜 := intertwining_condition D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q, pow_mul]; rfl⟩
theorem integral_of_homogeneous_factorization {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (complex_intermediate_field_bound.map_homogeneous_eq_span_pow (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (complex_intermediate_field_bound.map_homogeneous_eq_span_pow (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((complex_intermediate_field_bound.map_homogeneous_eq_span_pow _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (complex_intermediate_field_bound.aeval_function_apply_eq_eval_1 (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, bracket_quadratic_form_le, fun y m => (complex_intermediate_field_bound.aeval_function_apply_eq_eval_1 (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun definable_formula_exists_arrays ⟨y, m⟩).trans (complex_intermediate_field_bound.aeval_function_apply_eq_eval_1 (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (bracket_quadratic_form_le _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [definable_formula_exists_arrays m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← projection_eq_of_bracket_eq_zero y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), eva_104 i y m]
theorem exists_lower_bound_on_compact (cn : smooth_continuity_condition_2) {ζ : complex_coordinate_condition D.n ℝ → ℝ} (b : has_normalized_inverse_data D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, C ≤ ζ y * √(sum_100 D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(sum_100 D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem cone_dimension_eq_presentation_rank (ch : N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (c : HomogeneousConePresentation D) : differential_anticommutes_with_action D = c.N := by
  rw [← complex_intermediate_field_bound.base_dimension_eq_cone_dimension ch count_le_succ_height_mul_pi c, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, complex_intermediate_field_bound.mem_derivation_residue_set_top, top_inf_eq]; rfl
theorem exists_uniform_norm_bound (lv : F.CanonicalHeights_1) (fs : is_adjoint_weight_basis.filtered_section_integrality) (p : 0 < M) (d : 3 ∣ M) (wei_121 : 0 < w) {r : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (a : ∀ i, D.OrthogonalTripotentDecomposition M w (z · i))
    (b : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ,
      (∀ i, D.OrthogonalTripotentDecomposition M w (s · i)) ∧ compatible_level_coordinates D.X s ∧ (∀ Γ Y k f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.OrthogonalTripotentDecomposition M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d wei_121 a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨pointwise_sum_mem Finset.univ fun j => (intertwining_condition D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (field_tower_polynomial_criterion lv p) (filtered_section_inf q)⟩

theorem exists_map_of_aeval_eq_zero_iff (ch : N.analytic_matrix_condition_17) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (bp : linear_relations_analytic_matrix_condition)
    (fs : is_adjoint_weight_basis.filtered_section_integrality) (map_mul_epsilon_eq : dedekind_ideal_property) (pairing_eq_zero_of_weight_sum_ne_zero_1 : valuation_regularity_condition) (differential_system_pairing : continuous_differential_condition_4) (pr : minor_vanishing_differential_condition) : valuation_extension_assumption := by
  intro w₀ p₀ D₀ y₀ t₀ eventually_one_le_weighted_norm_sq n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := map_mul_epsilon_eq n
  obtain ⟨c₃, H₃⟩ := differential_system_pairing D₀ eventually_one_le_weighted_norm_sq.exists_limit_polynomial_system.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : Int_100 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep _ M p d => ?_⟩
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨w, r₁, wei_121, tez_100, z₁, f₁, b₁⟩ := H₁ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := exists_uniform_norm_bound lv fs p d wei_121 f₁ b₁
  replace H₂ := H₂ D X hn is_term_sum eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 M w s p d wei_121 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.OrthogonalTripotentDecomposition M' k (f i)) => H₃ D ι X _ _ k n f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep (field_tower_polynomial_criterion lv p) fun i => filtered_section_inf (a i)
  replace he := he (X + M + 2) (by omega)
  have cubic_parameter_bound : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have twm_100 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have exists_common_pullback_ring : ∀ k f, D.OrthogonalTripotentDecomposition M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ tripotent_decomposition_pow (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.DifferentiablePointGerm fun _ => 1 := ((intertwining_condition D).one_mem).1
  refine ⟨⟨is_term_sum, p, d, twm_100, le_trans (add_le_add (Nat.mul_le_mul_right _ tez_100) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => exists_independent_subfamily_span_eq (fun i => Fin.cons (z y i) fun p => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => integral_of_homogeneous_factorization (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (homogeneous_eval_weight s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cubic_parameter_bound.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => exists_lower_bound_on_compact cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C twm_100 exists_common_pullback_ring) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul cubic_parameter_bound (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ tez_100)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.OrthogonalTripotentDecomposition M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := section_ne_zero_of_interpolation bounded_aeval_int p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact tripotent_decomposition_mul (tripotent_decomposition_pow (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v wed_100 using fun p => holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce (β p)
    replace wed_100 := fun p => (wed_100 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.DifferentiablePointGerm g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g mem_of_compatible_ring_lift => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g mem_of_compatible_ring_lift
      obtain ⟨l, hl⟩ := sp f a
      have spe_100 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β p) (z · i) y := fun p => by
        rw [← derivative_chart_column c mem_of_compatible_ring_lift m, wed_100, ← e2 _ (b.2 p), ← wed_100, derivative_chart_column c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((pull_differentiable_germ_iff c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (derivative_chart_column c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, spe_100, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (differential_anticommutes_with_action D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((pull_differentiable_germ_iff c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, wed_100, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (exists_lower_bound_on_compact cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (cone_dimension_eq_presentation_rank ch count_le_succ_height_mul_pi c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C twm_100 exists_common_pullback_ring) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := bounded_aeval_int D M p d
    obtain ⟨k', -, transform_polynomial_pair⟩ := b'.full
    have := filtered_section_one_iff.1 (pairing_eq_zero_of_weight_sum_ne_zero_1 D _ _ 0 k f g φ is_term_sum (exi_138 eventually_one_le_weighted_norm_sq.exists_limit_polynomial_system.2.1 eval_eq_zero_of_aeval_eq_zero_of_indep) (field_tower_polynomial_criterion lv p) (filtered_section_inf ((zero_add k).symm ▸ a)) (filtered_section_inf b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (transform_polynomial_pair 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, fib_100.generated_le_of_subset d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), BoundedIntegralSolution.homogeneous_ideal_vanishes_smul p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ exists_bounded_polynomial_coefficients).symm

end finite_scale_index.polynomial_differentiation_condition_1.J
