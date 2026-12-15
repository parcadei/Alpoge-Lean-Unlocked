import P.ExistsIntermediateFieldWithIndepGenera_M76240
import P.ExistsComplementaryRankMinor_M01072
import P.ExistsCommonExceptionalInteger_M22570
import P.LeExpandedBoundOfLevelLe_M09462
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.analytic_on_complex_ball
open MvPolynomial PolynomialMethods PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds Set
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open differentiable_function_integral_estimate (FiniteMatrixPresentation EquivariantFiltrationFamily ConjugateIntegralOrder theta_family_bound)
open finite_scale_index.RationalBoxApproximation (ev_algebra_map_mul)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem intertwine_and_conjugate_hom {a x : κ → ℂ} {b y : κ' → ℂ} (h : HomogeneousEliminationData (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : HomogeneousEliminationData a x ∧ HomogeneousEliminationData b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) power_growth_estimate_of_le_pow, funext fun i =>
    (eq_div_of_mul_eq power_growth_estimate_of_le_pow (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      ClosedProjectiveEmbedding F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] PolynomialMethods.A
theorem exists_polynomial_of_zero_free_homogeneous (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (exists_bounded_conjugate_fields : power_series_valuation_hypothesis) (b : ContainsSpecialLinear_1 R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, ConjugateIntegralOrder (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, ZeroFreePolydisc R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, FiniteMatrixPresentation (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := exists_bounded_conjugate_fields R {z | is_dependent_over_set R z} b fun _ h => h
  have exists_square_decomposition_of_quartic := AckermannBounds_1.le_expanded_bound_of_level_le 1 R
  have has_normalized_inverse_data : ContainsSpecialLinear_1 (A 1 R) := b.trans exists_square_decomposition_of_quartic
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, lift_compatibility_of_intertwining⟩ w => ?_⟩
  · rw [← unit_equation_ratio_height_le] at h_loc_6351
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional determinant_product_equations_of_fintype.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, h_loc_6351.1.trans l1, fun _ => rfl, ?_⟩
    have h := finite_scale_index.indexed_polynomial_row.EventuallyRingHom.pointed_extension_bound (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨determinant_product_equations_of_fintype, fun s => (arithmetic_valuation_condition_holds _ _ ((arithmetic_valuation_condition_holds _ _ map_zeta_ratio_inv_action).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [is_admissible_matrix.galois_equivariant_correspondence_growth.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun m => four_tuple_coordinates _ (lift_compatibility_of_intertwining m)
  choose n shifted_commutator_sandwich_eq_zero mul_106 using fun m i => AlgebraicNumberExtensions.exists_intermediate_field_with_indep_generators arithmetic_valuation_condition_holds (definable_formula_exists_arrays m i)
  obtain ⟨F, pair_eq_code_of_equality, f1, f2⟩ := lift ζ (g2.trans exists_square_decomposition_of_quartic) w n d.factorial shifted_commutator_sandwich_eq_zero fun m => by
    rw [← eva_104, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (bracket_quadratic_form_le m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_106, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.measure_singleton_eq_zero le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (AlgebraicNumberExtensions.le_expanded_bound_of_level_le has_normalized_inverse_data (Le.mul (Le.hei_100 (AckermannBounds_1.support_card_and_exponents_le (c.trans exists_square_decomposition_of_quartic) (g2.trans exists_square_decomposition_of_quartic))
      (Le.pow (Le.add D Le.exists_exponential_counting_parameters) (Le.add D Le.exists_exponential_counting_parameters))) (Le.mul (Le.add D Le.exists_exponential_counting_parameters) (Le.mul (Le.norm_group_error_le D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (AlgebraicNumberExtensions.le_expanded_bound_of_level_le has_normalized_inverse_data (Le.add D D))) (by positivity) (by positivity)), k, pair_eq_code_of_equality⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem exists_homogeneous_filtration_family (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : FiniteMatrixPresentation r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, ZeroFreePolydisc R P ∧ ∃ k, P.IsHomogeneous k) ∧ EquivariantFiltrationFamily X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨AckermannBounds_1.zero_free_polydisc_rename (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact AckermannBounds_1.exists_int_eq_coordinate (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (b : ContainsSpecialLinear_1 R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include finite_closure_of_mul_sub_mul b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : bounded_automorphy_condition R fun x => ∃ p ∈ X, HomogeneousEliminationData (θ' p) x) : bounded_automorphy_condition (A 9 R) (joint_value_condition X θ θ) := by
  have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨c⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, HomogeneousEliminationData (θ' p) x) = S at g
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) g).comp
  have k : bounded_automorphy_condition ((coordinate_row_pairing b).arithmetic_function_family_of_intertwining 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := quotient_mem_of_not_exceptional (coordinate_row_pairing b) 9
  subst hS
  unfold A
  refine (congrArg (bounded_automorphy_condition _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (g : bounded_automorphy_condition R (joint_value_condition X θ θ'))
include eval_eq_zero_of_mapped_theta_vanishing g
theorem is_algebraic_of_trdeg_eq (v : is_relative_polynomial_zero_locus X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, HomogeneousEliminationData (θ' p) (θ' q)) {w ω : ℕ} (d : theta_family_bound θ' w ω W) :
    theta_family_bound θ' w (A 27 (A 9 R)) W := fun a => by
  have polynomial_continuity_2 := AckermannBounds_1.le_expanded_bound_of_level_le 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.exists_rescaled_parameter_bounds b (k := 1)).trans (polynomial_continuity_2.trans (AckermannBounds_1.le_expanded_bound_of_level_le 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : bounded_automorphy_condition (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, joint_value_condition X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
    have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨c⟩
    have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ') 0 := ⟨c'⟩
    have : ScaleDominates (coordinate_row_pairing b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) g).comp
    unfold A
    exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 9
  have g' : bounded_automorphy_condition (A 9 R) (joint_value_condition X θ fun p => θ' p ∘ a) := by
    refine (congrArg (bounded_automorphy_condition _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, pair_eq_code_of_equality, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.eventually_ne_of_injective_fderiv pair_eq_code_of_equality
  have := mt (fun h => homogeneous_vanishing_transfer (x := x) (b.trans polynomial_continuity_2) (c.trans polynomial_continuity_2) (z.trans polynomial_continuity_2) eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul g' (v.imp fun _ u => ⟨fun P m => singular_etale_chart_mono_1 (u.1 P m) polynomial_continuity_2, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := this
  refine ⟨P, fun e => projection_eq_of_bracket_eq_zero (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, ev_algebra_map_mul o, p2 p m', mul_zero]
theorem closed_of_valuation_comparison (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (exists_bounded_conjugate_fields : power_series_valuation_hypothesis) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, ZeroFreePolydisc R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : SiegelGeometry.F.Closed_1 X' (exists_valuation_comparison_family Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, HomogeneousEliminationData (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      FiniteMatrixPresentation (A 20 R) 𝒢 ∧ ConjugateIntegralOrder a (A 19 R) (A 19 R) ∧ V' = EquivariantFiltrationFamily X' Θ 𝒢 a := by
  have d : bounded_automorphy_condition R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (AckermannBounds_1.zero_free_polydisc_rename (Prod.mk_left_injective ()) (t P m).1) (AckermannBounds_1.zero_free_polydisc_const (AckermannBounds_1.zero_is_dependent (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : bounded_automorphy_condition (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, joint_value_condition X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := automorphic_norm_condition.coordinate_row_pairing finite_closure_of_mul_sub_mul b
    have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ) 0 := ⟨c⟩
    have : ScaleDominates (coordinate_row_pairing b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) g).comp
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d).comp
    unfold A
    exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 9
  have id := ((eval_eq_zero_of_mapped_theta_vanishing Unit _ _ _ () (b.trans (AckermannBounds_1.le_expanded_bound_of_level_le 9 R)) (Nat.zero_le _) (c'.trans (AckermannBounds_1.le_expanded_bound_of_level_le 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [AckermannBounds_1.iterate_bound_add] at id
  obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_polynomial_of_zero_free_homogeneous arithmetic_valuation_condition_holds exists_bounded_conjugate_fields (b.trans (AckermannBounds_1.le_expanded_bound_of_level_le (9 + 9) R)) (c'.trans (AckermannBounds_1.le_expanded_bound_of_level_le _ R))
  simp only [AckermannBounds_1.iterate_bound_add] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | FiniteMatrixPresentation (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, map_zeta_ratio_inv_action, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := determinant_product_equations_of_fintype _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [map_ring_bifiltration_exp_mul_exp μ, AckermannBounds_1.zero_is_dependent (AckermannBounds_1.projective_scaling_pos (map_ring_bifiltration_exp_mul_exp μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (aeval_homogeneous_component_eq_zero_2 (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', tez_100, twm_100⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((ev_algebra_map_mul q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (ev_algebra_map_mul p _ _).trans (mul_eq_zero_of_right _ (twm_100 ▸ (e.le tez_100).2 _ n))
end ArithmeticAlgebra.analytic_on_complex_ball
