import P.FieldTowerPolynomialCriterion_M77839
import P.LocalOrbitComparison_M84186
import P.IsIntegralOfPrimeLocalTests_M78918
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
open W (BoundedArithmeticTheta siegel_family_number_field_valuation_condition)
open SiegelGeometry (exi_130 number_field_evaluation_estimate)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {κ κ' : Type} {β β' : ℝ}

theorem exists_bounded_integral_realization (hL : SiegelGeometry.nondegenerate_matrix_conditions) {g M : ℕ} {δ : SiegelGeometry.GermExpressionBound g} (h : δ ∈ SiegelGeometry.trace_span_of_paired_scalars g M) : ∀ τ ∈ exi_130 g, SiegelGeometry.HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 δ.1 τ)) := by
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := hL g
  have mul : ∀ x y : SiegelGeometry.GermExpressionBound g, ∀ τ ∈ exi_130 g, SiegelGeometry.arithmeticAction_1 y.1 τ ∈ exi_130 g ∧ SiegelGeometry.arithmeticAction_1 (x * y).1 τ = SiegelGeometry.arithmeticAction_1 x.1 (SiegelGeometry.arithmeticAction_1 y.1 τ) :=
    fun x y τ m => by
      rw [l1, l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic y).1).2 τ m).2.2 _ (exists_square_decomposition_of_quartic x).1]
      exact ⟨((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic y).1).2 τ m).1, congrArg (SiegelGeometry.upper_half_plane_action · τ) (Matrix.map_mul (f := Int.castRingHom ℚ))⟩
  have one : ∀ τ, SiegelGeometry.arithmeticAction_1 (1 : SiegelGeometry.GermExpressionBound g).1 τ = τ := fun τ =>
    (l1 _ τ).trans ((congrArg (SiegelGeometry.upper_half_plane_action · τ) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (exi_119 τ).1)
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by rw [one, one_smul]⟩
  | mul x y _ _ a b =>
    intro τ m
    obtain ⟨⟨s, s0, e⟩, s', s1, e'⟩ := a _ (mul x y τ m).1, b τ m
    exact ⟨s * s', mul_ne_zero s0 s1, by rw [(mul x y τ m).2, e, e', smul_smul]⟩
  | inv x _ a =>
    intro τ m
    obtain ⟨s, s0, e⟩ := a _ (mul x x⁻¹ τ m).1
    rw [← (mul x x⁻¹ τ m).2, mul_inv_cancel, one] at e
    exact ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem derivation_eq_on_transcendence_basis [Fintype κ] {A : Type} {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : BoundedArithmeticTheta Y β k a b) {y : A} (m : y ∈ Y) {l : ℂ}
    (z : ∀ i, BoundedAlgebraicInteger β' (l * b y i)) : BoundedAlgebraicInteger (β + k * β') (l ^ k * a y) := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := (finite_scale_index.W.PolynomialDifferentials_4.polynomial_differentiation_property A κ κ Y β β k 1 a b b one_pos h).2.2.2.2 fun _ => l
  obtain ⟨q, e, -, bracket_quadratic_form_le⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap (integralClosure ℤ ℂ) ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨eval (l • b y) (P.coeff n), eval_mem (s := integralClosure ℤ ℂ)
      (fun μ _ => (p2 n).2 μ) fun i => (z i).1⟩, (Polynomial.coeff_map (eval (l • b y)) n).symm⟩) (p1.map (eval (l • b y)))
  refine ⟨isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, bracket_quadratic_form_le, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, projection_eq_of_bracket_eq_zero y m]⟩,
    fun σ => (transpose_mul_form_eq_form_mul σ (fun i => σ (l * b y i)) _ ?_).trans ?_⟩
  · exact (congrArg (P.eval₂ · _) (ringHom_ext (fun c => by simp) fun i => by simp)).trans
      ((P.hom_eval₂ _ σ.toRingHom _).symm.trans ((congrArg _ (projection_eq_of_bracket_eq_zero y m)).trans (map_zero _)))
  · rw [Real.exp_add, Real.exp_nat_mul]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i => (z i).2 σ
theorem homogeneous_eval_filtered_section {p j : ℕ} {w : κ → ℕ} {u : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ o, FilteredRationalSection D Γ 1 (p * w o) (u · o)) {P : MvPolynomial κ ℂ}
    (q : IsWeightedHomogeneous w P j) : FilteredRationalSection D Γ 1 (p * j) fun y => eval (u y) P := filtered_section_one_iff.2 ⟨eval_mem_weight_filtration (intertwining_condition D)
  (fun o => (filtered_section_one_iff.1 (h o)).1) P, fun γ g y m => by
    rw [show u (arithmeticAction_1 γ y) = fun o => (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p) ^ w o * u y o from funext fun o =>
      (arithmetic_action_automorphy (h o) g m).trans (by rw [pow_mul]), pow_mul]
    exact W.IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) q _ _⟩
theorem algebraic_relation_of_cofinite_specializations (i : D.root_algebra_compatibility D.X) (L : Γ ≤ D.norm_kronecker_eq_mul 3) (d : Module.Finite ℂ (block_sum_equiv D Γ 0)) {f} (h : FilteredRationalSection D Γ 1 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  haveI := prime_quotient_substitution_relations i
  have := isIntegral_of_smul_mem_submodule (block_sum_equiv D Γ 0) ((Submodule.ne_bot_iff _).2 ⟨1, fun _ _ _ _ _ => by simp, one_ne_zero⟩)
    (Module.Finite.iff_fg.1 d) (mk h) fun n m => graded_block_mul_mem (adjoin_root_mem_change_basis h) m
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible this))
  exact ⟨c, fun y m => (congrArg (prime_power_condition_of_eigenvalue_bound ⟨y, m⟩) e).symm⟩

set_option maxHeartbeats 800000 in
theorem paired_bounds_of_parity_reduction (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (mu : field_polynomial_compatibility_1) (up : signed_level_equivariance) (recursive_bound_iff_norm_le : theta_stabilizer_action_norm_bound) (fg : differential_integrality_1) (differential_system_pairing : continuous_differential_condition_4) (torsion_vanishing_of_degree_bound : analytic_differential_criterion) (homogeneous_bound_of_uniqueness : number_field_absolute_value_comparison) (re : siegel_family_number_field_valuation_condition) :
    iterate_growth_polynomial_condition := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, dot_product_singleton_words, recursive_bound_iff_norm_le⟩ := mu g, recursive_bound_iff_norm_le g
  refine ⟨_, Nat.mul_pos m1 dot_product_singleton_words, fun M M0 d q p b c₁ _ combine_algebra_blocks D₀ y₀ t₀ C n => ?_⟩
  choose nat_matrix_to_real re using re
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => nat_matrix_to_real e).bddAbove
  obtain ⟨⟨eventually_one_le_weighted_norm_sq, up⟩, c₂, differential_system_pairing⟩ := up n g q, differential_system_pairing D₀ C.exists_limit_polynomial_system.1 n
  obtain ⟨⟨cs, _, -, torsion_vanishing_of_degree_bound⟩, cc, _, -, homogeneous_bound_of_uniqueness⟩ := torsion_vanishing_of_degree_bound D₀ y₀ t₀ C n, homogeneous_bound_of_uniqueness 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : Int_100 fun W => W * (W + 6 * M ^ 2) ^ eventually_one_le_weighted_norm_sq := by pb
  obtain ⟨a₂, p2⟩ : Int_100 fun W => W ^ c₂ * W ^ a₁ * p ^ n := by pb
  obtain ⟨a₃, projection_eq_of_bracket_eq_zero⟩ : Int_100 fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs := by pb
  obtain ⟨a₄, transpose_mul_form_eq_form_mul⟩ : Int_100 fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁ := by pb
  obtain ⟨a₅, closed_pair_orbit_bound⟩ : Int_100 fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc) := by pb
  obtain ⟨a₆, mul_vec_mem⟩ : Int_100 fun W => (W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n := by pb
  beta_reduce at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem
  refine ⟨a₆, (), trivial, fun D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E r τ 𝒥 Γ k commuting_span_involution_bound exists_rational_intertwiner_of_weight_vanishing L fr bs => ?_⟩
  obtain ⟨evr_100, blm_100⟩ := recursive_bound_iff_norm_le M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s commuting_span_involution_bound exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 commuting_span_involution_bound rfl (6 * M ^ 2) (by positivity)
  have h_loc_22342 : ∀ i, FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * 1) (valuation_bound_weighted_family D τ M b 𝒥 · i) := fun i => filtered_section_one_iff.2 ⟨by
      have := evr_100 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := commuting_span_involution_bound.exists_common_valuation_denominator
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := exists_bounded_integral_realization exists_square_decomposition_of_quartic st _ (sg y (mem_theta_level_one_iff_1.2 m)).1
    have := exists_rational_intertwiner_of_weight_vanishing.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (mem_theta_level_one_iff_1.2 m)
    rw [valuation_bound_weighted_family, valuation_bound_weighted_family, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, combine_algebra_blocks δ σ _ (sg y (mem_theta_level_one_iff_1.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold polynomial_differentiation_condition_1.EmbeddingParameters at fr
  unfold polynomial_differentiation_condition_1.GaloisRigidEquations at bs ⊢
  generalize valuation_bound_weighted_family D τ M b 𝒥 = θ at blm_100 h_loc_22342 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
  have L₂ : Sig_100 D (Γ ⊓ Γ₁) (W ^ a₁) := (signed_level_set_inf L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W polynomial_differentiation_condition_1))⟩
  have ir := minimal_relation_of_independent_eval count_le_succ_height_mul_pi D
  have en := differential_index_le_dimension.trans hn
  have pair_eq_code_of_equality : ∀ T y, GermExpressionBound D T y → bounded_complex_family ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [analytic_on_complex_ball.P.one_matrix_action] at this
    exact bounded_complex_family_of_range_subset this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, GermExpressionBound D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (pair_eq_code_of_equality T y x).1))
  have fin : ∀ {m} (φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, BoundedAlgebraicInteger β (l * θ y i)) → ∀ j,
      BoundedAlgebraicInteger (((W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, aeval_eq_zero_iff_of_prime_relation 1 y = y → GermExpressionBound D T y →
      bounded_complex_family ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, analytic_at_of_local_condition, l1⟩ := pair_eq_code_of_equality T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (mul_vec_mem V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k analytic_at_of_local_condition, fun o => finite_scale_index.W.IntegralLinearIndependence.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [finite_scale_index.W.IntegralLinearIndependence.mono (mul_pow l _ k ▸ finite_scale_index.W.IntegralLinearIndependence.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have matrix_reduction_of_auxiliary_bounds := @algebraic_relation_of_cofinite_specializations D _ ir L₂.1 (finite_and_finrank_le_of_independent L₂.1 fun j f => differential_system_pairing D ι B _ _ 0 j f s hn eval_eq_zero_of_aeval_eq_zero_of_indep L₂).1
    rw [z]
    by_cases v : ∃ T y, GermExpressionBound D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => filtered_section_one_iff.2 ⟨one_mem (intertwining_condition D), by simp⟩, fun f h =>
        (matrix_reduction_of_auxiliary_bounds (filtered_section_of_subgroup h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := matrix_reduction_of_auxiliary_bounds (z ▸ homogeneous_eval_filtered_section h_loc_22342 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => filtered_section_one_iff.2 ⟨(intertwining_condition D).algebraMap_mem c, by simp⟩, fun f h =>
      (matrix_reduction_of_auxiliary_bounds (filtered_section_of_subgroup h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact finite_scale_index.W.IntegralLinearIndependence.mono (finite_scale_index.W.IntegralLinearIndependence.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have eva_104 := projection_eq_of_bracket_eq_zero W polynomial_differentiation_condition_1
  have definable_exists_finite_coefficient_data : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (transpose_mul_form_eq_form_mul W polynomial_differentiation_condition_1)
  have h_loc_4841 := fun x v => (one_mul _).ge.trans (definable_exists_finite_coefficient_data 1 x (by omega) v)
  have mollify_support_and_fderiv : ∀ j m (f : Fin m → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ differential_anticommutes_with_action D := fun j m f u v => (differential_system_pairing D ι B _ _ _ m f s hn eval_eq_zero_of_aeval_eq_zero_of_indep L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (differential_anticommutes_with_action D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W polynomial_differentiation_condition_1)))
  obtain ⟨m, φ, w, v, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, ⟨four_tuple_coordinates, y₁, mixed_anticommutator_eq_scaled_delta, y2⟩, h_loc_6351⟩ := homogeneous_bound_of_uniqueness D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact finite_scale_index.W.IntegralLinearIndependence.mono finite_scale_index.W.IntegralLinearIndependence.tendsto_of_flat_valuation_transfer (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (h_loc_4841 _ (by omega))), dot_product_singleton_words, fun y e x => ⟨n0 _ y x, bounded_complex_family_of_range_subset (ad_cube_apply_eq_ad_apply _ y e x)
        (by norm_cast; exact h_loc_4841 _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (germ_bound_arithmetic_action (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => finite_scale_index.W.IntegralLinearIndependence.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact definable_exists_finite_coefficient_data _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ finite_scale_index.W.IntegralLinearIndependence.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (BoundedAlgebraicInteger _) (show (σ * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (finite_scale_index.W.IntegralLinearIndependence.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear homogeneous_bound_of_uniqueness fr bs combine_algebra_blocks mu recursive_bound_iff_norm_le up u evr_100 exists_rational_intertwiner_of_weight_vanishing commuting_span_involution_bound differential_system_pairing definable_exists_finite_coefficient_data p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul exists_square_decomposition_of_quartic L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_loc_22342 i) fun j f h => blm_100 _ 1 j f ⟨le_rfl, by simp⟩ (filtered_section_one_iff.2 h)
  have c1 : nat_matrix_to_real (differential_anticommutes_with_action D) ≤ cr := hr ⟨⟨differential_anticommutes_with_action D, by omega⟩, rfl⟩
  choose e e0 _ e1 using fun j => by
    have exists_injective_matrix_extension : ∀ o : Option (SiegelGeometry.FiniteRelationWitnesses g M), FilteredRationalSection D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [filtered_section_of_subgroup (determinant_product_equations_of_fintype.1 j) inf_le_left, h_loc_22342 i]
    exact re (differential_anticommutes_with_action D) _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => mollify_support_and_fderiv i _ _ fun a => homogeneous_eval_filtered_section exists_injective_matrix_extension (u a),
      {y | (∃ l, AffineLieMorphism D (W ^ a₃) (t 0) l ∧ aeval_eq_zero_iff_of_prime_relation l y = y) ∧ GermExpressionBound D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, le_one_sub_inv_mul⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, tendsto_inv_pow_at_top_zero, r1⟩ := h_loc_6351 l y a1 a2 a3 le_one_sub_inv_mul,
          bounded_complex_family_of_range_subset (pair_eq_code_of_equality _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact h_loc_4841 _ (by omega)) (pair_eq_code_of_equality _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (closed_pair_orbit_bound W polynomial_differentiation_condition_1)
        refine ⟨_, mul_ne_zero tendsto_inv_pow_at_top_zero (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert finite_scale_index.W.IntegralLinearIndependence.mono (finite_scale_index.W.IntegralLinearIndependence.mul (finite_scale_index.W.IntegralLinearIndependence.pow (r1 (i₀ y)) (k + 1)) (finite_scale_index.W.IntegralLinearIndependence.mul (finite_scale_index.W.IntegralLinearIndependence.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert finite_scale_index.W.IntegralLinearIndependence.mono (finite_scale_index.W.IntegralLinearIndependence.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ four_tuple_coordinates.1.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1.1 (torsion_vanishing_of_degree_bound D ι B t s hn eval_eq_zero_of_aeval_eq_zero_of_indep E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans eva_104))
        ⟨analytic_matrix_bounds_mul_1 four_tuple_coordinates.1 (homogeneous_eval_filtered_section exists_injective_matrix_extension u).1, fun γ a x y c => (congrArg₂ (· * ·) (four_tuple_coordinates.2 γ a.1 x y c) ((homogeneous_eval_filtered_section exists_injective_matrix_extension u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun le_one_sub_inv_mul => h y ⟨⟨l, a1, a2⟩, a3, le_one_sub_inv_mul⟩))).resolve_left fun x => y2 (x y₁ mixed_anticommutator_eq_scaled_delta)⟩ g1 (g2 Γ B _ _ L (determinant_product_equations_of_fintype.1 j))
  refine ⟨m, (mollify_support_and_fderiv _ _ _ (fun j => filtered_section_of_subgroup (determinant_product_equations_of_fintype.1 j) inf_le_left) map_zeta_ratio_inv_action).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (mul_vec_mem W polynomial_differentiation_condition_1)),
    fun y j => e j * φ y j, ⟨fun j => filtered_section_smul (determinant_product_equations_of_fintype.1 j) _, fun f h => (determinant_product_equations_of_fintype.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => finite_scale_index.W.IntegralLinearIndependence.mono (derivation_eq_on_transcendence_basis (e1 j) c h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
