import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.OneMatrixAction_M12715
import P.ExistsUniformResidueBound_M58449
import P.MatrixBoundsOfEntrywiseApprox_M70457
import P.PolynomialExpressionBoundMapOfMonomial_M39928

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Ab
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation ThresholdIndexedPath)
open NormedSpace (exp)

theorem trace_power_bound (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (translated_subobject_le a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem hom_100 {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem polynomial_backward_orbit_and {P Q : ℕ → Prop} (a : ThresholdIndexedPath P) (b : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem bounded_family_of_powers (h : bounded_complex_family β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : bounded_complex_family β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow (a j) k) l⟩
theorem bounded_complex_family_of_proportional (h : bounded_complex_family β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : bounded_complex_family β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.IntegralLinearIndependence.mono (a i) l⟩
end
theorem vanishing_of_homogeneous_saturation {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : complex_coordinate_condition a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖aeval_eq_zero_iff_of_prime_relation Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (exists_positive_trace_ratio Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖aeval_eq_zero_iff_of_prime_relation Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (aeval_eq_zero_iff_of_prime_relation Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem rho_single {a : ℕ} (y : complex_coordinate_condition a ℝ) : aeval_eq_zero_iff_of_prime_relation 1 y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem derivation_eq_on_transcendence_basis {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : transform_compatible n ℝ →ₗ[ℝ] V) {A : transform_compatible n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : IsHypersurfacePresentation} {l l' : transform_compatible D.n ℚ} {y z : complex_coordinate_condition D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrix_transformation_group D.n}
  {t : transform_compatible D.n ℚ} {B B' : ℕ}
theorem eventual_integrality_after_extension : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) = D.X := Set.ext fun y => and_iff_left (rho_single y)
theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := (((canonical_heights D 3).1 γ).1 h).1
theorem sum_imaginary_smul_eq (h : γ ∈ D.norm_kronecker_eq_mul 3) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le γ) := (canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap h)
theorem induced_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group D.n) : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 ∧ pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 := lift_mul_inv_and_inv_mul γ
theorem rational_action_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : complex_coordinate_condition c ℝ) : aeval_eq_zero_iff_of_prime_relation (α * β) y = aeval_eq_zero_iff_of_prime_relation α (aeval_eq_zero_iff_of_prime_relation β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec y _ _).symm
theorem action_mem_conjugate_level (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹)) := ⟨matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) m.1, by
  change aeval_eq_zero_iff_of_prime_relation _ _ = _
  rw [← induced_action_eq_arithmetic_action, ← rational_action_mul, mul_assoc, (inverse_factor_mul_eq_one γ).2, mul_one, rational_action_mul, show aeval_eq_zero_iff_of_prime_relation l y = y from m.2]⟩
theorem germ_bound_arithmetic_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : GermExpressionBound D B y) : GermExpressionBound D B (arithmeticAction_1 γ y) := by
  simpa only [one_pow, mul_one, induced_action_eq_arithmetic_action] using germ_expression_bound_transform (sum_imaginary_smul_eq h) (aeval_mul_pow_mem_int_range _) ((congrArg (rational_matrix_bound_2 1) (inv_eq_right_inv (inverse_factor_mul_eq_one γ).1)).mpr (aeval_mul_pow_mem_int_range γ⁻¹.1)) m
theorem affine_lie_morphism_conj (gp : prime_power_residue_ring) (split_frame_polynomial_bound : differential_integrality_property) (s : valuative_differential_condition D) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : AffineLieMorphism D B t l) : AffineLieMorphism D B t (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonical_heights D 3).1 γ).1 h).2
  have := split_frame_polynomial_bound D _ 1 s (sum_imaginary_smul_eq h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [pairing_condition_of_abs_det_le, Matrix.one_apply, this])
  exact ⟨pairing_condition_of_abs_det_le γ * α, ⟨ordered_family_iso_mul_1 (sum_imaginary_smul_eq h) a1, (congrArg (· ∈ BoundedCentralizerWitness D) (matrix_transform_mul_1 (pairing_condition_of_abs_det_le γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ det_den_mul_1 (aeval_mul_pow_mem_int_range _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le γ⁻¹), (inverse_factor_mul_eq_one γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem affine_lie_morphism_mono_1 (m : AffineLieMorphism D B t l) (h : B ≤ B') : AffineLieMorphism D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, matrix_condition_mono a.1.2.2 h⟩, a.2⟩
theorem filtered_section_one_iff {Γ k f} : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y := by
  simp only [FilteredRationalSection, polynomial_differentiation_condition_1.dist_le_of_observable_family_close, eventual_integrality_after_extension, mul_one, one_mul, forall_const]; rfl
theorem iterate_growth_bounds_mono {g r τ q} (h : IterateGrowthBounds (g := g) D l r τ B q) (a : B ≤ B') : IterateGrowthBounds D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, matrix_condition_mono h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.exists_common_valuation_denominator.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.fraction_field_evaluation y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (quadratic_form_nonneg_of_mem m.1 v))⟩
theorem theta_separation_mono (h : bounded_presentation_embedding H D φ B B) (a : B ≤ B') : bounded_presentation_embedding H D φ B' B' :=
  ⟨matrix_condition_mono h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem differentiable_point_germ_mul_1 {f g : complex_coordinate_condition D.n ℝ → ℂ} (a : D.DifferentiablePointGerm f) (b : D.DifferentiablePointGerm g) (k : ℕ) : D.DifferentiablePointGerm fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem closed_of_homogeneous_reparametrization (s : valuative_differential_condition D) : RationalLieEmbedding D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [ad_zero_2]⟩, by simp [rho_single, eventual_integrality_after_extension],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem exists_analytic_local_left_inverse (s : RationalLieEmbedding D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, aeval_eq_zero_iff_of_prime_relation ψ (aeval_eq_zero_iff_of_prime_relation φ y + z) + -aeval_eq_zero_iff_of_prime_relation ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.scaled_mul_mem_filtration
  refine ⟨q⁻¹ • ((scaled_mul_mem_filtration H.L ℚ)⁻¹ * (φᵀ * scaled_mul_mem_filtration D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((rational_action_mul _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (killing_det_ne_zero H.mem).isUnit, rho_single]
theorem exi_138 (s : valuative_differential_condition D) (b : ContainsSpecialLinear_1 D) (u : RationalLieEmbedding D l H φ z) : ContainsSpecialLinear_1 H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.exists_common_valuation_denominator.1 ω m
  obtain ⟨ψ, i⟩ := exists_analytic_local_left_inverse u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [aeval_eq_zero_iff_of_prime_relation] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem mat_110 (a : D.OrderedFamilyIso D l) (b : l * l = 1) (e : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l')) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :
    exists_positive_trace_ratio l' * (ad D.L ℝ y * (1 + exists_positive_trace_ratio l)) = ad D.L ℝ y * (1 + exists_positive_trace_ratio l) ∧ exists_positive_trace_ratio l * exists_positive_trace_ratio l = 1 ∧ (exists_positive_trace_ratio l)ᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio l ∧
      Commute (exists_positive_trace_ratio l) (ad D.L ℝ y) := by
  have q : exists_positive_trace_ratio l * exists_positive_trace_ratio l = 1 := (matrix_transform_mul_1 l l).symm.trans ((congrArg exists_positive_trace_ratio b).trans trace_ratio_one)
  have c : ∀ v, exists_positive_trace_ratio l *ᵥ v = v → Commute (exists_positive_trace_ratio l) (ad D.L ℝ v) := fun v h => (hom_intertwines_ad a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (exists_graded_family_model a).scaled_mul_mem_filtration], c y m.2⟩
  have k := c ((1 + exists_positive_trace_ratio l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + exists_positive_trace_ratio l) *ᵥ u = v at k
  refine derivation_eq_on_transcendence_basis (((exists_positive_trace_ratio l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact ad_smul_of_comm_ring (L := D.L) s v ▸ (exp_ad_preserves_locus D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem sta_101 (s : valuative_differential_condition D) (a : D.OrderedFamilyIso D l) (a' : D.OrderedFamilyIso D l') (b : l * l = 1) (b' : l' * l' = 1) (e : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l'))
    (e' : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := mat_110 a b e m
  obtain ⟨p', -, k', c'⟩ := mat_110 a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 (L := D.L) (R := ℝ) x)
  have t : exists_positive_trace_ratio l * (exists_positive_trace_ratio l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * scaled_mul_mem_filtration D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (scaled_mul_mem_filtration D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * exists_positive_trace_ratio l' = exists_positive_trace_ratio l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, exists_positive_trace_ratio l' *ᵥ x = exists_positive_trace_ratio l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.exists_generic_point_of_prime D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (exists_positive_trace_ratio l * exists_positive_trace_ratio l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((exists_graded_family_model a').mul (exists_graded_family_model a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (exists_positive_trace_ratio l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (exists_positive_trace_ratio l) (exists_positive_trace_ratio l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show exists_positive_trace_ratio l' *ᵥ y = y from (e m).2, show exists_positive_trace_ratio l *ᵥ y = y from m.2]
  let U : RootCorootAxioms D.n :=
    { carrier := {w | ∀ x ∈ D.X, cartier_operator_of_perfect_field w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [cartier_operator_of_perfect_field, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show cartier_operator_of_perfect_field (v + w) = cartier_operator_of_perfect_field v + cartier_operator_of_perfect_field w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [real_coordinate_scaling, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => ?_))).elim
  · rw [← real_ad_rat, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact derivation_eq_on_transcendence_basis (dotProductBilin ℝ ℝ (cartier_operator_of_perfect_field w) ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (ad_smul_of_comm_ring (L := D.L) r (cartier_operator_of_perfect_field v) ▸ (exp_ad_preserves_locus D (r • cartier_operator_of_perfect_field v)).2 x o)
  · rw [show cartier_operator_of_perfect_field (l *ᵥ v - l' *ᵥ v) = cartier_operator_of_perfect_field (l *ᵥ v) - cartier_operator_of_perfect_field (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← lifted_matrix_mul_vec, ← lifted_matrix_mul_vec, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (exists_positive_trace_ratio l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [cartier_operator_of_perfect_field, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ exists_bounded_polynomial_coefficients
theorem lie_target_unique (h : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) : pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ = l := by rw [h, mul_assoc, (inverse_factor_mul_eq_one γ).1, mul_one]
theorem adjoint_commutator_estimate (s : valuative_differential_condition D) (a : D.OrderedFamilyIso D l) (b : l * l = 1) (h : γ ∈ D.norm_kronecker_eq_mul 3) (e : arithmeticAction_1 γ '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) = ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (m : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :
    pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ := by
  have c : ∀ A, pairing_condition_of_abs_det_le γ⁻¹ * (pairing_condition_of_abs_det_le γ * A) = A := fun A => by rw [← mul_assoc, (inverse_factor_mul_eq_one γ).2, one_mul]
  have := sta_101 s a (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (sum_imaginary_smul_eq h) a) (sum_imaginary_smul_eq (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (inverse_factor_mul_eq_one γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => action_mem_conjugate_level h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (inverse_factor_mul_eq_one γ).2, mul_one] using action_mem_conjugate_level (inv_mem h) o, by
          rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, mul_inv_cancel, analytic_on_complex_ball.P.one_matrix_action]⟩) m
  rw [← mul_one (_ * l), ← (inverse_factor_mul_eq_one γ).2, ← mul_assoc, ← this]
theorem generated_le_of_subset {M N : ℕ} (d : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem field_tower_polynomial_criterion {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : Sig_100 D (D.norm_kronecker_eq_mul M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.norm_kronecker_eq_mul M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.norm_kronecker_eq_mul 3 := Subgroup.ext fun γ => by
    have : ConjugatePeriodLattice M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((canonical_heights D M).1 γ).1 h).2, generated_le_of_subset d h⟩, fun h => ((canonical_heights D M).1 γ).2 ⟨algebraic_adjoin_of_dimension_gap h.2, this.2 h.1⟩⟩
  rw [Sig_100, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end finite_scale_index.is_adjoint_weight_basis.Ab
