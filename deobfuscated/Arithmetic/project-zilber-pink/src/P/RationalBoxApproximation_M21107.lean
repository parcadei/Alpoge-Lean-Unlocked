import P.TrdegOfIndependentCoordinatePolynomial_M43630
import P.AutomorphyFactorAction_M72960
import P.ValuationBoundLeOfCompatible_M24189
import P.OneMatrixAction_M12715
import P.ExistsExponentialCountingParameters_M64142

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Ab
open Matrix
open L (SurjectiveParabolicLieEndomorphism exists_congruent_lift_of_small_coordinates canonical_heights)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation valuative_differential_condition)
open indexed_polynomial_row (Sig_100 coordinate_set_bound IntegralMatrixWitness BoundedTranscendenceData ideal_tuple_condition exists_local_analytic_test fixes_complex_span log_height_le_finrank_mul scaling_hypothesis polynomial_differentiation_condition differential_polynomial_condition_5)
open analytic_on_complex_ball (smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {M N d d' : ℕ} {x y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {a g : growth_subalgebra D.n} {γ : matrix_transformation_group D.n}
  {Ξ h_arg_3910 : Set (complex_coordinate_condition D.n ℝ)} {δ : growth_subalgebra D.n × growth_subalgebra D.n}

theorem rational_action_mul (g h : growth_subalgebra D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (g * h).1 y = aeval_eq_zero_iff_of_prime_relation g.1 (aeval_eq_zero_iff_of_prime_relation h.1 y) :=
  (congrArg (· *ᵥ y) (L.matrix_transform_mul_1 g.1 h.1)).trans (mulVec_mulVec _ _ _).symm
theorem growth_one_apply (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (1 : growth_subalgebra D.n).1 y = y := (congrArg (· *ᵥ y) L.trace_ratio_one).trans (one_mulVec y)
theorem coordinate_transform_inverse (g : growth_subalgebra D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation g⁻¹.1 (aeval_eq_zero_iff_of_prime_relation g.1 y) = y := by rw [← rational_action_mul, inv_mul_cancel, growth_one_apply]
theorem factorial_threshold_coe (γ : matrix_transformation_group D.n) : exists_positive_trace_ratio (exists_factorial_unit_threshold_of_std γ).1 = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem lift_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation (exists_factorial_unit_threshold_of_std γ).1 y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (factorial_threshold_coe γ)
theorem symplectic_similitude_product_transport (h : D.Hom D g.1) : D.OrderedFamilyIso D g.1 := ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _), rfl, h⟩
def lie_matrix_subgroup (D : IsHypersurfacePresentation) : Subgroup (growth_subalgebra D.n) where
  carrier := {g | D.Hom D g.1}
  one_mem' := ⟨fun x => by simp, fun y m => Set.mem_of_eq_of_mem (growth_one_apply y) m⟩
  mul_mem' a b := ⟨SurjectiveParabolicLieEndomorphism.mul a.1 b.1, fun y m => Set.mem_of_eq_of_mem (rational_action_mul _ _ y) (a.2 _ (b.2 y m))⟩
  inv_mem' {g} a := ⟨SurjectiveParabolicLieEndomorphism.exi_104 a.1 g.mul_inv, fun y m => by
    obtain ⟨z, b, rfl⟩ := (L.bijective_mul_vec_and_image_cover (symplectic_similitude_product_transport a)).2 m
    exact Set.mem_of_eq_of_mem (coordinate_transform_inverse g z) b⟩
theorem conjugate_diagonal_quadratic_le : Q D ≤ lie_matrix_subgroup D := inf_le_right.trans ((Subgroup.closure_le _).2 subset_rfl)
theorem generated_le_of_subset (h : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem matrix_action_mem_of_maps_le (h : γ ∈ D.norm_kronecker_eq_mul M) (m : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := (((canonical_heights D M).1 γ).1 h).1.2.le ⟨y, m, rfl⟩

def ThetaLevelHypotheses (δ : growth_subalgebra D.n × growth_subalgebra D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := aeval_eq_zero_iff_of_prime_relation δ.1.1 y = y ∧ aeval_eq_zero_iff_of_prime_relation δ.2.1 y = y
def det_linear_evaluations_eq_det_mul_det (δ : growth_subalgebra D.n × growth_subalgebra D.n) : Fin 2 → transform_compatible D.n ℚ := ![δ.1.1, δ.2.1]
theorem ThetaLevelHypotheses.exists_alg_equiv_of_fixed_values (h : ThetaLevelHypotheses δ y) (g : growth_subalgebra D.n) : ThetaLevelHypotheses (g * δ.1 * g⁻¹, g * δ.2 * g⁻¹) (aeval_eq_zero_iff_of_prime_relation g.1 y) :=
  ⟨by rw [rational_action_mul, rational_action_mul, coordinate_transform_inverse, h.1], by rw [rational_action_mul, rational_action_mul, coordinate_transform_inverse, h.2]⟩
theorem mem_stabilizer_of_le {v : complex_coordinate_condition D.n ℚ} : v ∈ fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ) ↔ ∀ j, det_linear_evaluations_eq_det_mul_det δ j *ᵥ v = v := by
  simp only [fixes_complex_span, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem residue_specialization_fixed {α : transform_compatible D.n ℚ} (h : ∀ v ∈ U, α *ᵥ v = v) (m : y ∈ derivation_residue_set U) : aeval_eq_zero_iff_of_prime_relation α y = y :=
  (L.mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio α).mulVecLin .id)).2 (fun v a => (L.lifted_matrix_mul_vec _ v).trans (congrArg cartier_operator_of_perfect_field (h v a))) m
theorem mem_fixed_space_iff : y ∈ derivation_residue_set (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) ↔ ThetaLevelHypotheses δ y :=
  ⟨fun h => ⟨residue_specialization_fixed (fun _ a => mem_stabilizer_of_le.1 a 0) h, residue_specialization_fixed (fun _ a => mem_stabilizer_of_le.1 a 1) h⟩, fun h => L.mem_real_span_of_rational_duals.2 fun φ => mem_stabilizer_of_le.2
    (Fin.forall_fin_two.2 ⟨(L.linear_map_comp_rat_mul_vec φ _ y).symm.trans (congrArg (φ ∘ ·) h.1), (L.linear_map_comp_rat_mul_vec φ _ y).symm.trans (congrArg (φ ∘ ·) h.2)⟩)⟩
theorem mem_fixed_locus_iff (h : ThetaLevelHypotheses δ x) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x ↔ y ∈ D.X ∧ ThetaLevelHypotheses δ y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (mem_fixed_space_iff.2 h)).trans mem_fixed_space_iff
theorem normalizer_eq_top_iff_1 (h : x ∈ D.X) : D.lie_subspace_compatible ⊤ x := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
theorem residue_top_inf : derivation_residue_set ⊤ ⊓ D.pp x = D.pp x := inf_eq_right.2 fun _ _ => L.mem_derivation_residue_set_top
theorem exists_domain_pair (s : valuative_differential_condition D) (h : a ∈ lie_matrix_subgroup D) (a1 : a ≠ 1) (n : D.lie_subspace_compatible U x) (f : ∀ v ∈ U, a.1 *ᵥ v = v) : D.dyadic_quadratic_valuation_bound U x < mollify_support_and_fderiv D.L D.y₀ := by
  by_contra c
  have t := normalizer_eq_top_iff_1 n.1
  have t0 := normalizer_eq_top_iff_1 (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))
  have de : D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = mollify_support_and_fderiv D.L D.y₀ := by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, residue_top_inf]; rfl
  have b := L.valuation_bound_le_of_compatible t0 n.1
  have e : derivation_residue_set U ⊓ D.pp x = D.pp x := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    have := L.finrank_residue_inf_plane t
    rw [residue_top_inf] at this
    rw [this, L.finrank_residue_inf_plane n]; omega)
  obtain ⟨J, blo_104⟩ : ∃ J, J = ad D.L ℝ x := ⟨_, rfl⟩
  have continuous_derivative_bound_3 : J ^ 3 = -J := blo_104 ▸ (analytic_on_complex_ball.P.field_range_le_of_ratios_generate n.1).1
  have ultrascale_bound_1 : exists_positive_trace_ratio a.1 * J = J := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec]
    exact residue_specialization_fixed f (inf_eq_right.1 e ⟨_, by rw [blo_104]; rfl⟩)
  have dec : ∀ z, ∃ k p, z = k + J *ᵥ p ∧ ad D.L ℝ k * J = J * ad D.L ℝ k := fun z => ⟨z + J *ᵥ J *ᵥ z, -(J *ᵥ z),
    by rw [mulVec_neg, add_neg_cancel_right], (sub_eq_zero.1 (by
      rw [blo_104, ← L.ad_mul_vec_eq_commutator, ← blo_104, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_three', continuous_derivative_bound_3, neg_mulVec, add_neg_cancel, L.ad_zero_2])).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ (complex_coordinate_condition D.n ℝ), ∀ c, c ∈ C ↔ ad D.L ℝ c * J = 0 :=
    ⟨LinearMap.ker (LinearMap.mulRight ℝ J ∘ₗ L.matrix_to_derivation_polynomial D.L ℝ), fun _ => Iff.rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : RootCorootAxioms D.n, ∀ c, c ∈ I ↔ cartier_operator_of_perfect_field c ∈ C :=
    ⟨(C.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  rcases s.2 I (fun z c m => by
    obtain ⟨k, p, e1, e2⟩ := dec (cartier_operator_of_perfect_field z)
    rw [hI, hC] at m ⊢
    rw [← L.real_ad_rat, e1, L.ad_add_3, add_mulVec, L.ad_mul_vec_eq_neg_swap (J *ᵥ p), mulVec_mulVec, m, zero_mulVec, neg_zero, add_zero, L.ad_mul_vec_eq_commutator, sub_mul,
      mul_assoc, mul_assoc, e2, ← mul_assoc (ad D.L ℝ (cartier_operator_of_perfect_field c)), m, mul_zero, zero_mul, sub_zero]) with rfl | rfl
  · refine a1 (Units.ext (ext_of_mulVec_single fun i => (sub_eq_zero.1 ((hI _).2 ((hC _).2 ?_))).trans (one_mulVec _).symm))
    obtain ⟨k, p, e1, e2⟩ := dec (cartier_operator_of_perfect_field (Pi.single i 1))
    rw [show ∀ u v : complex_coordinate_condition D.n ℚ, cartier_operator_of_perfect_field (u - v) = cartier_operator_of_perfect_field u - cartier_operator_of_perfect_field v from fun _ _ => funext fun _ => Rat.cast_sub _ _, ← L.lifted_matrix_mul_vec, e1, mulVec_add,
      mulVec_mulVec, ultrascale_bound_1, add_sub_add_right_eq_sub, L.ad_sub_1, sub_mul, e2, sub_eq_zero, ← ultrascale_bound_1, ← mul_assoc, ← L.hom_intertwines_ad h, mul_assoc, e2,
      mul_assoc]
  · have deriv_eq_sub_base_value := (hC x).1 (L.mul_vec_mem_of_generators.2 (fun c m => (hI c).1 m) L.mem_derivation_residue_set_top)
    rw [← blo_104] at deriv_eq_sub_base_value
    rw [pow_three, deriv_eq_sub_base_value, mul_zero, zero_eq_neg, blo_104] at continuous_derivative_bound_3
    have b' := L.valuation_bound_le_of_compatible t t0.1
    have z := L.finrank_residue_inf_plane t0
    rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound.eq_1 D ⊤ x, residue_top_inf, IsHypersurfacePresentation.pp, continuous_derivative_bound_3, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at b'
    rw [residue_top_inf, Nat.le_zero.1 b', mul_zero, Submodule.finrank_eq_zero, IsHypersurfacePresentation.pp, LinearMap.range_eq_bot] at z
    exact s.1 (L.eq_zero_of_ad_eq_zero D.mem (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact LinearMap.congr_fun z _))

theorem coordinate_bound_empty : coordinate_set_bound D Γ ∅ 0 := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i => i.elim0, fun _ m => m.elim⟩
theorem coordinate_set_bound_mono (h : coordinate_set_bound D Γ Ξ d) (s : h_arg_3910 ⊆ Ξ) (l : d ≤ d') : coordinate_set_bound D Γ h_arg_3910 d' :=
  let ⟨m, U, x, e, a, b, c⟩ := h; ⟨m, U, x, e, a.trans l, b, fun y n => c y (s n)⟩
theorem eigenvalue_norm_eq_one (h : IntegralMatrixWitness D Γ U x d) : coordinate_set_bound D Γ (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U x)) d :=
  ⟨1, fun _ => U, fun _ => x, fun _ => d, by simp, fun _ => h, fun _ m => ⟨0, m⟩⟩
theorem coordinate_set_bound_union (h : coordinate_set_bound D Γ Ξ d) (h' : coordinate_set_bound D Γ h_arg_3910 d') : coordinate_set_bound D Γ (Ξ ∪ h_arg_3910) (d + d') := by
  obtain ⟨m, U, x, e, a, b, c⟩ := h
  obtain ⟨m', U', x', e', a', b', c'⟩ := h'
  refine ⟨m + m', Fin.append U U', Fin.append x x', Fin.append e e', ?_, Fin.addCases (fun i => ?_) fun i => ?_, fun y n => n.elim
    (fun n => (c y n).elim fun i k => ⟨i.castAdd m', ?_⟩) fun n => (c' y n).elim fun i k => ⟨i.natAdd m, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  all_goals first | exact k | exact add_le_add a a' | apply b | apply b'
theorem coordinate_bound_finset_union {ι : Type} (s : Finset ι) {F : ι → Set (complex_coordinate_condition D.n ℝ)} (h : ∀ i ∈ s, coordinate_set_bound D Γ (F i) d) :
    coordinate_set_bound D Γ {y | ∃ i ∈ s, y ∈ F i} (s.card * d) := by
  induction s using Finset.cons_induction with
  | empty => exact coordinate_set_bound_mono coordinate_bound_empty (by simp) (Nat.zero_le _)
  | cons i s n k =>
    refine coordinate_set_bound_mono (coordinate_set_bound_union (k fun j m => h j (Finset.mem_cons_of_mem m)) (h i (Finset.mem_cons_self _ _))) (fun y ⟨j, m, b⟩ => ?_)
      (by rw [Finset.card_cons, add_one_mul])
    exact (Finset.mem_cons.1 m).elim (fun e => .inr (e ▸ b)) fun m => .inl ⟨j, m, b⟩

variable (D) in
def RationalBoxApproximation (W : Set (complex_coordinate_condition D.n ℝ)) : Subgroup (matrix_transformation_group D.n) where
  carrier := {γ | γ ∈ D.norm_kronecker_eq_mul 3 ∧ arithmeticAction_1 γ '' W = W}
  one_mem' := ⟨one_mem _, L.one_matrix_action W⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [L.matrix_mul_action_eq_comp_apply, b.2, a.2]⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, (congrArg _ a.2.symm).trans (by rw [← L.matrix_mul_action_eq_comp_apply, inv_mul_cancel, L.one_matrix_action])⟩

variable (cn : smooth_continuity_condition_2)
include cn
theorem exists_witness_of_equiv_pullbacks (h : g ∈ lie_matrix_subgroup D) {S : transform_compatible D.n ℤ} (e : g.1 = pairing_condition_of_abs_det_le (1 + 3 • S)) : g ∈ (D.norm_kronecker_eq_mul 3).map exists_factorial_unit_threshold_of_std := by
  have k := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.1 g.mul_inv)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (L.killing_det_ne_zero D.mem), e, pairing_condition_of_abs_det_le, ← Int.cast_det, ← Int.cast_mul] at k
  have k' := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, e'⟩ := (isUnit_iff_isUnit_det _).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  obtain rfl : exists_factorial_unit_threshold_of_std γ = g := Units.ext (by rw [e, ← e']; rfl)
  exact ⟨γ, Subgroup.subset_closure ⟨analytic_matrix_data.K.transformation_condition_of_mem cn (factorial_threshold_coe γ ▸ analytic_matrix_data.K.finite_family_of_ordered_iso (symplectic_similitude_product_transport h)),
    fun i j => ⟨S i j, by rw [e', add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩⟩, rfl⟩
theorem integral_coordinate_specialization (m : x ∈ D.X) (is_compatible_lie_extension : 0 < N) : ∃ t : Finset (growth_subalgebra D.n), t.card ≤ (3 * N ^ 2) ^ (D.n * D.n) ∧
    ∀ a ∈ lie_matrix_subgroup D, polynomial_ideal_point_set_condition N a.1 → aeval_eq_zero_iff_of_prime_relation a.1 x = x → a ∈ t := by
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  choose! A B hA hB using fun (a : growth_subalgebra D.n) (h : polynomial_ideal_point_set_condition N a.1) => h.2.2
  have inj : Set.InjOn (fun a i j => (A a i j : ZMod (3 * N ^ 2))) {a ∈ lie_matrix_subgroup D | polynomial_ideal_point_set_condition N a.1 ∧ aeval_eq_zero_iff_of_prime_relation a.1 x = x} := fun a u b v e => by
    choose S hS using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    have exists_symplectic_action_with_shift : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
    have e1 : b.1 = a.1 + (3 * N : ℚ) • pairing_condition_of_abs_det_le (of S) := smul_right_injective _ exists_symplectic_action_with_shift (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hS i j)
      simp only [smul_add, ← hA a u.2.1, ← hA b v.2.1]
      simp only [pairing_condition_of_abs_det_le, Matrix.add_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast at this
      linear_combination this)
    obtain ⟨γ, l, e2⟩ := exists_witness_of_equiv_pullbacks cn (mul_mem (inv_mem u.1) v.1) (S := B a * of S) (by
      change _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_add, map_one, map_nsmul, map_mul, Units.val_mul, e1, mul_add, Units.inv_mul]
      change _ = 1 + 3 • (pairing_condition_of_abs_det_le _ * pairing_condition_of_abs_det_le _)
      rw [hB a u.2.1, coe_units_inv, mul_smul_comm, smul_mul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat])
    have := congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl m ⟨γ, l⟩ (by
      rw [← lift_action_eq_arithmetic_action, e2, rational_action_mul, v.2.2]
      exact (congrArg _ u.2.2.symm).trans (coordinate_transform_inverse a x)))
    exact inv_mul_eq_one.1 (e2.symm.trans ((congrArg exists_factorial_unit_threshold_of_std this).trans (map_one _)))
  have fin := Set.Finite.of_injOn (Set.mapsTo_univ _ _) inj Set.finite_univ
  refine ⟨fin.toFinset, (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fin.coe_toFinset.symm ▸ inj)).trans_eq ?_, fun a u v w => fin.mem_toFinset.2 ⟨u, v, w⟩⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

variable (up : polynomial_differentiation_condition) (exists_valuation_comparison_family : differential_polynomial_condition_5) {w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D 3 w z Δ) (lv : Sig_100 D Γ M)
include up exists_valuation_comparison_family E lv
section
variable (n : D.lie_subspace_compatible U x) (pr : D.dyadic_quadratic_valuation_bound U x < mollify_support_and_fderiv D.L D.y₀) (dg : BoundedTranscendenceData D (D.norm_kronecker_eq_mul 3) U x d)
include n pr dg
theorem coordinate_bound_of_conjugation (h : g ∈ lie_matrix_subgroup D) (s : Finset (matrix_transformation_group D.n)) (c : ∀ γ ∈ RationalBoxApproximation D (D.analytic_sequence_of_auxiliary_hypotheses U x), ∃ a ∈ s, a ∈ D.norm_kronecker_eq_mul 3 ∧ g * exists_factorial_unit_threshold_of_std (γ * a⁻¹) * g⁻¹ ∈ Γ.map exists_factorial_unit_threshold_of_std) :
    coordinate_set_bound D Γ (mem_of_iterate_smul_relation Γ (aeval_eq_zero_iff_of_prime_relation g.1 '' D.analytic_sequence_of_auxiliary_hypotheses U x)) (s.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  obtain ⟨Γ', h'⟩ : ∃ Γ' : Subgroup (matrix_transformation_group D.n), ∀ γ, γ ∈ Γ' ↔ γ ∈ D.norm_kronecker_eq_mul 3 ∧ g * exists_factorial_unit_threshold_of_std γ * g⁻¹ ∈ Γ.map exists_factorial_unit_threshold_of_std :=
    ⟨D.norm_kronecker_eq_mul 3 ⊓ ((Γ.map exists_factorial_unit_threshold_of_std).comap (MulAut.conj g).toMonoidHom).comap exists_factorial_unit_threshold_of_std, fun _ => Iff.rfl⟩
  obtain ⟨q, q0, hq⟩ := analytic_matrix_data.K.conj cn canonical_heights (symplectic_similitude_product_transport h)
  have l' : Sig_100 D Γ' (M * q) := ⟨Nat.mul_pos lv.1 q0, lv.2.1.mul_right q, fun β b => (h' β).2 ⟨generated_le_of_subset (lv.2.1.mul_right q) b, by
    obtain ⟨β', b', e⟩ := hq M β b
    rw [← factorial_threshold_coe, ← factorial_threshold_coe, ← L.matrix_transform_mul_1, ← L.matrix_transform_mul_1] at e
    exact ⟨β', lv.2.2.1 b', eq_mul_inv_of_mul_eq (Units.ext (Matrix.map_injective Rat.cast_injective e))⟩⟩, fun β b => ((h' β).1 b).1⟩
  have u := up D w r z Δ Γ' _ U x d s E l' n dg fun γ a b =>
    (c γ ⟨a, b⟩).imp fun t k => ⟨k.1, (h' _).2 ⟨mul_mem a (inv_mem k.2.1), k.2.2⟩⟩
  obtain ⟨n', e1, e2, -⟩ := L.group_module_condition_2 D D _ U x (symplectic_similitude_product_transport h) n
  rw [show aeval_eq_zero_iff_of_prime_relation g.1 '' D.analytic_sequence_of_auxiliary_hypotheses U x = _ from e1, mul_left_comm, ← mul_assoc]
  refine eigenvalue_norm_eq_one ⟨n', e2 ▸ pr, show ideal_tuple_condition (exists_local_analytic_test D Γ) (D.analytic_sequence_of_auxiliary_hypotheses _ _) (D.dyadic_quadratic_valuation_bound _ _) _ from ?_⟩
  rw [e2, ← e1]
  intro k f hf
  obtain ⟨t, t0, e⟩ := u k _ fun i => (exists_valuation_comparison_family D).2.2 _ Γ Γ' k _ (symplectic_similitude_product_transport h) (lv.2.2.2.trans (generated_le_of_subset (one_dvd 3)))
    (l'.2.2.2.trans (generated_le_of_subset (one_dvd 3))) (fun γ b => ((h' γ).1 b).2.imp fun γ' k => ⟨k.1, congrArg Units.val (mul_eq_of_eq_mul_inv k.2)⟩) (hf i)
  refine ⟨t, t0, Set.forall_mem_image.2 fun y m => ?_⟩
  have := e y m
  simp only [← mul_div_assoc, ← Finset.sum_div] at this
  refine (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ ?_)
  rw [show polynomial_differentiation_condition_1.com_124 g.1 = (exists_positive_trace_ratio g.1).map Complex.ofReal from Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm]
  exact (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.finite_family_of_ordered_iso (symplectic_similitude_product_transport h)) m.1).1
theorem complex_matrix_reduction_consequences (Ω : Finset (growth_subalgebra D.n ⧸ Γ.map exists_factorial_unit_threshold_of_std)) : ∀ 𝒜 : Set (growth_subalgebra D.n), (∀ g ∈ 𝒜, g ∈ lie_matrix_subgroup D ∧ ∀ γ ∈ RationalBoxApproximation D (D.analytic_sequence_of_auxiliary_hypotheses U x), ↑(exists_factorial_unit_threshold_of_std γ * g) ∈ Ω) →
    coordinate_set_bound D Γ {y | ∃ g ∈ 𝒜, y ∈ aeval_eq_zero_iff_of_prime_relation g⁻¹.1 '' D.analytic_sequence_of_auxiliary_hypotheses U x} (Ω.card * ((Δ + D.n) ^ (2 * D.n) * d)) := by
  classical
  refine Ω.strongInductionOn fun Ω ih 𝒜 h => ?_
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨g, m⟩
  · exact coordinate_set_bound_mono coordinate_bound_empty (by simp) (Nat.zero_le _)
  obtain ⟨P, hP⟩ : ∃ P : growth_subalgebra D.n ⧸ Γ.map exists_factorial_unit_threshold_of_std → Prop, ∀ o, P o ↔ ∃ γ ∈ RationalBoxApproximation D (D.analytic_sequence_of_auxiliary_hypotheses U x), ↑(exists_factorial_unit_threshold_of_std γ * g) = o := ⟨_, fun _ => Iff.rfl⟩
  choose! c c1 c2 using fun o => (hP o).1
  have a := coordinate_bound_of_conjugation cn up exists_valuation_comparison_family E lv n pr dg (inv_mem (h g m).1) ((Ω.filter P).image fun o => (c o)⁻¹) fun γ b => by
    have p := (hP _).2 ⟨_, inv_mem b, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(h g m).2 _ (inv_mem b), p⟩), inv_mem (c1 _ p).1, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p).symm
  have b := ih (Ω.filter (¬ P ·)) (Finset.filter_ssubset.2 ⟨_, (h g m).2 1 (one_mem _), not_not.2 ((hP _).2 ⟨1, one_mem _, rfl⟩)⟩)
    {a ∈ 𝒜 | ¬ P a} fun a u => ⟨(h a u.1).1, fun γ v => Finset.mem_filter.2 ⟨(h a u.1).2 γ v, fun p => u.2 ((hP _).2
      ⟨_, mul_mem (inv_mem v) (c1 _ p), QuotientGroup.eq.2 (by
        simpa only [map_mul, map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc] using QuotientGroup.eq.1 (c2 _ p))⟩)⟩⟩
  refine coordinate_set_bound_mono (coordinate_set_bound_union a b) (fun y ⟨a, u, v⟩ => (em (P a)).imp (fun p => ?_) fun p => ⟨a, ⟨u, p⟩, v⟩) ?_
  · obtain ⟨β, evr_100, blm_100⟩ := QuotientGroup.eq.1 (c2 _ p).symm
    rw [← (c1 _ p).2] at v
    obtain ⟨_, ⟨y, v, rfl⟩, rfl⟩ := v
    exact ⟨β, evr_100, _, ⟨y, v, rfl⟩, by rw [← lift_action_eq_arithmetic_action, ← lift_action_eq_arithmetic_action, ← rational_action_mul, ← rational_action_mul, blm_100, mul_assoc, mul_inv_cancel_right]⟩
  · rw [← add_mul, ← Finset.card_filter_add_card_filter_not (s := Ω) P]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right Finset.card_image_le _)
end
omit E lv

theorem finite_matrix_condition_of_modular (fx : scaling_hypothesis) : polynomial_field_descent_condition := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | is_compatible_lie_extension
  · exact coordinate_set_bound_mono coordinate_bound_empty (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have projection_eq_of_bracket_eq_zero : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ ThetaLevelHypotheses (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (3 * N ^ 2)) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.SmallRangeSequence (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i) ∧ BoundedTranscendenceData D (D.norm_kronecker_eq_mul 3) (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => det_linear_evaluations_eq_det_mul_det (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨conjugate_diagonal_quadratic_le (h1 _ g t).1, (h1 _ g t).2, v.1⟩, conjugate_diagonal_quadratic_le (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (generated_le_of_subset (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, coordinate_set_bound D Γ {y | ∃ δ, ThetaLevelHypotheses δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ aeval_eq_zero_iff_of_prime_relation g⁻¹.1 '' D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := integral_coordinate_specialization cn m is_compatible_lie_extension
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, ThetaLevelHypotheses δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (conjugate_diagonal_quadratic_le (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (conjugate_diagonal_quadratic_le (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine coordinate_set_bound_mono (coordinate_bound_finset_union ((t ×ˢ t).filter fun δ => ThetaLevelHypotheses δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ aeval_eq_zero_iff_of_prime_relation g⁻¹.1 '' D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have galois_valuation_estimate := L.lie_compatible_of_small_range (d2 0).1
    refine coordinate_set_bound_mono (complex_matrix_reduction_consequences cn up exists_valuation_comparison_family E lv galois_valuation_estimate (exists_domain_pair E.pos.1 (conjugate_diagonal_quadratic_le (h1 _ _ u₀).1) (h _ _ u₀).2.1 galois_valuation_estimate fun _ a => mem_stabilizer_of_le.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨conjugate_diagonal_quadratic_le (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ projection_eq_of_bracket_eq_zero (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := v.2.ge ((mem_fixed_locus_iff f).2 ⟨m, f⟩)
    have := ((mem_fixed_locus_iff f).1 mixed_anticommutator_eq_scaled_delta).2.exists_alg_equiv_of_fixed_values (exists_factorial_unit_threshold_of_std γ)
    rw [lift_action_eq_arithmetic_action, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (complex_coordinate_condition D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ ThetaLevelHypotheses δ x ∧ (𝒢 δ).Nonempty) ∧
      mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (3 * N ^ 2)) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 deformed_anticommutator using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (complex_coordinate_condition D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((deformed_anticommutator _ (v i)).symm.trans (e.trans (deformed_anticommutator _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((exists_valuation_comparison_family D).1 _).algebraic_relation_of_cofinite_specializations 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((mem_fixed_locus_iff (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine coordinate_set_bound_mono (coordinate_bound_finset_union fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : ThetaLevelHypotheses δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (deformed_anticommutator _ v).le ⟨1, one_mem _, _, (mem_fixed_locus_iff (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (analytic_on_complex_ball.P.one_matrix_action _).symm⟩
  have := ((mem_fixed_locus_iff f).1 b).2.exists_alg_equiv_of_fixed_values (exists_factorial_unit_threshold_of_std γ)
  rw [lift_action_eq_arithmetic_action, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, generated_le_of_subset (dvd_mul_right _ _) a, rfl⟩, _,
    (mem_fixed_locus_iff this).2 ⟨lift_action_eq_arithmetic_action γ x ▸ matrix_action_mem_of_maps_le a m, f.exists_alg_equiv_of_fixed_values _⟩, by rw [_root_.mul_inv_rev, rational_action_mul, coordinate_transform_inverse]⟩
end finite_scale_index.finitary_prime_condition.Ab
