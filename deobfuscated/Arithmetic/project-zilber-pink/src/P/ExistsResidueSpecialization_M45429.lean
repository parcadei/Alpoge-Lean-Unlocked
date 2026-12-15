import P.ExistsIntermediateFieldWithIndepGenera_M79667

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
section
variable {n W : ℕ} {D H : IsHypersurfacePresentation} {l : transform_compatible D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : complex_coordinate_condition D.n ℝ} {q : ℚ}
  {y : complex_coordinate_condition H.n ℝ} {γ : matrix_transformation_group D.n} {γ' : matrix_transformation_group H.n}
abbrev finite_type_countable_fibre_relations {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem map_int_matrix_mul_1 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : finite_type_countable_fibre_relations (A * B) = finite_type_countable_fibre_relations A * finite_type_countable_fibre_relations B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_transfer_injective {a b : ℕ} : Function.Injective (finite_type_countable_fibre_relations : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem denominator_eq_one_of_valuation {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : rational_matrix_bound_2 1 A) : ∃ B, finite_type_countable_fibre_relations B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem conjugate_period_lattice_iff_local {n M : ℕ} {A : transform_compatible n ℤ} : ConjugatePeriodLattice M A 1 ↔ ∃ B, finite_type_countable_fibre_relations A = 1 + (M : ℚ) • finite_type_countable_fibre_relations B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem exists_congruence_group_lift {g g' s : transform_compatible D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : rational_matrix_bound_2 1 g') (d : rational_matrix_bound_2 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := denominator_eq_one_of_valuation d', denominator_eq_one_of_valuation d
  obtain ⟨A, rfl⟩ : ∃ A, finite_type_countable_fibre_relations A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.OrderedFamilyIso D (finite_type_countable_fibre_relations A) := ⟨exists_adjoin_coeffs_of_valuation_cover.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := matrix_transfer_injective ((map_int_matrix_mul_1 _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, finite_type_countable_fibre_relations (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := fun x => Matrix.ext fun i j => by simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((canonical_heights D M).1 _).2 ⟨⟨fun x => matrix_transfer_injective ?_, ?_⟩, conjugate_period_lattice_iff_local.2 ⟨S, k⟩⟩, rfl⟩
  · rw [map_int_matrix_mul_1, map_int_matrix_mul_1, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.IntegralMatrices_2.representation_cast_eq A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (bijective_mul_vec_and_image_cover j).2)
theorem congruence_subgroup_decomposition {M : ℕ} (m : γ ∈ D.norm_kronecker_eq_mul M) : D.OrderedFamilyIso D (pairing_condition_of_abs_det_le γ) ∧ ∃ B, pairing_condition_of_abs_det_le γ = 1 + (M : ℚ) • finite_type_countable_fibre_relations B :=
  let a := ((canonical_heights D M).1 γ).1 m; ⟨(canonical_heights D M).2 γ a.1, conjugate_period_lattice_iff_local.1 a.2⟩
theorem inverse_factor_mul_eq_one (γ : matrix_transformation_group n) : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 ∧ pairing_condition_of_abs_det_le γ⁻¹ * pairing_condition_of_abs_det_le γ = 1 := lift_mul_inv_and_inv_mul γ
theorem inverse_intertwines {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : pairing_condition_of_abs_det_le γ * A = A * pairing_condition_of_abs_det_le γ') : pairing_condition_of_abs_det_le γ⁻¹ * A = A * pairing_condition_of_abs_det_le γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (inverse_factor_mul_eq_one γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (inverse_factor_mul_eq_one γ).2,
    Matrix.one_mul]
theorem intertwines_mul {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : pairing_condition_of_abs_det_le γ * A = A * pairing_condition_of_abs_det_le γ') (f : pairing_condition_of_abs_det_le δ * A = A * pairing_condition_of_abs_det_le δ') :
    pairing_condition_of_abs_det_le (γ * δ) * A = A * pairing_condition_of_abs_det_le (γ' * δ') := by
  rw [show pairing_condition_of_abs_det_le (γ * δ) = pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le δ from lift_mul_eq_lift_add _ _, show pairing_condition_of_abs_det_le (γ' * δ') = pairing_condition_of_abs_det_le γ' * pairing_condition_of_abs_det_le δ' from lift_mul_eq_lift_add _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem trace_ratio_mul_vec_comp {a b : ℕ} {A : transform_compatible a ℚ} {B : transform_compatible b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    exists_positive_trace_ratio A *ᵥ exists_positive_trace_ratio C *ᵥ u = exists_positive_trace_ratio C *ᵥ exists_positive_trace_ratio B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← matrix_transform_mul_1, ← matrix_transform_mul_1, e]
theorem arithmetic_action_block_formula (γ : matrix_transformation_group n) (u) : arithmeticAction_1 γ u = exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ u := congrArg (· *ᵥ u) (base_change_matrix_eq γ).symm
variable (D l) in
def hypersurface_coefficient_family : Submodule ℝ (complex_coordinate_condition D.n ℝ) where
  carrier := {z | exists_positive_trace_ratio l *ᵥ z = z ∧ ∀ a, exists_positive_trace_ratio l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem invariant_subspace_isometry (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) {x} (h : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {z} (a : z ∈ to_laurent_series D.n) (b : z ∈ hypersurface_coefficient_family D l) :
    exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := congruence_subgroup_decomposition m
  have r := (finite_family_of_ordered_iso_1 i).1
  have C := matrix_reduction_of_auxiliary_bounds h.1
  have g : ∀ z ∈ hypersurface_coefficient_family D l, exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ z ∈ hypersurface_coefficient_family D l := fun z b => ⟨by rw [← trace_ratio_mul_vec_comp e, b.1], fun a f => by
    rw [← one_mulVec a, ← trace_ratio_one, ← (inverse_factor_mul_eq_one γ).1, matrix_transform_mul_1, ← mulVec_mulVec]
    exact (map_commutator_expansion_1 r _ _).symm.trans (by rw [b.2 _ (by rw [← trace_ratio_mul_vec_comp (inverse_intertwines e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ hypersurface_coefficient_family D l, 𝐐[D, x] (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ u) (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [quadratic_form_of_zero_bracket ((g z b).2 x h.2), quadratic_form_of_zero_bracket (b.2 x h.2)]; exact congrArg _ (pairing_mul_vec_invariant r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, tez_100, twm_100⟩ : ∃ w ∈ to_laurent_series D.n, exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, integer_matrix_preserves_laurent_space B a, by
    rw [k, matrix_transfer_add, trace_ratio_one, real_matrix_map_smul, Top.IntegralMatrices_2.representation_cast_eq, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have analytic_tensor_entry : w ∈ hypersurface_coefficient_family D l := (smul_mem_iff _ three_ne_zero).1 (twm_100 ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.quadratic_form_pos (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.quadratic_sub_le (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ z) z
  obtain ⟨j, t⟩ := exists_integer_valuation_specialization a a
  rw [twm_100, approximate_quadratic_form_smul_diag, q z z b] at s
  have := q z w analytic_tensor_entry
  rw [ih _ (o ▸ (Nat.floor_lt (C.dot_mul_vec_nonneg_of_mem w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, quadratic_form_of_zero_bracket (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← quadratic_form_of_zero_bracket (b.2 x h.2)]; linarith)) tez_100 analytic_tensor_entry rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, twm_100] at this
  exact d (sub_eq_zero.1 (by rw [twm_100, C.scalar_eq_zero_of_zero_map (x := w) (by simpa using this), smul_zero]))
def integral_matrix_candidates (D : IsHypersurfacePresentation) (l : transform_compatible D.n ℚ) (W : ℕ) : Set (complex_coordinate_condition D.n ℝ) := {z | z ∈ to_laurent_series D.n ∧ z ∈ hypersurface_coefficient_family D l ∧ -valuation_specialization_of_integral_generator D z z ≤ W}
theorem candidate_span_mono {W' : ℕ} (w : W ≤ W') : span ℝ (integral_matrix_candidates D l W) ≤ span ℝ (integral_matrix_candidates D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure LieStructureConstants : Prop where
  L : ScaledAdjointPair_1 D H l φ ψ c q
  o : AffineRelationSystem n W D
  o' : AffineRelationSystem n W H
  d1 : rational_matrix_bound_2 1 φ
  sat : ∀ B : transform_compatible H.n ℚ, rational_matrix_bound_2 1 (φ * B) → rational_matrix_bound_2 1 B
  dp : rational_matrix_bound_2 W ψ
  dl : rational_matrix_bound_2 W l
  tez_100 : q ≤ W
  twm_100 : 1 ≤ W * q
  z : c ∈ span ℝ (integral_matrix_candidates D l W)
namespace LieStructureConstants
variable (I : LieStructureConstants n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : LieStructureConstants n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, matrix_condition_mono I.dp w, matrix_condition_mono I.dl w,
  I.tez_100.trans (Nat.cast_le.2 w), I.twm_100.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), candidate_span_mono w I.z⟩
theorem sub_one_annihilates_and_commutes_ad (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) : exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ)).mulVecLin .id)).2 (fun _ a => invariant_subspace_isometry m e (I.L.pow_mul_mem_of_span_mul_le base_point_mem_1) a.1 a.2.1) I.z
theorem exists_residue_specialization (m : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ) : ∃ γ' ∈ H.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' := by
  have Y := I.L
  have j := exi_111.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := fun γ m e x a =>
    ⟨(congruence_subgroup_decomposition m).1.2.2.2 x a.1, (trace_ratio_mul_vec_comp e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → pairing_condition_of_abs_det_le γ * φ = φ * (ψ * pairing_condition_of_abs_det_le γ * φ) := fun γ m e => minpoly_eq_of_monic_irreducible fun u => by
    obtain ⟨b, f⟩ := Y.all (A := pairing_condition_of_abs_det_le γ) (fun x a x' a' => Y.exi_103 (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.coordinate_reduction_hom, one_mulVec]
  have shifted_commutator_sandwich_eq_zero := k γ m e
  have mul_106 := k _ (inv_mem m) (inverse_intertwines e)
  obtain ⟨i, B, b⟩ := congruence_subgroup_decomposition m
  have s : ψ * pairing_condition_of_abs_det_le γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * finite_type_countable_fibre_relations B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.coordinate_reduction_hom, Matrix.mul_smul, Matrix.smul_mul]
  refine (exists_congruence_group_lift (g := ψ * pairing_condition_of_abs_det_le γ * φ) ⟨fun x => analytic_growth_of_local_bounds j ?_, fun y a => ?_⟩ (analytic_growth_of_local_bounds j (by
    rw [← Matrix.mul_assoc, ← shifted_commutator_sandwich_eq_zero, Matrix.mul_assoc, ← mul_106, ← Matrix.mul_assoc, (inverse_factor_mul_eq_one γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (mul_106 ▸ det_den_mul_1 (aeval_mul_pow_mem_int_range _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => shifted_commutator_sandwich_eq_zero.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← shifted_commutator_sandwich_eq_zero, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← shifted_commutator_sandwich_eq_zero, Matrix.mul_assoc _ φ, ← shifted_commutator_sandwich_eq_zero]
  · obtain ⟨y', p, f⟩ := Y.lie_bracket_intertwining (fx γ m e _ (Y.pow_mul_mem_of_span_mul_le a)).1 (fx γ m e _ (Y.pow_mul_mem_of_span_mul_le a)).2
    rw [mulVec_add, I.sub_one_annihilates_and_commutes_ad m e, add_left_inj, trace_ratio_mul_vec_comp shifted_commutator_sandwich_eq_zero] at f
    exact ((Y.intertwine_and_conjugate_hom _).symm.trans ((congrArg _ f).trans (Y.intertwine_and_conjugate_hom _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at shifted_commutator_sandwich_eq_zero
  exact smul_right_injective _ (by norm_num) shifted_commutator_sandwich_eq_zero ▸ det_den_mul_1 (aeval_mul_pow_mem_int_range B) I.d1
theorem exists_commuting_span_generators (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ EvenHeightInequalities H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ EvenHeightInequalities D (exists_positive_trace_ratio φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    exists_positive_trace_ratio φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(exists_positive_trace_ratio φ).mulVecLin '' S ∪ integral_matrix_candidates D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.tez_100 (s a) m)
    fun z a => ⟨a.1, (quadratic_form_of_zero_bracket (a.2.1.2 _ (I.L.pow_mul_mem_of_span_mul_le m).2)).trans_le (a.2.2.trans ((diagonal_exponent_le_add_one I.o.exists_rescaled_parameter_bounds k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.homogeneous_eval_normalize a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.weighted_growth_inequality a), is_term_fintype_sum (p.2.1.2 _ (I.L.weighted_growth_inequality b)), r.2.1.2 _ p.2.1.1]
end LieStructureConstants
theorem exists_nonzero_specialization_factor (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, LieStructureConstants n W D H l φ ψ c q → ∀ y ∈ H.X,
    (GermExpressionBound H W y → GermExpressionBound D (W ^ k) (exists_positive_trace_ratio φ *ᵥ y + c)) ∧ (GermExpressionBound D W (exists_positive_trace_ratio φ *ᵥ y + c) → GermExpressionBound H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := exists_commuting_fixed_spanning_set w z n
  obtain ⟨c2, b⟩ := germ_expression_bound_of_commuting_span w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := a H W y (pairing_condition_of_abs_det_le 1) I.o' s (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans I.o.2.2.2))
      ((arithmetic_action_block_formula 1 y).symm.trans ((congrArg (· *ᵥ y) matrix_lift_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, matrix_submodule_bound_combined⟩ := I.exists_commuting_span_generators (k := c1 + 2) m (s1.trans (even_height_inequalities_mono (pow_le_restrict_scalars I.o.exists_rescaled_parameter_bounds (by omega)))) mul_vec_eq_zero_of_det_ne_zero
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.pow_mul_mem_of_span_mul_le m).1 t1 (matrix_submodule_bound_combined fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := a D W _ l I.o s I.L.i I.dl (I.L.pow_mul_mem_of_span_mul_le m).2
  obtain ⟨k, com_109, e⟩ := I.L.exi_145 I.dp I.twm_100 m
  refine b H _ y ((k • (exists_positive_trace_ratio ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ com_109).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • exists_positive_trace_ratio ψ *ᵥ u, k • exists_positive_trace_ratio ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.bracket_map_of_fixed_vector (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.intertwine_and_conjugate_hom, I.L.trace_matrix_mul_vec_eq_zero, add_zero] using
    apply_mem_span_image_of_mem_span (k • (exists_positive_trace_ratio ψ).mulVecLin) mul_vec_eq_zero_of_det_ne_zero
end
variable {D H : IsHypersurfacePresentation} {n W : ℕ} {T r : ℝ}
theorem exists_automorphism_independent (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : SubspaceDivisorData D r p a) (v : SubspaceDivisorData D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := padic_inv_norm_le_of_dvd l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, SubspaceDivisorData D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (power_series_map_of_derivations (matrix_reduction_of_auxiliary_bounds m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (matrix_reduction_of_auxiliary_bounds m).quadratic_add_rat_smul (p - a) a
      rw [sub_add_cancel, quotient_mk_eq_of_eventually_eq a (p - a)] at this
      linarith [u.2, quadratic_value_le_dimension (mem_homogeneous_system_1 m)]) ((matrix_reduction_of_auxiliary_bounds m).dot_mul_vec_nonneg_of_mem v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((quadratic_value_le_dimension (mem_homogeneous_system_1 m')).trans (nat_cast_le_pow_of_le l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((quotient_mk_eq_of_eventually_eq _ _ _).trans_le u.2) (by positivity))
  have lift_compatibility_of_intertwining := (power_series_map_of_derivations (matrix_reduction_of_auxiliary_bounds u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((matrix_reduction_of_auxiliary_bounds u.1).dot_mul_vec_nonneg_of_mem _) (by positivity))
  have level_subgroup_of_matrix_and_polynomial := (matrix_reduction_of_auxiliary_bounds m').quadratic_sub_le (p - b) (p - a)
  have polynomial_bound_of_joint_filtration := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have determinant_bounds_of_local_subgroups := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, quotient_mk_eq_of_eventually_eq b (p - b)] at level_subgroup_of_matrix_and_polynomial
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem sum_pow_le_power (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem add_two_pow_le_pow (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  sum_pow_le_power (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem exists_theta_wronskian_bound (h : wronskian_bounded_approximation) (n : ℕ) : ∃ k, ∀ W D l y, AffineRelationSystem n W D → D.OrderedFamilyIso D l → rational_matrix_bound_2 W l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) →
    ∃ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), WronskianValuationBounds D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, wronskian_valuation_bounds_mono a.2.1
    ((add_two_pow_le_pow o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem exists_wronskian_bound (h : wronskian_bounded_approximation) (n : ℕ) : ∃ k, ∀ W D, AffineRelationSystem n W D → ∃ x, WronskianValuationBounds D (W ^ (k + 1)) x := (exists_theta_wronskian_bound h n).imp fun _ h W D o =>
  (h W D (pairing_condition_of_abs_det_le 1) _ o (congruence_subgroup_decomposition (M := 3) (one_mem _)).1 (matrix_condition_mono (aeval_mul_pow_mem_int_range _) (one_le_two.trans o.2.2.2))
    ⟨base_point_mem_1, by rw [base_change_matrix_eq, matrix_lift_one, one_mulVec]⟩).imp fun _ a => a.2
theorem exists_common_coordinate_indexing (w : adjoint_differential_measure_condition) (h : wronskian_bounded_approximation) (z : intermediate_field_valuation_extension_property) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, LieStructureConstants n W D H l φ ψ c q → Sig_100 D Γ W →
    ∃ Γ', Sig_100 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ := by
  obtain ⟨c0, s⟩ := exists_subst_hom_preserving_constant w n
  obtain ⟨c1, h⟩ := exists_wronskian_bound h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, w⟩ := w n
  obtain ⟨b, evr_100, blm_100⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * curve_point_vanishing_of_fiber_hypotheses + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, exists_rational_intertwiner_of_weight_vanishing⟩ := h W H I.o'
  have tez_100 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono tez_100
  replace v : Sig_100 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans tez_100⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v exists_rational_intertwiner_of_weight_vanishing
  have t := I.o.exists_rescaled_parameter_bounds
  replace tez_100 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (matrix_transformation_group H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' ∧ pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', intertwines_mul e e', intertwines_mul f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [pairing_condition_of_abs_det_le], by simp [pairing_condition_of_abs_det_le]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, inverse_intertwines e, inverse_intertwines f⟩ }
  have t1 : ∀ δ : H.norm_kronecker_eq_mul 3, WronskianValuationBounds H W (exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! wronskian_valuation_bounds_transform (N := 1) (congruence_subgroup_decomposition (inv_mem δ.2)).1 (inv_eq_right_inv (inverse_factor_mul_eq_one δ.1).2 ▸ aeval_mul_pow_mem_int_range _) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 lift_compatibility_of_intertwining _ level_subgroup_of_matrix_and_polynomial using fun δ : H.norm_kronecker_eq_mul 3 => s2 l _ I.L.i (matrix_condition_mono I.dl tez_100) (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, mem_subfield_of_algebraic_sequence, -⟩ := I.exists_commuting_span_generators (t1 δ).1 subset_rfl (span_height_vectors_eq_top B trivial)
    exact wronskian_bounds_of_group_data I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).exists_rescaled_parameter_bounds (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).1 (span_mono u1 mem_subfield_of_algebraic_sequence) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (pow_le_restrict_scalars t evr_100)))
  have j : Function.Injective fun a : H.norm_kronecker_eq_mul 3 ⧸ Γ'.subgroupOf (H.norm_kronecker_eq_mul 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) = pairing_condition_of_abs_det_le (γ δ')⁻¹ * pairing_condition_of_abs_det_le (γ δ) := lift_mul_eq_lift_add _ _
    have e1 : pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) * l = l * pairing_condition_of_abs_det_le ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← lift_compatibility_of_intertwining, e, ← mul_one (p δ').1, ← (inverse_factor_mul_eq_one (γ δ')).1, ← mul_assoc (p δ').1, lift_compatibility_of_intertwining, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (inverse_factor_mul_eq_one _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.exists_residue_specialization (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have constantZero_1 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have mul_106 := exists_automorphism_independent I.o.1 t ((finite_family_of_congruent_lift (v.1 (g1 δ))).2 _ (I.L.pow_mul_mem_of_span_mul_le (t1 δ).1).1) ((finite_family_of_congruent_lift (v.1 (g1 δ'))).2 _ (I.L.pow_mul_mem_of_span_mul_le (t1 δ').1).1)
      (e ▸ level_subgroup_of_matrix_and_polynomial δ) (level_subgroup_of_matrix_and_polynomial δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 constantZero_1.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), lift_mul_eq_lift_add, ← mulVec_mulVec, ← mulVec_sub, quadratic_form_map_mul_vec (finite_family_of_congruent_lift (v.1 (g1 δ'))).1, ← base_change_matrix_eq,
      show bifiltration_and_deriv_compatibility_of_over _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (trace_ratio_mul_vec_comp e2 _) (I.sub_one_annihilates_and_commutes_ad (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.eventually_bounded_family_relation_of_mem_adjoin, I.L.intertwine_and_conjugate_hom, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at mul_106
    rw [deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product, arithmetic_action_block_formula, mulVec_mulVec, ← matrix_transform_mul_1, show pairing_condition_of_abs_det_le _ * pairing_condition_of_abs_det_le δ'.1⁻¹ = pairing_condition_of_abs_det_le γ' * pairing_condition_of_abs_det_le δ.1⁻¹ from (lift_mul_eq_lift_add _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (lift_mul_eq_lift_add _ _)), matrix_transform_mul_1, ← mulVec_mulVec] at k
    have z0 := (matrix_reduction_of_auxiliary_bounds (t1 δ').1).dot_mul_vec_nonneg_of_mem (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ') *ᵥ exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ.1⁻¹) *ᵥ y - exists_positive_trace_ratio (pairing_condition_of_abs_det_le δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k mul_106 z0
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.twm_100 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left mul_106 (by positivity)))
    have := (zero_free_polydisc_mul t (by exact_mod_cast add_two_pow_le_pow I.o.2.2.2 le_rfl le_rfl curve_point_vanishing_of_fiber_hypotheses : (W + W + 2 : ℝ) ^ curve_point_vanishing_of_fiber_hypotheses ≤ _) ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by positivity)).trans
      (pow_le_restrict_scalars (j := b + 1) t (blm_100.trans b.le_succ))
    have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at scaled_product_le_scaled_sq
    exact (scaled_product_le_scaled_sq.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.exists_residue_specialization (v.1 a) f
    Units.ext (matrix_transfer_injective (analytic_growth_of_local_bounds (exi_111.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (sum_pow_le_power I.o.2.2.2 tez_100 tez_100 le_rfl c2)))⟩, fun _ => .rfl⟩

end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
