import P.PeriodUniformization_M86938
import P.MatrixBoundsOfEntrywiseApprox_M70457
import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.ExistsUniformValuationBoundOfIsAlgebra_M40926

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.int_102
open Matrix Finset NormedSpace Filter Topology
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 WronskianValuationBounds bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData paired_transform_approximation)
open polynomial_differentiation_condition_1.A
variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A B : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {g h : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ}

variable (ρ) in
def real_linear_combination : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℝ := Fintype.linearCombination ℝ fun k => bifiltration_and_deriv_compatibility_of_over (ρ k)
theorem coordinate_map_eq_sum : optional_sum_weight ρ x = real_linear_combination ρ x := rfl
theorem rational_transform_eq (c : transform_compatible m ℚ) : bifiltration_and_deriv_compatibility_of_over c = rational_matrix_to_real_1 c := rfl
theorem extend_sum_smul (x : complex_coordinate_condition D.n ℚ) : bifiltration_and_deriv_compatibility_of_over (∑ k, x k • ρ k) = optional_sum_weight ρ (cartier_operator_of_perfect_field x) :=
  (map_sum rational_matrix_to_real_1 _ _).trans (sum_congr rfl fun _ _ => (map_smul rational_matrix_to_real_1 _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem weighted_sum_single (k : Fin D.n) : optional_sum_weight ρ (Pi.single k 1) = bifiltration_and_deriv_compatibility_of_over (ρ k) := by simp [coordinate_map_eq_sum, real_linear_combination]
theorem weighted_sum_mem_subspace {W : Submodule ℝ (transform_compatible m ℝ)} (h : ∀ k, bifiltration_and_deriv_compatibility_of_over (ρ k) ∈ W) (x) : optional_sum_weight ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem lift_one_1 : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem lift_mul_1 (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem commute_of_mem_adjoin {R : Type} [CommRing R] {c α b : transform_compatible m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem constant_of_local_ad_invariance {S : Set (transform_compatible D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ BoundedCentralizerWitness D) (o : 1 ∈ S) {O : Set (complex_coordinate_condition D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : transform_compatible D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (finite_family_of_mem_centralizer (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (mab_100 hO))] with h v w
  obtain ⟨x, a, b⟩ := w (finite_family_of_mem_centralizer (bounded_centralizer_mul_mem (l v) (bounded_centralizer_inv (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem weight_bracket_eq_commutator (x y : complex_coordinate_condition D.n ℝ) : optional_sum_weight ρ (ad D.L ℝ x *ᵥ y) = optional_sum_weight ρ x * optional_sum_weight ρ y - optional_sum_weight ρ y * optional_sum_weight ρ x := by
  have h : ∀ i j, bifiltration_and_deriv_compatibility_of_over (ρ i) * bifiltration_and_deriv_compatibility_of_over (ρ j) - bifiltration_and_deriv_compatibility_of_over (ρ j) * bifiltration_and_deriv_compatibility_of_over (ρ i) = ∑ k, (D.L.c i k j : ℝ) • bifiltration_and_deriv_compatibility_of_over (ρ k) := fun i j => by
    simpa only [rational_transform_eq, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg rational_matrix_to_real_1 (p.lie i j).1
  simp only [optional_sum_weight, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem skew_adjoint_on_insert_range : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem transpose_mul_eq_neg_mul : (bifiltration_and_deriv_compatibility_of_over a)ᵀ * bifiltration_and_deriv_compatibility_of_over ψ = -(bifiltration_and_deriv_compatibility_of_over ψ * bifiltration_and_deriv_compatibility_of_over a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, rational_matrix_to_real_transpose, rational_transform_eq] using congrArg rational_matrix_to_real_1 p.cm.2.2.1)
theorem weight_intertwine_neg (x : complex_coordinate_condition D.n ℝ) : (optional_sum_weight ρ x)ᵀ * bifiltration_and_deriv_compatibility_of_over ψ = -(bifiltration_and_deriv_compatibility_of_over ψ * optional_sum_weight ρ x) := by
  simp only [optional_sum_weight, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, rational_matrix_to_real_transpose, rational_transform_eq] using congrArg rational_matrix_to_real_1 (p.lie k k).2.1))
theorem commute_of_representation (x : complex_coordinate_condition D.n ℝ) : Commute (optional_sum_weight ρ x) (bifiltration_and_deriv_compatibility_of_over a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm rational_matrix_to_real_1) _
theorem is_unit_of_extended_map : IsUnit (bifiltration_and_deriv_compatibility_of_over ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map rational_matrix_to_real_1
theorem lift_inverse (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (is_unit_of_extended_map p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem commute_real_coordinate_matrix {c : transform_compatible m ℝ} (u : Commute c (bifiltration_and_deriv_compatibility_of_over a)) (v : Commute c (optional_sum_weight ρ y)) : Commute c (real_coordinate_matrix_1 ρ z y) :=
  (v.smul_right _).add_right (commute_of_mem_adjoin u p.cm.2.2.2.2.2.1)
theorem coordinate_matrix_intertwines (u : Lift ρ ψ a g A) (y : complex_coordinate_condition D.n ℝ) : A * real_coordinate_matrix_1 ρ z y = real_coordinate_matrix_1 ρ z (g *ᵥ y) * A := by
  simp only [real_coordinate_matrix_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, commute_of_mem_adjoin u.2.1 p.cm.2.2.2.2.2.1]
theorem lift_exp_ad (x : complex_coordinate_condition D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (optional_sum_weight ρ x)) := by
  have i := L.exp_mul_exp_neg (optional_sum_weight ρ x)
  refine ⟨?_, (commute_of_representation p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (optional_sum_weight ρ x)ᵀ = bifiltration_and_deriv_compatibility_of_over ψ * -optional_sum_weight ρ x * (bifiltration_and_deriv_compatibility_of_over ψ)⁻¹ by
      rw [mul_neg, ← weight_intertwine_neg p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (is_unit_of_extended_map p))], Matrix.exp_conj _ _ (is_unit_of_extended_map p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (is_unit_of_extended_map p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-optional_sum_weight ρ x) * optional_sum_weight ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (optional_sum_weight ρ x) = optional_sum_weight ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.has_deriv_at_deformation (optional_sum_weight ρ x) (φ := fun s : ℝ => optional_sum_weight ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (real_linear_combination ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (optional_sum_weight ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (weight_bracket_eq_commutator p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem valuation_growth_sequence_bound : ∀ h ∈ BoundedCentralizerWitness D, ∃ A, Lift ρ ψ a h A := constant_of_local_ad_invariance isPreconnected_connectedComponentIn subset_rfl one_mem_bounded_centralizer univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, lift_mul_1 (lift_exp_ad p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_neg_2, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad D.L ℝ x)), one_mul] using lift_mul_1 (lift_exp_ad p (-x)) u⟩⟩) ⟨1, lift_one_1⟩
variable (ρ z) in
omit p in
abbrev coordinate_exponent_2 (y : complex_coordinate_condition D.n ℝ) : transform_compatible m ℝ := exp ((Real.pi / 2) • real_coordinate_matrix_1 ρ z y)
theorem algebraic_coordinates_of_mem (hy : y ∈ D.X) (k : AlgebraicCoordinateData ρ ψ z y) (hx : x ∈ D.X) : AlgebraicCoordinateData ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := exists_polynomial_inverse_family hx hy
  have u := lift_exp_ad p v
  obtain ⟨i, j, -⟩ := lift_inverse p u
  generalize exp (optional_sum_weight ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [coordinate_exponent_2, ← mul_one (real_coordinate_matrix_1 ρ z _), ← j, ← mul_assoc (real_coordinate_matrix_1 ρ z _), ← coordinate_matrix_intertwines p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem commute_coordinate_exponent {c : transform_compatible m ℝ} (u : Commute c (bifiltration_and_deriv_compatibility_of_over a)) (v : Commute c (optional_sum_weight ρ y)) : Commute c (coordinate_exponent_2 ρ z y) :=
  ((commute_real_coordinate_matrix p u v).smul_right _).exp_right
theorem weighted_action_identity (hy : y ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : optional_sum_weight ρ v * coordinate_exponent_2 ρ z y = coordinate_exponent_2 ρ z y * optional_sum_weight ρ (L.affine_map_intertwines D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.mem_homogeneous_system_1 hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • real_coordinate_matrix_1 ρ z y * real_linear_combination ρ u - real_linear_combination ρ u * (Real.pi / 2) • real_coordinate_matrix_1 ρ z y = Real.pi • real_linear_combination ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← coordinate_map_eq_sum, real_coordinate_matrix_1, weight_bracket_eq_commutator p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, commute_of_mem_adjoin (commute_of_representation p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => real_linear_combination ρ v + (1 + Real.cos (Real.pi * s)) • real_linear_combination ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • real_linear_combination ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • real_linear_combination ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • real_linear_combination ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • real_coordinate_matrix_1 ρ z y * φ s - φ s * (Real.pi / 2) • real_coordinate_matrix_1 ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (real_linear_combination ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • real_coordinate_matrix_1 ρ z y)) * φ 1 * exp ((Real.pi / 2) • real_coordinate_matrix_1 ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.has_deriv_at_deformation _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, coordinate_map_eq_sum, coordinate_map_eq_sum, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.exp_mul_exp_neg, one_mul]
theorem iterated_derivation_mem_local_ring : coordinate_exponent_2 ρ z y ∈ Algebra.adjoin ℝ (rational_matrix_to_real_1 '' insert a (Set.range ρ)) := by
  have k : rational_matrix_to_real_1 '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (rational_matrix_to_real_1 '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (rational_matrix_to_real_1 '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (weighted_sum_mem_subspace (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : AlgebraicCoordinateData ρ ψ z y) (s : ∀ c : transform_compatible m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem invariant_subspace_eq_bot_or_top (W : Submodule ℚ (complex_coordinate_condition m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  exists_integral_polynomial_simple_root (skew_adjoint_on_insert_range p) p.cm.1 (iterated_derivation_mem_local_ring p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem mem_adjoin_of_commute (h : A * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A) : A ∈ Algebra.adjoin ℝ (rational_matrix_to_real_1 '' insert a (Set.range ρ)) :=
  trace_dual_reconstruction (skew_adjoint_on_insert_range p) p.cm.1 (iterated_derivation_mem_local_ring p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem mem_adjoin_of_commutes (u : A * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * A) (v : ∀ x, A * optional_sum_weight ρ x = optional_sum_weight ρ x * A) : A ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} :=
  mem_of_intertwining_equations (W := (Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}).restrictScalars ℚ).comap rational_matrix_to_real_1) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [weighted_sum_single, rational_transform_eq] using v (Pi.single i 1)⟩))

end finite_scale_index.is_adjoint_weight_basis.int_102
