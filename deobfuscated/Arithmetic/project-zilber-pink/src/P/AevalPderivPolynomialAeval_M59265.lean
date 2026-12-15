import P.BoundedLatticePairs_M83427
import P.EtaleSolutionProductRatio_M62636
import P.ExistsInvolutiveOrthogonalComplement_M09712
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E.ContinuousPrimeFamilies
open Matrix Filter Topology finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {n : ℕ} {L : IntegralLieBracket n}

theorem exists_bounded_homogeneous_matrix (A : transform_compatible n ℤ) (m : ℕ) : ∃ C : transform_compatible n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem valuation_le_of_power_ratio_mem (C : transform_compatible n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : transform_compatible n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : transform_compatible n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : transform_compatible n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (h_arg_4640 e1.symm))
where h_arg_4640 {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem mul_vec_eq_zero_of_det_ne_zero (S T : transform_compatible n ℤ) (h : S.det ≠ 0) (b : complex_coordinate_condition n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem invariant_subspace_isometry (b : complex_coordinate_condition n K) (m : ℕ) : m ≠ 0 → ∀ A : transform_compatible n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have spe_100 : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, spe_100] at e
      have finite_prime_condition_of_max_valuation_diff := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at finite_prime_condition_of_max_valuation_diff
      exact mul_vec_eq_zero_of_det_ne_zero _ _ (valuation_le_of_power_ratio_mem _ (by norm_num)) b finite_prime_condition_of_max_valuation_diff
    · obtain ⟨C, e1⟩ := exists_bounded_homogeneous_matrix A m
      rw [e1] at e
      exact mul_vec_eq_zero_of_det_ne_zero _ _ (valuation_le_of_power_ratio_mem C h) b e

def ThetaOrbitSeparation (V : Set (complex_coordinate_condition n K)) (V' : Submodule K (complex_coordinate_condition n K)) : Submodule K (transform_compatible n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem map_integral_transform (γ : matrix_transformation_group n) : (pairing_condition_of_abs_det_le γ.1).map (Rat.cast : ℚ → K) = exists_congruent_lift_of_small_coordinates K γ := by
  ext i j; simp [pairing_condition_of_abs_det_le]

theorem lie_submodule_of_normalizer_reduction {Γ : Subgroup (matrix_transformation_group n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = pairing_condition_of_abs_det_le γ.1 - 1})
    (S : Submodule K (transform_compatible n K)) (hS : ∀ γ ∈ Γ, exists_congruent_lift_of_small_coordinates K γ - 1 ∈ S) (y : complex_coordinate_condition n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = pairing_condition_of_abs_det_le γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← map_integral_transform] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem aev_100 {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (X : transform_compatible n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → transform_compatible n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ SurjectiveParabolicLieEndomorphism L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine exists_ad_eq_of_derivation blo_104 fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (matrix_to_derivation_polynomial L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : transform_compatible n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, ad_add_3, ad_smul_of_comm_ring, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open comm_ring_condition

variable (l) in
def exists_generic_point_of_prime (Γ : Subgroup (matrix_transformation_group n)) : Submonoid (transform_compatible n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = exists_congruent_lift_of_small_coordinates ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, matrix_lift_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (lift_mul_eq_lift_add γ δ).symm⟩

theorem normalized_inverse_of_generic_point (Γ : Subgroup (matrix_transformation_group n)) : has_normalized_inverse_data (exists_generic_point_of_prime l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(padic_inv_norm_le_of_dvd zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, lift_mul_inv_and_inv_mul γ⟩

theorem exists_finite_valuation_neighborhood : continuous_differential_condition_3 := by
  intro D l _ Γ le sp
  have weighted_projectors_mul_inverse : ∀ γ ∈ Γ, real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice 3 γ.1 1 := fun γ m => ((canonical_heights D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ exists_generic_point_of_prime l Γ, SurjectiveParabolicLieEndomorphism D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact mul_ad_eq_ad_mul (weighted_projectors_mul_inverse γ m).1
  have norm_sq_mul_pow_le_sum_of_squares := normalized_inverse_of_generic_point (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (complex_coordinate_condition D.n ℚ_[l]), ∀ x, x ∈ W ↔ automorphy_factor_submodule l (exists_generic_point_of_prime l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(sum_eval_partial_derivatives l (exists_generic_point_of_prime l Γ)).comap (matrix_to_derivation_polynomial D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ ThetaOrbitSeparation (W : Set (complex_coordinate_condition D.n ℚ_[l])) W := lie_submodule_of_normalizer_reduction sp _ fun γ m x homogeneous_relation_matrix => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) homogeneous_relation_matrix
    rw [congruent_lift_transformation (weighted_projectors_mul_inverse γ m).1]
    exact ((hW x).1 homogeneous_relation_matrix).conj norm_sq_mul_pow_le_sum_of_squares ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (lift_mul_inv_and_inv_mul γ).1
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b combine_algebra_blocks => by
    have shifted_commutator_sandwich_eq_zero : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w monodromy_sup =>
      eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := ad_skew_adjoint (L := D.L) w (Pi.single i 1) b
        rw [ad_mul_vec_eq_neg_swap, neg_dotProduct, (def_101 W b).1 combine_algebra_blocks _ (id _ w monodromy_sup), neg_inj] at e
        simpa using e.symm)
    have mul_106 : ∀ y, ad D.L ℚ_[l] y ∈ ThetaOrbitSeparation {b} ⊥ := lie_submodule_of_normalizer_reduction sp _ fun γ m x homogeneous_relation_matrix => by
      obtain rfl : x = b := homogeneous_relation_matrix
      obtain ⟨j, eventually_eq_of_equal_invariants, analytic_comparison_of_trace⟩ := exists_uniform_valuation_bound_of_is_algebraic norm_sq_mul_pow_le_sum_of_squares ⟨γ, m, rfl⟩ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := eta_100 (l := l) analytic_comparison_of_trace.le
      have map_tensor_action_1 : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ exists_generic_point_of_prime l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show exists_congruent_lift_of_small_coordinates ℚ_[l] γ ∈ exists_generic_point_of_prime l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := aev_100 D.mem X _ a (fun k => ⟨pow_ne_zero k analytic_at_of_local_condition, hm _ (map_tensor_action_1 k)⟩) weight_lt_of_forall_direction_lt a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (shifted_commutator_sandwich_eq_zero w ((hW w).2 (automorphy_factor_submodule.limit_mem_automorphy_submodule map_tensor_action_1 a2))) i)
      have e2 : (exists_congruent_lift_of_small_coordinates ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (weighted_projectors_mul_inverse γ m).2
      have spe_100 : γ.1 - 1 = (3 : ℤ) • (of A : transform_compatible D.n ℤ) := Matrix.ext fun p q => hA p q
      have finite_prime_condition_of_max_valuation_diff := invariant_subspace_isometry x j eventually_eq_of_equal_invariants.ne' (of A) (by rw [← spe_100, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← spe_100, map_sub, map_one] at finite_prime_condition_of_max_valuation_diff
      exact finite_prime_condition_of_max_valuation_diff
    refine eq_zero_of_ad_eq_zero D.mem (exists_endomorphism_of_transcendence_basis fun u v => ?_)
    rw [ad_mul_vec_eq_neg_swap, show ad D.L ℚ_[l] v *ᵥ b = 0 from mul_106 v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← ist_100 W, def_101]
    intro x homogeneous_relation_matrix
    rw [z x homogeneous_relation_matrix, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := comm_ring_condition.exists_finite_valuation_neighborhood (l := l) norm_sq_mul_pow_le_sum_of_squares {g | SurjectiveParabolicLieEndomorphism D.L g} (fun g m x homogeneous_relation_matrix => (hm g m).mul homogeneous_relation_matrix) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := aev_100 D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g integral_projection_criterion d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g integral_projection_criterion.2 ((matrix_norm_lt_iff e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [complex_linear_map_of_rational, map_integral_transform]
  exact (matrix_norm_lt_iff e').1 d'

end finite_scale_index.E.ContinuousPrimeFamilies
