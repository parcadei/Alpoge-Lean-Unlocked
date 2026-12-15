import P.AlgebraicIndependentOfAdjoinEqTop_M28286
import P.FaithfulKillingRepresentation_M93877
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
open Matrix Set finite_scale_index.growth_subalgebra.coordinate_relation_set
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : OrbitChartFamily n K} {g g' : transform_compatible n K} {x y : complex_coordinate_condition n K} {d : Fin n → ℤ} {S S' S'' : Set ℤ}
variable (A) in
structure NondegenerateAdjointRepresentation : Prop where
  alt : ∀ x y, A x *ᵥ y = -(A y *ᵥ x)
  exists_integral_commutator_expansion : ∀ x y, A (A x *ᵥ y) = A x * A y - A y * A x
  nd : ∀ y, (∀ x, (A x * A y).trace = 0) → y = 0
variable (A) in
def SurjectiveParabolicLieEndomorphism (g : transform_compatible n K) : Prop := ∀ x, g * A x = A (g *ᵥ x) * g
variable (A) in
def ConvexEquivariantParametrization : transform_compatible n K := of fun a b => (A (Pi.single a 1) * A (Pi.single b 1)).trace
theorem map_eq_sum_single (y : complex_coordinate_condition n K) : A y = ∑ i, y i • A (Pi.single i 1) := (congrArg A (pi_eq_sum_univ' y)).trans (by simp only [map_sum, map_smul])
theorem pairing_mul_vec_eq_trace (y : complex_coordinate_condition n K) (a) : (ConvexEquivariantParametrization A *ᵥ y) a = (A (Pi.single a 1) * A y).trace := by
  rw [map_eq_sum_single y, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mul_comm (y _)]; rfl
theorem selector_eq_iff_eventually_eq (x y : complex_coordinate_condition n K) : x ⬝ᵥ ConvexEquivariantParametrization A *ᵥ y = (A x * A y).trace := by
  rw [map_eq_sum_single x, Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, ← pairing_mul_vec_eq_trace]; rfl
theorem SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (h : SurjectiveParabolicLieEndomorphism A g) (x y) : g *ᵥ A x *ᵥ y = A (g *ᵥ x) *ᵥ g *ᵥ y := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem SurjectiveParabolicLieEndomorphism.mul (h : SurjectiveParabolicLieEndomorphism A g) (h' : SurjectiveParabolicLieEndomorphism A g') : SurjectiveParabolicLieEndomorphism A (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem SurjectiveParabolicLieEndomorphism.exi_104 (h : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) : SurjectiveParabolicLieEndomorphism A g' := fun x => by
  have := h (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [← mul_one (g' * _), ← e, mul_assoc, ← mul_assoc (A x), ← this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem SurjectiveParabolicLieEndomorphism.trdeg_of_independent_coordinate_polynomials (h : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) (x y) : (A x * A (g *ᵥ y)).trace = (A y * A (g' *ᵥ x)).trace := by
  rw [← mul_one (A (g *ᵥ y)), ← e, ← mul_assoc _ g, ← h, ← mul_assoc, trace_mul_comm, ← mul_assoc, h.exi_104 e, mul_assoc, ← mul_assoc g',
    mul_eq_one_comm.1 e, one_mul, trace_mul_comm]
theorem SurjectiveParabolicLieEndomorphism.aeval_zero_of_universal_vanishing (h : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) {k : ℕ} (z : A x ^ k = 0) : A (g *ᵥ x) ^ k = 0 := by
  rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (h x) k).eq, z, mul_zero, zero_mul]
theorem SurjectiveParabolicLieEndomorphism.cexp (h : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) (z : IsNilpotent (A x)) : g * exp (A x) = exp (A (g *ᵥ x)) * g := by
  obtain ⟨k, z⟩ := z
  rw [IsNilpotent.exp_eq_sum z, IsNilpotent.exp_eq_sum (h.aeval_zero_of_universal_vanishing e z), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (h x) i).eq]
theorem bounded_ratio_multiplier_of_joint_hypotheses (h : ∀ i b, g *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (g *ᵥ Pi.single i 1) *ᵥ g *ᵥ Pi.single b 1) : SurjectiveParabolicLieEndomorphism A g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, map_sum, Finset.sum_mul]
  rw [map_eq_sum_single, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul, map_smul, mul_smul_comm, smul_mul_assoc, Matrix.ext_of_mulVec_single (M := g * A (Pi.single i 1))
      (N := A (g *ᵥ Pi.single i 1) * g) fun b => by rw [← mulVec_mulVec, h, mulVec_mulVec]]
section
variable (l : NondegenerateAdjointRepresentation A)
include l
theorem NondegenerateAdjointRepresentation.exists_adjoin_coeffs_of_valuation_cover : IsUnit (ConvexEquivariantParametrization A).det := isUnit_iff_ne_zero.2 fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  exact a (l.nd v fun x => by rw [← selector_eq_iff_eventually_eq, b, dotProduct_zero])
theorem NondegenerateAdjointRepresentation.rep (φ : complex_coordinate_condition n K →ₗ[K] K) : ∃ y, ∀ x, (A x * A y).trace = φ x := ⟨(ConvexEquivariantParametrization A)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [← selector_eq_iff_eventually_eq, mulVec_mulVec, mul_nonsing_inv _ l.exists_adjoin_coeffs_of_valuation_cover, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem NondegenerateAdjointRepresentation.inj (h : A y = 0) : y = 0 := l.nd y fun x => by rw [h, mul_zero, trace_zero]
theorem NondegenerateAdjointRepresentation.exi_104 (x y z) : (A (A x *ᵥ y) * A z).trace = -(A y * A (A x *ᵥ z)).trace := by
  rw [l.exists_integral_commutator_expansion, l.exists_integral_commutator_expansion, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (A y) (A z)]
theorem NondegenerateAdjointRepresentation.paired_bounds_of_parity_reduction {δ : transform_compatible n K} (h : ∀ x, A (δ *ᵥ x) = δ * A x - A x * δ) : ∃ y, δ = A y := by
  obtain ⟨y, e⟩ := l.rep (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ A)
  refine ⟨y, Matrix.ext_of_mulVec_single fun b => sub_eq_zero.1 (l.nd _ fun a => ?_)⟩
  have : _ = (A (A (Pi.single b 1) *ᵥ a) * δ).trace := e (A (Pi.single b 1) *ᵥ a)
  rw [l.exists_integral_commutator_expansion] at this
  rw [map_sub, h, l.exists_integral_commutator_expansion]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (A a) _ (A (Pi.single b 1))] at this ⊢
  exact sub_eq_zero.2 this.symm
theorem NondegenerateAdjointRepresentation.sq_le_sum_norm_pow_sq (h : IsNilpotent (A x)) : ∃ z, A x *ᵥ A x *ᵥ z = x := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (A x * A x).mulVecLin) (x := x)
    (fun ⟨z, e⟩ => f ⟨z, (mulVec_mulVec _ _ _).trans e⟩) inferInstance
  obtain ⟨y, hy⟩ := l.rep φ
  have z : A x *ᵥ A x *ᵥ y = 0 := l.nd _ fun v => by
    have : φ ((A x * A x) *ᵥ v) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, l.exi_104, l.exi_104, neg_neg] at this
  refine p ?_
  rw [← hy, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (nilpotent_mul_of_commuting_commutator K (Y := A (A x *ᵥ y)) h (by rw [l.exists_integral_commutator_expansion, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← l.exists_integral_commutator_expansion, z, map_zero])))).eq_zero
theorem NondegenerateAdjointRepresentation.parabolic_lie_automorphism_exp_of_nilpotent_ad (h : IsNilpotent (A x)) : SurjectiveParabolicLieEndomorphism A (exp (A x)) := fun y => by
  have n1 := (local_operators_commute _ _).isNilpotent_add (matrix_difference_condition.aeval_zero_of_universal_vanishing h) (differential_matrix_identity_1.aeval_zero_of_universal_vanishing h)
  have c1 := (left_mul_commutes_with_right_action (A x) (A x)).add_right (left_mul_commutes_with_matrix_operator (A x) (A x))
  have power_growth_estimate_of_le_pow := c1.isNilpotent_sub (minimal_polynomial_matrix_identity.aeval_zero_of_universal_vanishing h) n1
  obtain ⟨c, e, f⟩ := family_count_of_projector_bound power_growth_estimate_of_le_pow
  have z : (left_mul_linear_map (A x) - (ad_commutes_with_local_operators (A x) + mem_theta_addition_law_iff (A x))) A = 0 := LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply, l.exists_integral_commutator_expansion, sub_add_cancel, sub_self, LinearMap.zero_apply]
  have := IsNilpotent.exp_add_of_commute (c1.sub_left rfl).symm n1 power_growth_estimate_of_le_pow
  rw [add_sub_cancel, e, mul_assoc, (f _ rfl).eq, IsNilpotent.exp_add_of_commute (local_operators_commute _ _) (matrix_difference_condition.aeval_zero_of_universal_vanishing h) (differential_matrix_identity_1.aeval_zero_of_universal_vanishing h), ← minimal_polynomial_matrix_identity.exp h, ← matrix_difference_condition.exp h,
    ← differential_matrix_identity_1.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this A) y
  simpa only [Module.End.mul_apply, LinearMap.add_apply, z, map_zero, add_zero, Module.End.one_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply] using this
theorem NondegenerateAdjointRepresentation.log_abs_eq_neg_weight_mul_ord (h : SurjectiveParabolicLieEndomorphism A g) (u : IsNilpotent (g - 1)) : ∃ z, IsNilpotent (A z) ∧ g = exp (A z) := by
  obtain ⟨k, u⟩ := u
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, -⟩ := exists_nilpotent_log_of_unipotent k (g - 1) (by rw [pow_succ, u, zero_mul])
  rw [add_sub_cancel] at power_growth_estimate_of_le_pow
  have := (commuting_nilpotent_derivation_reduction (minimal_polynomial_matrix_identity (n := n) (K := K)) matrix_difference_condition differential_matrix_identity_1 left_mul_commutes_with_right_action left_mul_commutes_with_matrix_operator local_operators_commute (one_mul 1) (one_mul 1) (.one_left N) n1
    (Polynomial.irreducible_X_sub_C (1 : K)).squarefree (by simp) (β := A) (LinearMap.ext fun x => by
      rw [one_mul, power_growth_estimate_of_le_pow, Module.End.mul_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply]; exact h x)).2
  obtain ⟨z, rfl⟩ := l.paired_bounds_of_parity_reduction (δ := N) fun x => eq_sub_of_add_eq (by
    have := (LinearMap.congr_fun this x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply] at this)
  exact ⟨z, n1, power_growth_estimate_of_le_pow.symm⟩
end
variable (K) in
def derivation_eq_on_transcendence_basis (d : Fin n → ℤ) : transform_compatible n K := diagonal fun a => (d a : K)
theorem extend_derivation_neg : derivation_eq_on_transcendence_basis K (-d) = -derivation_eq_on_transcendence_basis K d := by simp [derivation_eq_on_transcendence_basis]
variable (A) in
def DualDerivationBasis (d : Fin n → ℤ) : Prop := ∀ i a b, A (Pi.single i 1) a b ≠ 0 → d a = d i + d b
theorem diagonal_mul_vec_single (v : Fin n → K) (i) : diagonal v *ᵥ Pi.single i 1 = v i • (Pi.single i 1 : complex_coordinate_condition n K) := by
  ext a; by_cases e : a = i <;> simp [e]
theorem exists_uniform_residue_bound (h : g = g') (a b) : g a b = g' a b := by rw [h]
theorem NondegenerateAdjointRepresentation.bounded_complexity_of_uniform_implication (l : NondegenerateAdjointRepresentation A) (h : A x = derivation_eq_on_transcendence_basis K d) : DualDerivationBasis A d := fun i a b z => by
  have := l.exists_integral_commutator_expansion x (Pi.single i 1)
  rw [h, derivation_eq_on_transcendence_basis, diagonal_mul_vec_single, map_smul] at this
  have := exists_uniform_residue_bound this a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at this
  exact Int.cast_injective (α := K) (mul_right_cancel₀ z (by push_cast; linear_combination -this))
variable (K d S) in
def valuation_tuple_equivalent : Submodule K (complex_coordinate_condition n K) where
  carrier := {y | ∀ a, d a ∉ S → y a = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (K d S) in
def WeightedIrreducibilityBounds : Submodule K (transform_compatible n K) where
  carrier := {g | ∀ a b, d a - d b ∉ S → g a b = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
theorem valuation_mul_vec_lt_one (h : g ∈ WeightedIrreducibilityBounds K d S) (h' : y ∈ valuation_tuple_equivalent K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g *ᵥ y ∈ valuation_tuple_equivalent K d S'' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases c : d b ∈ S'
    · rw [h a b fun z => f (sub_add_cancel (d a) _ ▸ k _ z _ c), zero_mul]
    · rw [h' b c, mul_zero]
theorem weighted_bounds_mul (h : g ∈ WeightedIrreducibilityBounds K d S) (h' : g' ∈ WeightedIrreducibilityBounds K d S') (k : ∀ s ∈ S, ∀ t ∈ S', s + t ∈ S'') : g * g' ∈ WeightedIrreducibilityBounds K d S'' := fun a b f =>
  Matrix.mul_apply.trans (Finset.sum_eq_zero fun s _ => by
    by_cases c : d s - d b ∈ S'
    · rw [h a s fun z => f (sub_add_sub_cancel (d a) _ _ ▸ k _ z _ c), zero_mul]
    · rw [h' s b c, mul_zero])
theorem derivation_image_mem_weight_space (r : DualDerivationBasis A d) (h : y ∈ valuation_tuple_equivalent K d S) : A y ∈ WeightedIrreducibilityBounds K d S := map_eq_sum_single (A := A) y ▸ sum_mem fun i _ => by
  by_cases c : d i ∈ S
  · exact Submodule.smul_mem _ _ fun a b f => by_contra fun z => f (by rwa [r i a b z, add_sub_cancel_right])
  · rw [h i c, zero_smul]; exact zero_mem _
theorem single_mem_of_index_mem {b} (h : d b ∈ S) : (Pi.single b 1 : complex_coordinate_condition n K) ∈ valuation_tuple_equivalent K d S := fun _ f => Pi.single_eq_of_ne (fun z => f (by rwa [z])) _
theorem nilpotent_of_negative_weights (h : g ∈ WeightedIrreducibilityBounds K d (Iio 0)) : IsNilpotent g := by
  have : ∀ k : ℕ, g ^ (k + 1) ∈ WeightedIrreducibilityBounds K d (Iio (-k)) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact weighted_bounds_mul ih h fun s a t b => by simp only [mem_Iio] at *; omega
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => (d p.2 - d p.1).toNat
  exact ⟨B + 1, Matrix.ext fun a b => this B a b (by have := hB (a, b); simp only [mem_Iio] at *; omega)⟩
theorem nilpotent_of_nonzero_weight (r : DualDerivationBasis A d) {j} (h : d j ≠ 0) : IsNilpotent (A (Pi.single j 1)) := h.lt_or_gt.elim (fun c => nilpotent_of_negative_weights (derivation_image_mem_weight_space r (single_mem_of_index_mem c))) fun c =>
  nilpotent_of_negative_weights (d := -d) (derivation_image_mem_weight_space (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) (single_mem_of_index_mem (neg_neg_of_pos c)))
theorem entry_eq_zero_of_weight_lt (h : g - 1 ∈ WeightedIrreducibilityBounds K d (Iio 0)) (a b) (e : d b < d a) : g a b = 0 := by
  have := h a b (by simp only [mem_Iio]; omega)
  rwa [Matrix.sub_apply, one_apply_ne fun z => by simp [z] at e, sub_zero] at this
theorem normalized_inverse_bound (h : ∀ a b, d a < d b → g a b = 0) (e : g * g' = 1) (a b) (f : d a < d b) : g' a b = 0 := by
  haveI := invertibleOfRightInverse _ _ e
  rw [← inv_eq_right_inv e]
  exact blockTriangular_inv_of_blockTriangular (b := -d) (fun a b c => h a b (neg_lt_neg_iff.1 c)) (neg_lt_neg f)
theorem mat_110 (r : DualDerivationBasis A d) (h : SurjectiveParabolicLieEndomorphism A g) (p : ∀ c, deriv_eval_eq_sum_linear_coeff_mul_deriv (algebraic_independent_of_adjoin_eq_top K fun a => c ≤ d a) g ≠ 0) :
    ∃ Y u', SurjectiveParabolicLieEndomorphism A (g * Y) ∧ g * Y - 1 ∈ WeightedIrreducibilityBounds K d (Iio 0) ∧ g * Y * u' = 1 ∧ ∀ a b, d a < d b → Y a b = 0 := by
  have exists_uniform_adjoint_residual_bound : ∀ c (y : complex_coordinate_condition n K) a, ((algebraic_independent_of_adjoin_eq_top K fun a => c ≤ d a) *ᵥ y) a = if c ≤ d a then y a else 0 := fun c y a => by
    simp [algebraic_independent_of_adjoin_eq_top, mulVec_diagonal]
  have inj : ∀ c, ∀ y ∈ valuation_tuple_equivalent K d (Ici c), g *ᵥ y ∈ valuation_tuple_equivalent K d (Iio c) → y = 0 := fun c y a b => eq_zero_of_mulVec_eq_zero (p c) (by
    have : (algebraic_independent_of_adjoin_eq_top K fun a => c ≤ d a) *ᵥ y = y := funext fun s => by rw [exists_uniform_adjoint_residual_bound]; split_ifs with f; exacts [rfl, (a s f).symm]
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, one_mulVec, sub_self, add_zero]
    funext s; rw [exists_uniform_adjoint_residual_bound]; split_ifs with f; exacts [b s f.not_gt, rfl])
  have lie_bracket_intertwining : ∀ b, ∃ y ∈ valuation_tuple_equivalent K d (Ici (d b)), g *ᵥ y - Pi.single b 1 ∈ valuation_tuple_equivalent K d (Iio (d b)) := fun b => by
    obtain ⟨y, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (p (d b)).isUnit) (Pi.single b 1)
    refine ⟨(algebraic_independent_of_adjoin_eq_top K fun a => d b ≤ d a) *ᵥ y, fun a f => (exists_uniform_adjoint_residual_bound _ _ _).trans (if_neg f), fun a f => ?_⟩
    rw [← e, add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, exists_uniform_adjoint_residual_bound, exists_uniform_adjoint_residual_bound,
      if_pos (not_lt.1 f), if_pos (not_lt.1 f), sub_self, add_zero, sub_self]
  choose y mixed_anticommutator_eq_scaled_delta y2 using lie_bracket_intertwining
  have c : ∀ b, (g * (of y)ᵀ) *ᵥ Pi.single b 1 = g *ᵥ y b := fun b => by rw [← mulVec_mulVec, mulVec_single_one]; rfl
  have s0 : (of y)ᵀ ∈ WeightedIrreducibilityBounds K d (Ici 0) := fun a b f => mixed_anticommutator_eq_scaled_delta b a fun z => f (mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 z)))
  have s1 : g * (of y)ᵀ - 1 ∈ WeightedIrreducibilityBounds K d (Iio 0) := fun a b f => by
    have := y2 b a fun z => f (mem_Iio.2 (sub_neg.2 (mem_Iio.1 z)))
    rw [← c, ← one_mulVec (Pi.single b (1 : K)), mulVec_mulVec, mul_one, ← sub_mulVec] at this
    simpa using this
  obtain ⟨u', hu⟩ := (nilpotent_of_negative_weights s1).isUnit_add_one.exists_right_inv
  refine ⟨_, u', bounded_ratio_multiplier_of_joint_hypotheses fun i b => ?_, s1, by rwa [sub_add_cancel] at hu, fun a b f => s0 a b (sub_neg.2 f).not_ge⟩
  have w : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ valuation_tuple_equivalent K d {d i + d b} := valuation_mul_vec_lt_one (derivation_image_mem_weight_space r (single_mem_of_index_mem (S := {d i}) rfl)) (single_mem_of_index_mem (S := {d b}) rfl)
    (by rintro _ rfl _ rfl; rfl)
  have := inj (d i + d b) _ (sub_mem (valuation_mul_vec_lt_one s0 w (by rintro s a _ rfl; simpa using a)) (valuation_mul_vec_lt_one (derivation_image_mem_weight_space r (mixed_anticommutator_eq_scaled_delta i)) (mixed_anticommutator_eq_scaled_delta b) fun _ a _ b =>
      mem_Ici.2 (add_le_add (mem_Ici.1 a) (mem_Ici.1 b)))) (by
    convert sub_mem (valuation_mul_vec_lt_one s1 w (S'' := Iio (d i + d b)) (by rintro s a _ rfl; simpa using a)) (add_mem (add_mem
      (valuation_mul_vec_lt_one (derivation_image_mem_weight_space r (y2 i)) (y2 b) fun _ a _ b => mem_Iio.2 (add_lt_add (mem_Iio.1 a) (mem_Iio.1 b))) (valuation_mul_vec_lt_one (derivation_image_mem_weight_space r (y2 i)) (single_mem_of_index_mem (S := {d b}) rfl)
        (by rintro s a _ rfl; simpa using a))) (valuation_mul_vec_lt_one (derivation_image_mem_weight_space r (single_mem_of_index_mem (S := {d i}) rfl)) (y2 b) (by rintro _ rfl s a; simpa using a))) using 1
    simp only [mulVec_sub, h.exists_integral_commutator_expansion, sub_mulVec, map_sub, one_mulVec, ← mulVec_mulVec]
    abel)
  rw [c, c, ← h.exists_integral_commutator_expansion, ← mulVec_mulVec, sub_eq_zero.1 this]
variable (A d) in
structure OppositeUnipotentFactorization (g u u' m v v' : transform_compatible n K) : Prop where
  hu : SurjectiveParabolicLieEndomorphism A u ∧ u - 1 ∈ WeightedIrreducibilityBounds K d (Iio 0) ∧ u * u' = 1
  wed_100 : SurjectiveParabolicLieEndomorphism A v ∧ v - 1 ∈ WeightedIrreducibilityBounds K (-d) (Iio 0) ∧ v * v' = 1
  hm : ∀ a b, d a ≠ d b → m a b = 0
  eq : g = u * m * v'
theorem one_le_valuation_of_integral_ratios (r : DualDerivationBasis A d) (h : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) (p : ∀ c, deriv_eval_eq_sum_linear_coeff_mul_deriv (algebraic_independent_of_adjoin_eq_top K fun a => c ≤ d a) g ≠ 0) : ∃ u u' m v v', OppositeUnipotentFactorization A d g u u' m v v' := by
  obtain ⟨Y, u', a1, a2, a3, le_one_sub_inv_mul⟩ := mat_110 r h p
  have e1 : u' * g * Y = 1 := by rw [mul_assoc, mul_eq_one_comm.1 a3]
  have e2 := mul_eq_one_comm.1 e1
  obtain ⟨m, v', evr_100, blm_100, def_100, par_102⟩ := mat_110 (d := -d) (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add])
    (((a1.exi_104 a3).mul h).exi_104 e1) fun c => left_ne_zero_of_mul (by
      rw [← coordinate_derivative_product_rule residual_matrix_idempotent (Or.inl (conjugation_matrix_formula fun a b s t => le_one_sub_inv_mul a b (by simp only [Pi.neg_apply] at s t; omega))), e2, idempotent_transform_one residual_matrix_idempotent]
      exact one_ne_zero)
  refine ⟨_, u', m, _, v', ⟨a1, a2, a3⟩, ⟨evr_100, blm_100, def_100⟩, fun a b f => f.lt_or_gt.elim (fun c => ?_) fun c => par_102 a b (neg_lt_neg c),
    by rw [mul_assoc g, mul_assoc g, def_100, mul_one]⟩
  rw [← one_mul m, ← e1, mul_assoc]
  exact weighted_bounds_mul (d := d) (S := Ici 0) (S' := Ici 0) (S'' := Ici 0) (fun a b f => normalized_inverse_bound le_one_sub_inv_mul e2 a b (sub_neg.1 (not_le.1 f)))
    (fun a b f => entry_eq_zero_of_weight_lt blm_100 a b (neg_lt_neg (sub_neg.1 (not_le.1 f)))) (fun _ a _ b => mem_Ici.2 (add_nonneg (mem_Ici.1 a) (mem_Ici.1 b)))
      a b (sub_neg.2 c).not_ge
end

variable {K : Type} [NormedField K] [CharZero K] {A : OrbitChartFamily n K} {d : Fin n → ℤ} {ι : Type} {u u' : ι → transform_compatible n K} {h : complex_coordinate_condition n K}
theorem NondegenerateAdjointRepresentation.matrix_family_of_unit_rescaling (l : NondegenerateAdjointRepresentation A) (a : ∀ i, SurjectiveParabolicLieEndomorphism A (u i)) (e : ∀ i, u i * u' i = 1) (b : entries_mem_product_coordinate_model u) : entries_mem_product_coordinate_model u' := by
  convert (entries_mem_product_coordinate_model.const (ConvexEquivariantParametrization A)⁻¹).mul ((entries_mem_product_coordinate_model.const (ConvexEquivariantParametrization A)).mul b).trdeg_of_independent_coordinate_polynomials using 2 with i
  rw [← nonsing_inv_mul_cancel_left _ (u' i) l.exists_adjoin_coeffs_of_valuation_cover]
  congr 1
  ext s t
  have := (a i).trdeg_of_independent_coordinate_polynomials (e i) (Pi.single t 1) (Pi.single s 1)
  rw [← pairing_mul_vec_eq_trace, ← pairing_mul_vec_eq_trace, mulVec_mulVec, mulVec_mulVec] at this
  simpa using this.symm
theorem NondegenerateAdjointRepresentation.exists_uniform_lattice_bound_1 (l : NondegenerateAdjointRepresentation A) (hh : A h = derivation_eq_on_transcendence_basis K d) (a : ∀ i, SurjectiveParabolicLieEndomorphism A (u i) ∧ u i - 1 ∈ WeightedIrreducibilityBounds K d (Iio 0) ∧ u i * u' i = 1)
    (b : ∀ j, d j ≠ 0 → (fun i => (derivation_eq_on_transcendence_basis K d * A (u' i *ᵥ Pi.single j 1)).trace) ∈ ProductCoordinateModel K ι) : entries_mem_product_coordinate_model u := by
  have r := l.bounded_complexity_of_uniform_implication hh
  have h0 : h ∈ valuation_tuple_equivalent K d {0} := fun s f => by
    have := congrFun (l.alt h h) s
    rw [hh, Pi.neg_apply, derivation_eq_on_transcendence_basis, mulVec_diagonal, self_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 f)
  have mixed_anticommutator_eq_scaled_delta : ∀ i, A ((u i - 1) *ᵥ h) ∈ WeightedIrreducibilityBounds K d (Iio 0) := fun i => derivation_image_mem_weight_space r (valuation_mul_vec_lt_one (a i).2.1 h0 (by rintro s p _ rfl; simpa using p))
  have y2 : ∀ j, (fun i => (ConvexEquivariantParametrization A *ᵥ (u i - 1) *ᵥ h) j) ∈ ProductCoordinateModel K ι := fun j => by
    by_cases c : d j = 0
    · convert zero_mem (ProductCoordinateModel K ι) using 1
      funext i
      exact (pairing_mul_vec_eq_trace _ _).trans (Finset.sum_eq_zero fun s _ => weighted_bounds_mul (S'' := Iio 0) (derivation_image_mem_weight_space r (single_mem_of_index_mem (S := {0}) c)) (mixed_anticommutator_eq_scaled_delta i)
        (by rintro _ rfl s p; simpa using p) s s (by simp))
    · convert sub_mem (b j c) (const_mem_product_model ((ConvexEquivariantParametrization A *ᵥ h) j)) using 1
      funext i
      rw [sub_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply, pairing_mul_vec_eq_trace, (a i).1.trdeg_of_independent_coordinate_polynomials (a i).2.2, hh]; rfl
  have h_le_4472 : entries_mem_product_coordinate_model fun i => A ((u i - 1) *ᵥ h) := fun s t => by
    convert sum_basis_eq_double_sum Finset.univ fun k _ => mul_mem_product_model (sum_basis_eq_double_sum Finset.univ fun j _ => mul_mem_product_model (const_mem_product_model ((ConvexEquivariantParametrization A)⁻¹ k j)) (y2 j))
      (const_mem_product_model (A (Pi.single k 1) s t)) using 2 with i
    beta_reduce
    rw [map_eq_sum_single, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * A (Pi.single k 1) s t) ?_
    generalize (u i - 1) *ᵥ h = w
    conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ l.exists_adjoin_coeffs_of_valuation_cover, ← mulVec_mulVec]
    rfl
  intro s t
  by_contra f
  obtain ⟨s, p, q⟩ := exists_max_image {s | (fun i => u i s t) ∉ ProductCoordinateModel K ι} d (toFinite _) ⟨s, f⟩
  refine p ?_
  by_cases c : d s < d t
  · have z : (d t - d s : K) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c.ne'
    convert mul_mem_product_model (sum_basis_eq_double_sum Finset.univ (f := fun k i => A ((u i - 1) *ᵥ h) s k * u i k t) fun k _ => ?_) (const_mem_product_model (d t - d s : K)⁻¹)
      using 2 with i
    · rw [← Matrix.mul_apply, sub_mulVec, one_mulVec, map_sub, sub_mul, ← (a i).1, hh, derivation_eq_on_transcendence_basis, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      field_simp
    by_cases e : d s < d k
    · exact mul_mem_product_model (h_le_4472 s k) (by_contra fun z => e.not_ge (q k z))
    · convert zero_mem (ProductCoordinateModel K ι) using 1
      funext i
      exact mul_eq_zero_of_left (mixed_anticommutator_eq_scaled_delta i s k fun z => e (sub_neg.1 (mem_Iio.1 z))) _
  · convert const_mem_product_model ((1 : transform_compatible n K) s t) using 2 with i
    exact sub_eq_zero.1 ((a i).2.1 s t fun z => c (sub_neg.1 (mem_Iio.1 z)))
theorem NondegenerateAdjointRepresentation.exi_138 (l : NondegenerateAdjointRepresentation A) (hh : A h = derivation_eq_on_transcendence_basis K d) (G : Subgroup (transform_compatible n K)ˣ) (g1 : ∀ g ∈ G, SurjectiveParabolicLieEndomorphism A g.1)
    (g2 : ∀ j, d j ≠ 0 → ∀ s : K, ∃ g ∈ G, g.1 = exp (A (s • Pi.single j 1))) : ∃ (p : G → G × G) (u u' m v v' : G → transform_compatible n K),
      (range p).Finite ∧ entries_mem_product_coordinate_model u ∧ entries_mem_product_coordinate_model v ∧ ∀ g, OppositeUnipotentFactorization A d ((p g).1 * g * (p g).2).1.1 (u g) (u' g) (m g) (v g) (v' g) := by
  have r := l.bounded_complexity_of_uniform_implication hh
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => |d a|
  obtain ⟨s, p, s1, p1, p2, projection_eq_of_bracket_eq_zero⟩ := prime_quotient_substitution_relations (translated_matrix_invariant_mem_level_field (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) (fun q : G × G => q.1.1.1) (fun q => q.2.1.1)
    fun g : G => g.1.1) fun y => ⟨(1, y⁻¹), by simp [local_matrix_invariant_one]⟩
  choose u u' m v v' c using fun g : G => one_le_valuation_of_integral_ratios r (g1 _ ((p g).1 * g * (p g).2).2) (Units.mul_inv _) fun c => by
    convert Finset.prod_ne_zero_iff.1 (p2 g) (max (-|B|) (min c (|B| + 1))) (Finset.mem_Icc.2 (by have := abs_nonneg B; omega)) using 4 with a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    omega
  have key : ∀ {w w' : G → transform_compatible n K} j, d j ≠ 0 → (∀ g, SurjectiveParabolicLieEndomorphism A (w g) ∧ w g * w' g = 1) → (∀ t : K, ∃ F : G × G → G × G, ∀ g,
      LocalMatrixAlgebraData d (Finset.Icc (-|B|) (|B| + 1)) ((F (p g)).1.1.1 * g.1.1 * (F (p g)).2.1.1) = LocalMatrixAlgebraData d (Finset.Icc (-|B|) (|B| + 1))
        (exp (A (w' g *ᵥ t • Pi.single j 1))) * LocalMatrixAlgebraData d (Finset.Icc (-|B|) (|B| + 1)) ((p g).1 * g * (p g).2).1.1) →
      (fun g => (derivation_eq_on_transcendence_basis K d * A (w' g *ᵥ Pi.single j 1)).trace) ∈ ProductCoordinateModel K G := fun {w w'} j e a b => by
    obtain ⟨N, z⟩ := nilpotent_of_nonzero_weight r e
    have z' := fun g => ((a g).1.exi_104 (a g).2).aeval_zero_of_universal_vanishing (mul_eq_one_comm.1 (a g).2) z
    convert finsum_over_fiber_eq_base_add_ite (ht := d) (I := Finset.Icc (-|B|) (|B| + 1)) z' fun t => ?_ using 2 with g
    · refine (add_eq_left.2 (mul_eq_zero_of_right ((|B| + 1 : ℤ) : K) (isNilpotent_trace_of_isNilpotent ⟨N, z' g⟩).eq_zero)).symm.trans ?_
      rw [Finset.sum_comm, trace, trace, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := abs_le.1 ((hB a).trans (le_abs_self B))
      rw [← Finset.sum_filter, Finset.sum_const, show (Finset.Icc (-|B|) (|B| + 1)).filter (· ≤ d a) = Finset.Icc (-|B|) (d a) from
        Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Int.card_Icc, nsmul_eq_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega), diag_apply, diag_apply, derivation_eq_on_transcendence_basis, diagonal_mul]
      push_cast; ring
    obtain ⟨F, f⟩ := b t
    convert product_model_diagonal_selection s1 p1 fun q _ => projection_eq_of_bracket_eq_zero (F q) using 2 with g
    rw [← map_smul, ← mulVec_smul]
    exact eq_div_of_mul_eq (p2 g) (f g).symm
  have padic_value_prime_zpow : ∀ {j}, d j ≠ 0 → ∀ t : K, IsNilpotent (A (t • Pi.single j 1)) := fun e t => by rw [map_smul]; exact (nilpotent_of_nonzero_weight r e).smul t
  have valuation_eq_one_iff_mem_and_inv : ∀ g a b, d a < d b → v' g a b = 0 := fun g => normalized_inverse_bound (fun a b f => entry_eq_zero_of_weight_lt (c g).wed_100.2.1 a b (neg_lt_neg f)) (c g).wed_100.2.2
  have ul := fun g => entry_eq_zero_of_weight_lt (c g).hu.2.1
  have scaled_det_eq_of_mem_span : ∀ g a b, d b < d a → m g a b = 0 := fun g a b f => (c g).hm a b f.ne'
  have mu : ∀ g a b, d a < d b → m g a b = 0 := fun g a b f => (c g).hm a b f.ne
  refine ⟨p, u, u', m, v, v', s1.subset (range_subset_iff.2 p1), l.exists_uniform_lattice_bound_1 hh (fun g => (c g).hu) fun j e => key j e
    (fun g => ⟨(c g).hu.1, (c g).hu.2.2⟩) fun t => ?_, l.exists_uniform_lattice_bound_1 (h := -h) (by rw [map_neg, hh, extend_derivation_neg]) (fun g => (c g).wed_100) fun j e => ?_, c⟩
  · obtain ⟨x, x1, deformed_anticommutator⟩ := g2 j e t
    refine ⟨fun q => (⟨x, x1⟩ * q.1, q.2), fun g => ?_⟩
    have := ((c g).hu.1.exi_104 (c g).hu.2.2).cexp (mul_eq_one_comm.1 (c g).hu.2.2) (padic_value_prime_zpow e t)
    rw [show ((⟨x, x1⟩ * (p g).1 : G).1.1 * g.1.1 * (p g).2.1.1) = x.1 * ((p g).1 * g * (p g).2).1.1 by simp [mul_assoc], (c g).eq, deformed_anticommutator,
      ← one_mul (exp _), ← (c g).hu.2.2, mul_assoc (u g) (u' g), this, ← mul_assoc, ← mul_assoc, mul_assoc (u g), mul_assoc _ (u' g),
      mul_eq_one_comm.1 (c g).hu.2.2, mul_one, local_matrix_data_mul (Or.inr (valuation_eq_one_iff_mem_and_inv g)), local_matrix_data_mul (Or.inr (mu g)), local_matrix_data_mul (Or.inl (ul g)),
      local_matrix_data_mul (Or.inr (valuation_eq_one_iff_mem_and_inv g)), local_matrix_data_mul (Or.inr (mu g))]
    ring
  have e : d j ≠ 0 := neg_ne_zero.1 e
  convert neg_mem (key j e (fun g => ⟨(c g).wed_100.1, (c g).wed_100.2.2⟩) fun t => ?_) using 2 with g
  · rw [extend_derivation_neg, neg_mul, trace_neg]; rfl
  obtain ⟨x, x1, deformed_anticommutator⟩ := g2 j e t
  refine ⟨fun q => (q.1, q.2 * ⟨x, x1⟩), fun g => ?_⟩
  have := ((c g).wed_100.1.exi_104 (c g).wed_100.2.2).cexp (mul_eq_one_comm.1 (c g).wed_100.2.2) (padic_value_prime_zpow e t)
  rw [show ((p g).1.1.1 * g.1.1 * ((p g).2 * ⟨x, x1⟩ : G).1.1) = ((p g).1 * g * (p g).2).1.1 * x.1 by simp [mul_assoc], (c g).eq, deformed_anticommutator,
    mul_assoc _ (v' g), this, mul_assoc, mul_assoc, local_matrix_data_mul (Or.inl (ul g)), local_matrix_data_mul (Or.inl (scaled_det_eq_of_mem_span g)), local_matrix_data_mul (Or.inr (valuation_eq_one_iff_mem_and_inv g)),
    local_matrix_data_mul (Or.inl (ul g)), local_matrix_data_mul (Or.inl (scaled_det_eq_of_mem_span g))]
  ring

end finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
