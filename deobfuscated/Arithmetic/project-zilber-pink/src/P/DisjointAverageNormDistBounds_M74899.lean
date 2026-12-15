import P.BoundedProjectionData_M37156

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset
variable {n : ℕ} {Z R : Type} [CommRing Z] [Algebra ℚ Z] {ψ a x y : M n ℚ} {X Y : M n Z}
variable (ψ) in
def coefficient_bound_of_algebraic_independence : M n Z →ₗ[Z] M n Z := LinearMap.mulLeftRight Z (up Z ψ⁻¹, up Z ψ) ∘ₗ (transposeLinearEquiv _ _ Z Z).toLinearMap
theorem valuation_control_of_series_evaluation (X : M n Z) : coefficient_bound_of_algebraic_independence ψ X = up Z ψ⁻¹ * Xᵀ * up Z ψ := rfl
theorem coefficient_bound_map_1 {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (X : M n Z) : f.mapMatrix (coefficient_bound_of_algebraic_independence ψ X) = coefficient_bound_of_algebraic_independence ψ (f.mapMatrix X) := by
  rw [valuation_control_of_series_evaluation, map_mul, map_mul, map_matrix_up, map_matrix_up]; rfl
theorem coefficient_map_upper_block (x : M n ℚ) : coefficient_bound_of_algebraic_independence ψ (up Z x) = up Z (coefficient_bound_of_algebraic_independence ψ x) := (coefficient_bound_map_1 (algebraMap ℚ Z) x).symm
def polynomial_base (ψ : M n ℚ) : Prop := ψᵀ = -ψ ∧ ψ.det ≠ 0
section
variable (h : polynomial_base ψ)
include h
theorem polynomial_base.i : up Z ψ * up Z ψ⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ h.2.isUnit, map_one]
theorem polynomial_base.i' : up Z ψ⁻¹ * up Z ψ = 1 := mul_eq_one_comm.1 h.i
theorem polynomial_base.iff : coefficient_bound_of_algebraic_independence ψ X = Y ↔ Xᵀ * up Z ψ = up Z ψ * Y :=
  ⟨fun e => by rw [← e, valuation_control_of_series_evaluation, ← mul_assoc, ← mul_assoc, h.i, one_mul], fun e => by rw [valuation_control_of_series_evaluation, mul_assoc, e, ← mul_assoc, h.i', one_mul]⟩
theorem polynomial_base.tendsto_of_flat_valuation_transfer : coefficient_bound_of_algebraic_independence ψ (1 : M n Z) = 1 := h.iff.2 (by simp)
theorem polynomial_base.mul (X Y : M n Z) : coefficient_bound_of_algebraic_independence ψ (X * Y) = coefficient_bound_of_algebraic_independence ψ Y * coefficient_bound_of_algebraic_independence ψ X :=
  h.iff.2 (by rw [transpose_mul, mul_assoc, h.iff.1 rfl, ← mul_assoc, h.iff.1 rfl, mul_assoc])
theorem polynomial_base.exists_continuous_polynomial_divided_difference (X : M n Z) : coefficient_bound_of_algebraic_independence ψ (coefficient_bound_of_algebraic_independence ψ X) = X := h.iff.2 (neg_injective (by
  simpa only [transpose_mul, transpose_transpose, ← lift_transpose_1, h.1, map_neg, neg_mul, mul_neg] using
    congrArg transpose (h.iff.1 (rfl : coefficient_bound_of_algebraic_independence ψ X = _)).symm))
theorem polynomial_base.trdeg_of_independent_coordinate_polynomials (X : M n Z) : (coefficient_bound_of_algebraic_independence ψ X).trace = X.trace := by rw [valuation_control_of_series_evaluation, trace_mul_cycle, h.i, one_mul, trace_transpose]
theorem polynomial_base.det (X : M n Z) : (coefficient_bound_of_algebraic_independence ψ X).det = X.det := by rw [valuation_control_of_series_evaluation, det_mul_comm, ← mul_assoc, h.i, one_mul, det_transpose]
theorem polynomial_base.exists_universal_support_polynomial : Xᵀ * up Z ψ * X = up Z ψ ↔ coefficient_bound_of_algebraic_independence ψ X * X = 1 := by
  rw [h.iff.1 rfl, mul_assoc, (IsUnit.of_mul_eq_one _ h.i).mul_eq_left]
theorem polynomial_base.adjoint_commutator_estimate (s : coefficient_bound_of_algebraic_independence ψ Y = -Y) (c : Commute Y X) : Commute Y (coefficient_bound_of_algebraic_independence ψ X) := neg_injective (by
  simpa only [h.mul, s, neg_mul, mul_neg] using congrArg (coefficient_bound_of_algebraic_independence ψ) c.symm.eq)
end
def B (a : M n ℚ) : Subalgebra ℚ (M n ℚ) := (Subalgebra.centralizer ℚ {a}).copy {x | Commute a x} (Set.ext fun x => by
  simp [Set.mem_centralizer_iff, Commute, SemiconjBy])
structure ThetaLevelHypotheses (ψ a : M n ℚ) : Prop where
  sk : polynomial_base ψ
  as : coefficient_bound_of_algebraic_independence ψ a = -a
  a0 : a ≠ 0
  exists_bounded_conjugate_fields : ∀ c, (∀ x ∈ B a, Commute x c) → c ∈ Algebra.adjoin ℚ {a} ∧ (c ≠ 0 → IsUnit c)
  nd : Non_101 (B a).toSubmodule
theorem mul_mem_both (m : x ∈ B a) : ∀ y ∈ (B a).toSubmodule, x * y ∈ (B a).toSubmodule ∧ y * x ∈ (B a).toSubmodule :=
  fun _ k => ⟨(B a).mul_mem m k, (B a).mul_mem k m⟩
theorem ThetaLevelHypotheses.exi_104 (f : ThetaLevelHypotheses ψ a) (c : ∀ x ∈ B a, Commute x y) (z : y ≠ 0) : ∃ y', y * y' = 1 ∧ ∀ x ∈ B a, Commute x y' := by
  obtain ⟨u, rfl⟩ := (f.exists_bounded_conjugate_fields y c).2 z
  exact ⟨_, u.mul_inv, fun x m => (c x m).units_inv_right⟩
theorem ThetaLevelHypotheses.exists_fixed_tripotent_of_idempotent (f : ThetaLevelHypotheses ψ a) : ∃ (k : ℕ) (b b' : Fin k → M n ℚ) (ν : M n ℚ), BoundedProjectionData (B a).toSubmodule b b' ∧
    (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ ∀ x ∈ B a, Commute x ν := by
  obtain ⟨k, b, b', h, o⟩ := exists_trace_normalized_projection_data f.nd
  obtain ⟨t, ht⟩ : ∃ t : M n ℚ →ₗ[ℚ] M n ℚ, ∀ y, ∑ i, b i * y * b' i = t y :=
    ⟨∑ i, LinearMap.mulLeftRight ℚ (b i, b' i), fun y => by simp⟩
  have c : ∀ y, ∀ x ∈ B a, Commute x (t y) := fun y x m => ht y ▸ h.adjoint_commutator_estimate (mul_mem_both m) y
  have n0 : (1 : M n ℚ) ≠ 0 := fun e => f.a0 (by rw [← mul_one a, e, mul_zero])
  obtain ⟨r, r1, r2⟩ := f.exi_104 (c 1) fun e => n0 (by
    have := congrArg trace ((ht 1).trans e)
    simp only [mul_one, trace_sum, trace_mul_comm (b _), o, trace_zero, sum_const, card_fin, nsmul_eq_mul, Nat.cast_eq_zero] at this
    subst this
    exact (h.e 1 (B a).one_mem).symm)
  refine (f.exi_104 (y := ∑ k, t (b k) * b' k) (fun x m => ?_) fun e => n0 ?_).elim fun ν k => ⟨_, b, b', ν, h, by simpa only [ht] using k.1, k.2⟩
  · have u : ∀ y, t (x * y) = t (y * x) := fun y => by
      simpa only [← ht, mul_assoc, LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply] using
        h.dual_basis_sum_mul_balance ((LinearMap.mul ℚ _).compl₂ (LinearMap.mulLeft ℚ y)) (mul_mem_both m)
    have v := h.adjoint_rationality_of_fixed_field (LinearMap.mul ℚ _ ∘ₗ t) (mul_mem_both m)
    simp only [u, h.dual_basis_sum_mul_balance (LinearMap.mul ℚ _ ∘ₗ t) (mul_mem_both m), LinearMap.comp_apply] at v
    have w := h.dual_basis_sum_mul_balance (LinearMap.mul ℚ _ ∘ₗ t) (mul_mem_both m)
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', ← mul_assoc, ← (c _ x m).eq] at v w
    simpa only [Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc] using w.symm.trans v
  let F : M n ℚ →ₗ[ℚ] M n ℚ := ∑ i, (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (b' i)).smulRight (t (b i) * r)
  have constraint_indicator_product : ∀ y, F y = t (∑ i, (b' i * y).trace • b i) * r := fun y => by simp [F, sum_mul]
  have joint_observable_filtration : ∀ y, (∀ x ∈ B a, Commute x y) → F y = y := fun y u => by
    rw [constraint_indicator_product, h.e y (u a (Commute.refl a)), ← ht, sum_congr rfl fun i _ => by rw [(u _ (h.m i)).eq, ← mul_one (b i), mul_assoc],
      ← mul_sum, ht, mul_assoc, r1, mul_one]
  rw [← joint_observable_filtration 1 fun x _ => .one_right x, (LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := F) (LinearMap.ext fun y =>
    joint_observable_filtration _ fun x m => constraint_indicator_product y ▸ (c _ x m).mul_right (r2 x m))).1 ?_, LinearMap.zero_apply]
  simpa [F, LinearMap.trace_smulRight, mul_sum, trace_mul_comm (b' _), trace_mul_comm r, mul_assoc, (r2 _ (h.m' _)).eq]
    using congrArg (fun y => (r * y).trace) e

variable [StarRing Z] [Ring R] [Algebra ℚ R] [StarRing R] [Algebra Z R] [IsScalarTower ℚ Z R] [StarModule Z R]
abbrev disjoint_average_norm_dist_bounds : M n Z →+* M n Z := (starRingEnd Z).mapMatrix
theorem finite_support_map_smul (z : Z) (X : M n Z) : disjoint_average_norm_dist_bounds (z • X) = star z • disjoint_average_norm_dist_bounds X := Matrix.ext fun _ _ => star_mul' _ _
theorem witt_lift_involution (X : M n Z) : disjoint_average_norm_dist_bounds (disjoint_average_norm_dist_bounds X) = X := Matrix.ext fun _ _ => star_star _
variable (ψ a) in
structure WeightedPullbackData (κ : M n ℚ →ₗ[ℚ] R) : Prop where
  one : κ 1 = 1
  mul : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y
  st : ∀ {x}, x ∈ B a → κ (coefficient_bound_of_algebraic_independence ψ x) = star (κ x)
  lie_bracket_intertwining : ∀ x, (∀ y ∈ B a, Commute (κ y) x) → ∀ y, Commute y x
variable (ψ a) in
structure EvenAutomorphicFunctionConditions (κ : M n ℚ →ₗ[ℚ] R) (s : R →ₗ[Z] M n Z) (π : M n Z →ₗ[Z] R) : Prop where
  cont_diff_at_smul_fderiv_apply : ∀ x y, s (x * y) = s x * s y
  sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y
  zero_free_polydisc_iff_ring_bifiltration : ∀ x, π (s x) = x
  pm : ∀ {X}, Commute (up Z a) X → ∀ Y, π (X * Y) = π X * π Y
  pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y
  proj_transform_eq_star : ∀ {X}, Commute (up Z a) X → π (coefficient_bound_of_algebraic_independence ψ (disjoint_average_norm_dist_bounds X)) = star (π X)
  section_star : ∀ x, s (star x) = coefficient_bound_of_algebraic_independence ψ (disjoint_average_norm_dist_bounds (s x))
theorem exists_rational_intertwiner_of_weight_vanishing {ι : Type} [Fintype ι] {b b' : ι → M n ℚ} {ν : M n ℚ} (f : ThetaLevelHypotheses ψ a) (h : BoundedProjectionData (B a).toSubmodule b b')
    (n1 : (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1) (power_growth_estimate_of_le_pow : ∀ x ∈ B a, Commute x ν) {κ : M n ℚ →ₗ[ℚ] R} (k : WeightedPullbackData ψ a κ)
    (inj : Function.Injective (algebraMap Z R)) (lie_bracket_intertwining : ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x) :
    ∃ s π, EvenAutomorphicFunctionConditions (Z := Z) ψ a κ s π ∧ ∀ x, algebraMap Z R (s x).trace = ∑ i, κ (b i) * x * κ (b' i * ν) := by
  have power_bounds_of_rank_le : ν ∈ B a := power_growth_estimate_of_le_pow a (Commute.refl a)
  have m : ∀ i, b i ∈ B a := h.m
  have m' : ∀ i, b' i ∈ B a := h.m'
  let β := fun x : R => ((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeftRight ℚ (x, κ ν))).compl₁₂ κ κ
  have hβ : ∀ x u v, β x u v = κ u * (x * κ v * κ ν) := fun _ _ _ => rfl
  have zc : ∀ c ∈ B a, (∀ x ∈ B a, Commute x c) → ∀ y, Commute y (κ c) := fun c p q =>
    k.lie_bracket_intertwining _ fun y r => (k.mul r p).symm.trans ((congrArg κ (q y r)).trans (k.mul p r))
  choose adjoint_relation_of_local_coordinates hT using fun x => lie_bracket_intertwining (∑ i, κ (b i) * (x * κ (b' i) * κ ν)) (k.lie_bracket_intertwining _ fun y p => by
    simpa only [hβ, Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc, k.mul p (m _), k.mul (m' _) p, (zc ν power_bounds_of_rank_le power_growth_estimate_of_le_pow (κ y)).eq]
      using h.adjoint_rationality_of_fixed_field (β x) (mul_mem_both p))
  obtain ⟨T, rfl⟩ : ∃ T : R →ₗ[Z] Z, T = adjoint_relation_of_local_coordinates := ⟨⟨⟨adjoint_relation_of_local_coordinates, fun x y => inj (by simp only [map_add, hT, mul_add, add_mul, sum_add_distrib])⟩,
    fun z x => inj (by simp only [RingHom.id_apply, smul_eq_mul, map_mul, hT, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_sum])⟩, rfl⟩
  have constraint_indicator_product : ∀ y ∈ B a, ∀ x, T (κ y * x) = T (x * κ y) := fun y p x => inj (by
    simpa only [hβ, hT, mul_assoc, k.mul p (m' _), k.mul (m _) p] using h.dual_basis_sum_mul_balance (β x) (mul_mem_both p))
  obtain ⟨s, hs⟩ : ∃ s : R →ₗ[Z] M n Z, ∀ x, s x = ∑ i, T (κ (b' i) * x) • up Z (b i) :=
    ⟨∑ i, (T ∘ₗ LinearMap.mulLeft Z (κ (b' i))).smulRight (up Z (b i)), fun x => by simp⟩
  obtain ⟨π, hπ⟩ : ∃ π : M n Z →ₗ[Z] R, ∀ X, π X = ∑ i, (up Z (b' i) * X).trace • κ (b i) :=
    ⟨∑ i, (traceLinearMap _ Z Z ∘ₗ LinearMap.mulLeft Z (up Z (b' i))).smulRight (κ (b i)), fun x => by simp⟩
  let γ := fun x : R => LinearMap.mk₂ ℚ (fun u v : M n ℚ => T (κ v * x) • up Z u) (by simp) (by simp [smul_comm (T _)]) (by simp [add_mul, add_smul])
    (by simp)
  have sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y := fun p x => ⟨by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, mul_sum, mul_smul_comm, k.mul (m' _) p, mul_assoc] using (h.adjoint_rationality_of_fixed_field (γ x) (mul_mem_both p)).symm, by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, sum_mul, smul_mul_assoc, k.mul p (m' _), mul_assoc, constraint_indicator_product _ p] using
      (h.dual_basis_sum_mul_balance (γ x) (mul_mem_both p)).symm⟩
  have pl : ∀ {y}, y ∈ B a → ∀ X, π (up Z y * X) = κ y * π X := fun {y} p X => by
    have : ∑ i, (up Z (b' i) * X).trace • κ (y * b i) = ∑ i, (up Z (b' i * y) * X).trace • κ (b i) := h.adjoint_rationality_of_fixed_field (LinearMap.mk₂ ℚ
      (fun u v : M n ℚ => (up Z v * X).trace • κ u) (by simp) (by simp [smul_comm (trace _)]) (by simp [add_mul, add_smul]) (by simp)) (mul_mem_both p)
    simpa only [hπ, map_mul, mul_sum, mul_smul_comm, k.mul p (m _), mul_assoc] using this.symm
  have pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y := fun p => by
    simpa only [hπ, ← map_mul, trace_up, algebraMap_smul, map_sum, map_smul] using congrArg κ (h.e _ p)
  have sp : ∀ {X}, Commute (up Z a) X → ∃ z : ι → Z, ∑ i, z i • up Z (b i) = X := fun c => ⟨_, h.trace_dual_basis_reconstruction fun y p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (by simpa [← AlgHom.map_adjoin_singleton] using ⟨y, (f.exists_bounded_conjugate_fields y p).1, rfl⟩ :
      up Z y ∈ Algebra.adjoin ℚ {up Z a}) c.symm⟩
  have zero_free_polydisc_iff_ring_bifiltration : ∀ x, π (s x) = x := fun x => by
    have e : ∀ j, ∑ i, κ (b i) * (κ (b j) * (κ (b' i) * x * κ (b' j) * κ ν)) = x * κ ((∑ i, b i * b j * b' i) * b' j * ν) := fun j => by
      have c := fun x p => h.adjoint_commutator_estimate (mul_mem_both (x := x) p) (b j)
      rw [k.mul (mul_mem (c a (Commute.refl a)) (m' j)) power_bounds_of_rank_le, k.mul (c a (Commute.refl a)) (m' j), ← mul_assoc, ← mul_assoc,
        (zc _ (c a (Commute.refl a)) c x).eq]
      simp only [map_sum, k.mul (mul_mem (m _) (m _)) (m' _), k.mul (m _) (m _), sum_mul, ← mul_assoc]
    simp only [hs, map_sum, map_smul, pu (m _)]
    simp only [Algebra.smul_def, Algebra.commutes]
    simp only [hT, mul_sum]
    rw [sum_comm, sum_congr rfl fun j _ => e j, ← mul_sum, ← map_sum, ← sum_mul, n1, k.one, mul_one]
  have s1 : ∀ {X}, Commute (up Z a) X → ∀ x, s (π X * x) = X * s x ∧ s (x * π X) = s x * X := fun c x => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sl (m _), and_self]
  have uniform_bound_self_adjoint_integral_matrix : ∀ x, Commute (up Z a) (s x) := fun x => (sl (Commute.refl a) x).1.symm.trans
    ((congrArg s (zc a (Commute.refl a) (fun _ p => Commute.symm p) x).symm).trans (sl (Commute.refl a) x).2)
  have proj_transform_eq_star : ∀ {X}, Commute (up Z a) X → π (coefficient_bound_of_algebraic_independence ψ (disjoint_average_norm_dist_bounds X)) = star (π X) := fun c => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), finite_support_map_smul, map_matrix_up, coefficient_map_upper_block, pu (f.sk.adjoint_commutator_estimate f.as (m _)), k.st (m _), star_sum, star_smul]
  have sa' : ∀ x, Commute (up Z a) (coefficient_bound_of_algebraic_independence ψ (disjoint_average_norm_dist_bounds (s x))) := fun x =>
    f.sk.adjoint_commutator_estimate (by rw [coefficient_map_upper_block, f.as, map_neg]) (by simpa only [map_matrix_up] using (uniform_bound_self_adjoint_integral_matrix x).map disjoint_average_norm_dist_bounds)
  have cont_diff_at_smul_fderiv_apply : ∀ x y, s (x * y) = s x * s y := fun x y => by rw [← (s1 (uniform_bound_self_adjoint_integral_matrix x) y).1, zero_free_polydisc_iff_ring_bifiltration]
  have e0 := (s1 (sa' 1) 1).2
  rw [proj_transform_eq_star (uniform_bound_self_adjoint_integral_matrix 1), zero_free_polydisc_iff_ring_bifiltration, star_one, mul_one] at e0
  have e1 : coefficient_bound_of_algebraic_independence ψ (disjoint_average_norm_dist_bounds (s 1)) = s 1 := by rw [e0, map_mul, f.sk.mul, coefficient_bound_map_1, witt_lift_involution, f.sk.exists_continuous_polynomial_divided_difference]
  refine ⟨s, π, ⟨cont_diff_at_smul_fderiv_apply, sl, zero_free_polydisc_iff_ring_bifiltration, fun c Y => ?_, pu, proj_transform_eq_star, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, smul_mul_assoc, pl (m _)]
  · have := (s1 (sa' x) 1).1
    rwa [proj_transform_eq_star (uniform_bound_self_adjoint_integral_matrix x), zero_free_polydisc_iff_ring_bifiltration, mul_one, ← e1, ← f.sk.mul, ← map_mul, ← cont_diff_at_smul_fderiv_apply, one_mul] at this
  have := congrArg (fun y => T (κ y * x)) (h.e' 1 (B a).one_mem)
  simp only [map_sum, map_smul, sum_mul, smul_mul_assoc, mul_one, k.one, one_mul, LinearMap.map_smul_of_tower] at this
  simp only [hs, trace_sum, trace_smul, trace_up, smul_eq_mul, mul_comm (T _), ← Algebra.smul_def, this, hT, k.mul (m' _) power_bounds_of_rank_le, mul_assoc]

end finite_scale_index.PolynomialMatrixIntegrals
