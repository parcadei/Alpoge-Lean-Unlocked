import P.CommuteOfMemAdjoin_M67319
import P.AevalPderivPolynomialAeval_M95374
import P.TendstoOfFlatValuationTransfer_M07431
import P.DisjointAverageNormDistBounds_M15439

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialMatrixFunctions
open Matrix Polynomial int_102 polynomial_differentiation_condition_1.A Topology
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness Pair)
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A B : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {g h : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ}
def complex_of_rooted_direction_system : transform_compatible m ℝ →ₐ[ℝ] transform_compatible m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem valuation_estimate_injective : Function.Injective (complex_of_rooted_direction_system (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem map_lifted_matrix (σ : ℂ →+* ℂ) (c : transform_compatible m ℚ) : (complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over c)).map σ = complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem matrix_product_mem_real_extension (v : complex_coordinate_condition m ℂ) : complex_of_rooted_direction_system A *ᵥ star v = star (complex_of_rooted_direction_system A *ᵥ v) := funext fun i => by simp [complex_of_rooted_direction_system, mulVec, dotProduct]
theorem complex_cast_mul_vec_3 (v : complex_coordinate_condition m ℝ) : complex_of_rooted_direction_system A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [complex_of_rooted_direction_system, mulVec, dotProduct]
theorem rank_preserved_under_extension (c : transform_compatible m ℚ) : (complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over c)).rank = c.rank ∧ (bifiltration_and_deriv_compatibility_of_over c).rank = c.rank :=
  ⟨LT.M.rank_map_eq_of_equivariance (algebraMap ℚ ℂ) c, LT.M.rank_map_eq_of_equivariance (algebraMap ℚ ℝ) c⟩
theorem exi_111 {U : transform_compatible m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → transform_compatible m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, IsScaledOrthogonalProjection (complex_of_rooted_direction_system A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, complex_of_rooted_direction_system A *ᵥ v = l • v → complex_of_rooted_direction_system u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : complex_of_rooted_direction_system (aeval A Q) = aeval (complex_of_rooted_direction_system A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), valuation_estimate_injective ?_⟩, fun l a b v w => by rw [c, eval_fst w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def exists_nonzero_twisted_power_sum : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℂ := complex_of_rooted_direction_system.toLinearMap ∘ₗ real_linear_combination ρ
variable (ρ z y) in
def polynomial_base : Set (transform_compatible m ℂ) := {T ∈ Set.range (exists_nonzero_twisted_power_sum ρ) | Commute (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem complex_linear_part_basis (i) : Commute (bifiltration_and_deriv_compatibility_of_over (e i)) (bifiltration_and_deriv_compatibility_of_over a) := Commute.map (p.inv i).2.2.2.2.2.1.symm rational_matrix_to_real_1
theorem bounded_doubled_coordinates (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (lift_inverse p u).2.1
theorem exists_spanning_families_of_power_bound (u : Lift ρ ψ a g A) {i} (h : B * A = A * bifiltration_and_deriv_compatibility_of_over (e i)) : Bᵀ * bifiltration_and_deriv_compatibility_of_over ψ = bifiltration_and_deriv_compatibility_of_over ψ * B := by
  refine (bounded_doubled_coordinates p u).mul_right_cancel (((isUnit_transpose A).2 (bounded_doubled_coordinates p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, rational_matrix_to_real_transpose, rational_transform_eq] using congrArg rational_matrix_to_real_1 (p.inv i).2.2.2.2.1
theorem projection_sum_smul_eq_self (i) (v : complex_coordinate_condition D.n ℝ) : Commute (optional_sum_weight ρ (bifiltration_and_deriv_compatibility_of_over (1 + t i) *ᵥ v)) (bifiltration_and_deriv_compatibility_of_over (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (bifiltration_and_deriv_compatibility_of_over (e i)) ∘ₗ real_linear_combination ρ)
    (LinearMap.mulLeft ℝ (bifiltration_and_deriv_compatibility_of_over (e i)) ∘ₗ real_linear_combination ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (bifiltration_and_deriv_compatibility_of_over (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) rational_matrix_to_real_1
  rwa [← rational_transform_eq, extend_sum_smul] at this
theorem exists_approx_of_decomposition_invariant (hy : y ∈ D.X) (valuation_bound_weighted_family : ∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) (x : complex_coordinate_condition D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (optional_sum_weight ρ (w i)) (bifiltration_and_deriv_compatibility_of_over (e i))) ∧ Commute (optional_sum_weight ρ k) (real_coordinate_matrix_1 ρ z y) := by
  have top : LinearMap.range (bifiltration_and_deriv_compatibility_of_over (1 + t 0)).mulVecLin ⊔ LinearMap.range (bifiltration_and_deriv_compatibility_of_over (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, pair_eq_code_of_equality, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.killing_det_ne_zero (R := ℝ) (L.mem_homogeneous_system_1 hy)
    obtain ⟨v, wed_100⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have subspace_discrepancy : ∀ x, φ x = x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [wed_100, dotProduct]
    have k : ∀ M : transform_compatible D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v = x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← subspace_discrepancy, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine pair_eq_code_of_equality (LinearMap.ext fun x => ?_)
    rw [subspace_discrepancy, valuation_bound_weighted_family v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (bifiltration_and_deriv_compatibility_of_over (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.ad_skew_adjoint, L.ad_skew_adjoint, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : bifiltration_and_deriv_compatibility_of_over (t i) * bifiltration_and_deriv_compatibility_of_over (t i) = 1 := by rw [rational_transform_eq, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ x) = bifiltration_and_deriv_compatibility_of_over (t i) * ad D.L ℝ x * bifiltration_and_deriv_compatibility_of_over (t i) := fun x => by
        rw [show bifiltration_and_deriv_compatibility_of_over (t i) * ad D.L ℝ x = ad D.L ℝ (bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ x) * bifiltration_and_deriv_compatibility_of_over (t i) from L.hom_intertwines_ad (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.dot_killing_mul_vec_eq_trace_2, L.dot_killing_mul_vec_eq_trace_2, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [rational_transform_eq, ← map_one rational_matrix_to_real_1, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨projection_sum_smul_eq_self p 0 u, projection_sum_smul_eq_self p 1 v⟩, commute_real_coordinate_matrix p (commute_of_representation p _) (sub_eq_zero.1 ((weight_bracket_eq_commutator p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.mem_homogeneous_system_1 hy).1, add_neg_cancel, zero_mulVec, coordinate_map_eq_sum, map_zero]
theorem eigenvector_eq_zero (k : AlgebraicCoordinateData ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : complex_coordinate_condition m ℝ} (h : bifiltration_and_deriv_compatibility_of_over a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (bifiltration_and_deriv_compatibility_of_over a *ᵥ v) ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z y) *ᵥ v = -(v ⬝ᵥ (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z y) *ᵥ bifiltration_and_deriv_compatibility_of_over a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, transpose_mul_eq_neg_mul p, neg_mul, mul_assoc,
      (commute_coordinate_exponent p (.refl _) (commute_of_representation p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem trace_span_of_paired_scalars (hy : y ∈ D.X) (u : g ∈ BoundedCentralizerWitness D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ complex_of_rooted_direction_system B ∈ Submonoid.closure (exp '' polynomial_base ρ z y) := by
  refine constant_of_local_ad_invariance (P := fun g => ∃ B, Lift ρ ψ a g B ∧ complex_of_rooted_direction_system B ∈ Submonoid.closure (exp '' polynomial_base ρ z y)) ((exists_generic_point_of_prime D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨one_mem_bounded_centralizer, one_mulVec _⟩ (((real_linear_combination ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (exists_column_choice_for_det_product (real_coordinate_matrix_1 ρ z y))) (fun g a x o b => ?_) ⟨1, lift_one_1, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (real_coordinate_matrix_1 ρ z y) (optional_sum_weight ρ x) := o (by
    have := coordinate_matrix_intertwines p (lift_exp_ad p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (real_coordinate_matrix_1 ρ z y) (optional_sum_weight ρ x) → complex_of_rooted_direction_system (exp (optional_sum_weight ρ x)) ∈ Submonoid.closure (exp '' polynomial_base ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map complex_of_rooted_direction_system⟩,
      (NormedSpace.map_exp complex_of_rooted_direction_system complex_of_rooted_direction_system.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, lift_mul_1 (lift_exp_ad p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_neg_2, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad D.L ℝ x)), one_mul] using lift_mul_1 (lift_exp_ad p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [coordinate_map_eq_sum, map_neg]; exact c.neg_right)) v⟩⟩
theorem addition_formula_derivatives (hy : y ∈ D.X) (ty : ∀ i, aeval_eq_zero_iff_of_prime_relation (t i) y = y) (valuation_bound_weighted_family : ∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → transform_compatible m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, IsScaledOrthogonalProjection (complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) * (P l₀ * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)))).trace ≠ (complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) * (P l₀ * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' polynomial_base ρ z y), Commute B (complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a)) → ∃ v, v ≠ 0 ∧
      complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over a) *ᵥ v = l • v ∧ complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) *ᵥ v = v ∧ complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y) *ᵥ v = ε • v ∧ complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have eval_product_coeff_relation : ∀ i, complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) = complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) := fun i => by rw [← map_mul, rational_transform_eq, ← map_mul, (p.inv i).2.2.2.1]
  have valuation_bound_polynomial_eval := fun l h i => (hs l h).1.adjoint_commutator_estimate ((complex_linear_part_basis p i).map complex_of_rooted_direction_system)
  have id : ∀ l ∈ s, ∀ i, P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) * (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i))) = P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) := fun l h i => by
    rw [(valuation_bound_polynomial_eval l h i).mul_mul_mul_comm, eval_product_coeff_relation, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i))).map σ = P l' * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, map_lifted_matrix, ((hs l h).1.map σ (map_lifted_matrix σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (rank_preserved_under_extension _).1, ← symmetric_transform_components (eval_product_coeff_relation i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (complex_of_rooted_direction_system _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [symmetric_transform_components (id l h i), symmetric_transform_components (id l' h' i), ← k, LT.M.rank_map_eq_of_equivariance]
  have map_mul_epsilon_eq : ∀ i, Commute (real_coordinate_matrix_1 ρ z y) (bifiltration_and_deriv_compatibility_of_over (e i)) := fun i => (commute_real_coordinate_matrix p (complex_linear_part_basis p i) (by
    have := (projection_sum_smul_eq_self p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [rational_transform_eq (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show rational_matrix_to_real_1 (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (bifiltration_and_deriv_compatibility_of_over a) → Commute T (bifiltration_and_deriv_compatibility_of_over (e i)) → Commute (complex_of_rooted_direction_system T) (P l * complex_of_rooted_direction_system (bifiltration_and_deriv_compatibility_of_over (e i))) := fun l h i T u v =>
    ((hs l h).1.adjoint_commutator_estimate (u.map complex_of_rooted_direction_system)).mul_right (v.map complex_of_rooted_direction_system)
  have ja := (commute_real_coordinate_matrix p (.refl _) (commute_of_representation p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := exists_computable_phase_bound (exists_nonzero_twisted_power_sum ρ) (fun x y => ⟨_, (congrArg complex_of_rooted_direction_system (weight_bracket_eq_commutator p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (complex_of_rooted_direction_system (optional_sum_weight ρ _)).map σ = complex_of_rooted_direction_system (optional_sum_weight ρ _); rw [weighted_sum_single, map_lifted_matrix]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := complex_of_rooted_direction_system (real_coordinate_matrix_1 ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := root_weight_of_positive_form (S := polynomial_base ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (map_mul_epsilon_eq i)) (by
      rw [← (valuation_bound_polynomial_eval l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show real_coordinate_matrix_1 ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (map_mul_epsilon_eq _)) fun B b => V (cp l₀ h₀ _ _ ja (map_mul_epsilon_eq _)) (cp l₀ h₀ _ _ ja (map_mul_epsilon_eq _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := exists_approx_of_decomposition_invariant p hy valuation_bound_weighted_family x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (commute_of_representation p _) (u _), v.map complex_of_rooted_direction_system,
        cp l₀ h₀ _ _ (commute_of_representation p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (valuation_bound_polynomial_eval l h i).eq, ← mul_assoc, eval_product_coeff_relation]
  · rwa [← (valuation_bound_polynomial_eval l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.adjoint_commutator_estimate c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end finite_scale_index.is_adjoint_weight_basis.PolynomialMatrixFunctions
