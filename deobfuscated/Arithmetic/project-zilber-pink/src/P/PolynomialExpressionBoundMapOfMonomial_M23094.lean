import P.CommuteOfMemAdjoin_M67319
import P.ExistsRingMapsWithNilpotentImages_M08509
import P.ExistsIntegralAdjointSeparator_M92333
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
open Matrix Finset int_102 finite_scale_index.L finite_scale_index.Top.U
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition Pair)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem van_200 {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem mem_of_linear_tests (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, minpoly_eq_of_monic_irreducible R (X.map φ) ∈ W) : X ∈ W :=
  van_200 (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_mul_rational_matrix_1 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * minpoly_eq_of_monic_irreducible R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, minpoly_eq_of_monic_irreducible, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem map_rational_matrix_mul (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (minpoly_eq_of_monic_irreducible R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, minpoly_eq_of_monic_irreducible, map_sum, pm]
theorem map_rational_matrix_mul_vec (φ : R →ₗ[ℚ] ℚ) (x : complex_coordinate_condition b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (minpoly_eq_of_monic_irreducible R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, minpoly_eq_of_monic_irreducible, map_sum, pm]
theorem map_decomposition_coeff (φ : R →ₗ[ℚ] ℚ) {X : transform_compatible m R} {A : transform_compatible m ℚ} (h : X * minpoly_eq_of_monic_irreducible R A = minpoly_eq_of_monic_irreducible R A * X) : X.map φ * A = A * X.map φ := by
  rw [← map_mul_rational_matrix_1, h, map_rational_matrix_mul]
variable (R) in
def exists_ring_realization_of_stabilizer : transform_compatible m ℚ →ₐ[ℚ] transform_compatible m R := (Algebra.ofId ℚ R).mapMatrix
theorem matrix_realization_eq (A : transform_compatible m ℚ) : minpoly_eq_of_monic_irreducible R A = exists_ring_realization_of_stabilizer R A := rfl
theorem map_rational_matrix_eq (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (minpoly_eq_of_monic_irreducible R A).map τ = minpoly_eq_of_monic_irreducible R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem base_change_mem_adjoin {a x : transform_compatible m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : minpoly_eq_of_monic_irreducible R x ∈ Algebra.adjoin R {minpoly_eq_of_monic_irreducible R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {minpoly_eq_of_monic_irreducible R a}).restrictScalars ℚ).comap (exists_ring_realization_of_stabilizer R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem map_mem_adjoin_of_mem_base_change (φ : R →ₗ[ℚ] ℚ) {a : transform_compatible m ℚ} {x : transform_compatible m R} (h : x ∈ Algebra.adjoin R {minpoly_eq_of_monic_irreducible R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : transform_compatible m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [matrix_realization_eq, ← map_pow, show φ.mapMatrix (P.coeff i • exists_ring_realization_of_stabilizer R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem mem_adjoin_of_mem_adjoin_square {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem self_adjoint_of_mem_adjoin_square {S : Type} [CommRing S] {ψ a x : transform_compatible m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, commute_of_mem_adjoin (commute_of_mem_adjoin rfl p).symm q]
variable (R) in
def eval_extra_variable_mul (ρ : Fin b → transform_compatible m ℚ) : complex_coordinate_condition b R →ₗ[R] transform_compatible m R := Fintype.linearCombination R fun k => minpoly_eq_of_monic_irreducible R (ρ k)
section
variable (ρ : Fin b → transform_compatible m ℚ)
theorem eval_eq_sum_smul (u : complex_coordinate_condition b R) : eval_extra_variable_mul R ρ u = ∑ k, u k • minpoly_eq_of_monic_irreducible R (ρ k) := rfl
theorem eval_linear_combination_1 (x : complex_coordinate_condition b ℚ) : minpoly_eq_of_monic_irreducible R (∑ k, x k • ρ k) = eval_extra_variable_mul R ρ (exists_homogeneous_polynomial_over_algebra R x) := Matrix.ext fun i j => by simp [eval_eq_sum_smul, minpoly_eq_of_monic_irreducible, exists_homogeneous_polynomial_over_algebra, Matrix.sum_apply]
theorem map_linear_combination_matrix (φ : R →ₗ[ℚ] ℚ) (u : complex_coordinate_condition b R) : (eval_extra_variable_mul R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [eval_eq_sum_smul, minpoly_eq_of_monic_irreducible, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem map_eval_linear_combination (τ : R →+* R') (u : complex_coordinate_condition b R) : (eval_extra_variable_mul R ρ u).map τ = eval_extra_variable_mul R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [eval_eq_sum_smul, minpoly_eq_of_monic_irreducible, Matrix.sum_apply]
theorem eval_single_one (k) : eval_extra_variable_mul R ρ (Pi.single k 1) = minpoly_eq_of_monic_irreducible R (ρ k) := by simp [eval_extra_variable_mul]
theorem eval_mul_vec_eq_sum_columns (S : Matrix (Fin b) (Fin c) R) (x : complex_coordinate_condition c R) : eval_extra_variable_mul R ρ (S *ᵥ x) = ∑ k, x k • eval_extra_variable_mul R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem polynomial_expression_bound_map_of_monomials {ρ' : Fin c → transform_compatible d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * minpoly_eq_of_monic_irreducible R (ρ' k) = eval_extra_variable_mul R ρ (Sᵀ k) * W) (x : complex_coordinate_condition c R) : W * eval_extra_variable_mul R ρ' x = eval_extra_variable_mul R ρ (S *ᵥ x) * W := by
  simp only [eval_mul_vec_eq_sum_columns, eval_eq_sum_smul ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def power_series_lift_of_generators : Subalgebra R (transform_compatible b R × transform_compatible m R) where
  carrier := {x | ∀ u, eval_extra_variable_mul R ρ (x.1 *ᵥ u) = x.2 * eval_extra_variable_mul R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem map_pair_mem (τ : R →+* R') {X Y} (h : (X, Y) ∈ power_series_lift_of_generators R ρ) : (X.map τ, Y.map τ) ∈ power_series_lift_of_generators R' ρ := fun u => by
  rw [eval_mul_vec_eq_sum_columns, eval_eq_sum_smul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← map_rational_matrix_eq τ, ← Matrix.map_mul, ← eval_single_one, ← h, map_eval_linear_combination, mulVec_single_one]; rfl
variable {ρ} in
theorem polynomial_estimate_of_height_data {B : Fin b → transform_compatible m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : transform_compatible m R} (e : ∀ u, x * eval_extra_variable_mul R ρ u = y * eval_extra_variable_mul R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← matrix_invariant_one, ← h]
  simp only [polynomial_map_sum, map_rational_matrix_mul_1, mul_sum, ← mul_assoc, ← eval_single_one, e]
end
variable {D : IsHypersurfacePresentation} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} {y v : complex_coordinate_condition D.n ℝ}
theorem map_mem_matrix_congruence (φ : R →ₗ[ℚ] ℚ) {X : transform_compatible D.n R} (h : X ∈ eval_two_relation_of_algebraic_coefficients D.L R) : X.map φ ∈ matrix_sequence_congruence D := fun x => map_decomposition_coeff φ (ad_base_change_1 (R := R) x ▸ chain_matrix_conditions_iff_descends.1 h _)
theorem pairing_eq_of_polynomial_constraint (h : subset_polynomial D.L y v) (u) : u ⬝ᵥ D.exists_exponential_summability y *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := by rw [local_approximation_bound.bilinear_form_eq_trace, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem mem_positive_part_iff_1 (h : y ∈ D.X) : v ∈ D.pp y ↔ subset_polynomial D.L y v := ⟨fun k => adjoint_condition_iff.2 (ad_sq_eq_neg h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (adjoint_condition_iff.1 k))⟩⟩
theorem commute_of_fixed_subspace {T : transform_compatible D.n ℝ} {r : complex_coordinate_condition D.n ℝ →ₗ[ℝ] transform_compatible m ℝ} (exists_integral_commutator_expansion : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : transform_compatible m ℝ} (l : ℝ)
    (eval_product_coeff_relation : E * E = E) (block_matrix_complexity_bound : ∀ x, T *ᵥ x = x → Commute (r x) E) (h_arg_2747 : ∀ x, Commute (r x) ζ) (h_loc_2791 : Commute E ζ) {𝔭 : Set (complex_coordinate_condition D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [exists_integral_commutator_expansion, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← exists_integral_commutator_expansion, (h v p).2, map_zero])).smul_right l).add_right (h_arg_2747 v)).mul_right (block_matrix_complexity_bound v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((block_matrix_complexity_bound _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right h_loc_2791).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (exists_rat_trace_of_cubic (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (block_matrix_complexity_bound v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((block_matrix_complexity_bound y f).symm.smul_right l).add_right h_loc_2791).eq, mul_assoc _ E, eval_product_coeff_relation, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (h_arg_2747 v).mul_right (block_matrix_complexity_bound v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem eval_lie_bracket (x y : complex_coordinate_condition D.n R) : eval_extra_variable_mul R ρ (ad D.L R x *ᵥ y) = eval_extra_variable_mul R ρ x * eval_extra_variable_mul R ρ y - eval_extra_variable_mul R ρ y * eval_extra_variable_mul R ρ x := ad_sum_eq_commutator _ (fun i j => by
  simpa only [matrix_realization_eq, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (exists_ring_realization_of_stabilizer R) (p.lie i j).1) x y
omit p in
theorem matrix_product_eq_neg_reverse {x : transform_compatible m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (minpoly_eq_of_monic_irreducible R x)ᵀ * minpoly_eq_of_monic_irreducible R ψ = -(minpoly_eq_of_monic_irreducible R ψ * minpoly_eq_of_monic_irreducible R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (exists_ring_realization_of_stabilizer R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem eval_skew_adjoint (x : complex_coordinate_condition D.n R) : (eval_extra_variable_mul R ρ x)ᵀ * minpoly_eq_of_monic_irreducible R ψ = -(minpoly_eq_of_monic_irreducible R ψ * eval_extra_variable_mul R ρ x) := by
  simp only [eval_eq_sum_smul, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => matrix_product_eq_neg_reverse (R := R) (p.lie k k).2.1]
theorem commute_eval_extra_variable_base_change (x : complex_coordinate_condition D.n R) : Commute (eval_extra_variable_mul R ρ x) (minpoly_eq_of_monic_irreducible R a) := eval_eq_sum_smul ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (exists_ring_realization_of_stabilizer R)) _
theorem hat : ∃ ω ∈ matrix_sequence_congruence D, (minpoly_eq_of_monic_irreducible R ω, minpoly_eq_of_monic_irreducible R a * minpoly_eq_of_monic_irreducible R a) ∈ power_series_lift_of_generators R ρ ∧ ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L R, ∃ Y ∈ Algebra.adjoin R {minpoly_eq_of_monic_irreducible R a * minpoly_eq_of_monic_irreducible R a}, (X, Y) ∈ power_series_lift_of_generators R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (minpoly_eq_of_monic_irreducible R ω, minpoly_eq_of_monic_irreducible R a * minpoly_eq_of_monic_irreducible R a) ∈ power_series_lift_of_generators R ρ := fun u => by
    rw [eval_mul_vec_eq_sum_columns, eval_eq_sum_smul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1, ← h, eval_linear_combination_1]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (mem_of_linear_tests (Algebra.adjoin R {minpoly_eq_of_monic_irreducible R ω}).toSubmodule fun φ => base_change_mem_adjoin (k (map_mem_matrix_congruence φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, aeval_pair_mem_1 this P⟩
theorem fixed_vector_iff_commute (i) (u : complex_coordinate_condition D.n R) : minpoly_eq_of_monic_irreducible R (t i) *ᵥ u = u ↔ Commute (eval_extra_variable_mul R ρ u) (minpoly_eq_of_monic_irreducible R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => van_200 (W := LinearMap.eqLocus (LinearMap.mulRight R (minpoly_eq_of_monic_irreducible R (e i)) ∘ₗ eval_extra_variable_mul R ρ) (LinearMap.mulLeft R (minpoly_eq_of_monic_irreducible R (e i)) ∘ₗ eval_extra_variable_mul R ρ)) fun φ =>
    (eval_linear_combination_1 (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← map_rational_matrix_mul_vec, h])) (exists_ring_realization_of_stabilizer R) : Commute (eval_extra_variable_mul R ρ _) _),
  fun h => van_200 (W := LinearMap.eqLocus (minpoly_eq_of_monic_irreducible R (t i)).mulVecLin .id) fun φ => (rat_matrix_mul_vec_scalar_extension _ _).trans (congrArg (exists_homogeneous_polynomial_over_algebra R) ((k (φ ∘ u)).2
    (map_linear_combination_matrix ρ φ u ▸ map_decomposition_coeff φ h)))⟩
theorem trace_eq_scaled_quadratic_form (hy : y ∈ D.X) (f : ∀ i, aeval_eq_zero_iff_of_prime_relation (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v →
    (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, optional_sum_weight]⟩
  push Not at o
  obtain ⟨i, v₀, a0, exi_122, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ v = v → (eval_extra_variable_mul ℝ ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (bifiltration_and_deriv_compatibility_of_over (t i)).mulVecLin .id
  have hT : SurjectiveParabolicLieEndomorphism D.L (bifiltration_and_deriv_compatibility_of_over (t i)) := hom_intertwines_ad (p.inv i).1.2.2
  have hθ := parabolic_lie_automorphism_affine (mem_homogeneous_system_1 hy).1
  have exists_map_of_commuting_action : bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ y = y := f i
  have s : ∀ c, affine_map_intertwines D.L y *ᵥ c = c → bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(mem_positive_part_iff_1 hy).2 ((hθ.exists_integral_commutator_expansion _ _).trans (by rw [a, (mem_positive_part_iff_1 hy).1 m.1, ad_neg_2, neg_mulVec])), (hT.exists_integral_commutator_expansion _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have block_matrix_complexity_bound := fun x => (fixed_vector_iff_commute (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), affine_map_intertwines D.L y *ᵥ x = x ∧ bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ x = x ∧
      (eval_extra_variable_mul ℝ ρ x * eval_extra_variable_mul ℝ ρ y * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.exists_integral_commutator_expansion _ _).trans (by rw [(mem_positive_part_iff_1 hy).1 a.1, (mem_positive_part_iff_1 hy).1 b.1, ad_neg_2, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.exists_integral_commutator_expansion _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y affine_matrix_mul_vec_self exists_map_of_commuting_action v a
      have auxiliary_polynomial_substitution_1 : ∀ X, (eval_extra_variable_mul ℝ ρ v * X * bifiltration_and_deriv_compatibility_of_over (e i)).trace = (X * eval_extra_variable_mul ℝ ρ v * bifiltration_and_deriv_compatibility_of_over (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (block_matrix_complexity_bound v a.2).symm
      have s2 : (eval_extra_variable_mul ℝ ρ (ad D.L ℝ v *ᵥ y) * eval_extra_variable_mul ℝ ρ w * bifiltration_and_deriv_compatibility_of_over (e i)).trace = (eval_extra_variable_mul ℝ ρ w * eval_extra_variable_mul ℝ ρ (ad D.L ℝ v *ᵥ y) * bifiltration_and_deriv_compatibility_of_over (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (eval_extra_variable_mul ℝ ρ w * Y).trace) (block_matrix_complexity_bound _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (eval_extra_variable_mul ℝ ρ w * Y * bifiltration_and_deriv_compatibility_of_over (e i)).trace) (eval_lie_bracket p v y)
      have := auxiliary_polynomial_substitution_1 (eval_extra_variable_mul ℝ ρ w * eval_extra_variable_mul ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, scaled_pairing_comm _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [ad_skew_adjoint, eval_lie_bracket p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (local_approximation_bound.matrix_pos_def_of_mem hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ local_approximation_bound.bilinear_form_eq_trace _ x ▸ o x m)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := k y' m
  have c : ∀ v ∈ 𝔭, bifiltration_and_deriv_compatibility_of_over (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, affine_matrix_mul_vec_self, shifted_commutator_sandwich_eq_zero]) (by rw [mulVec_sub, exists_map_of_commuting_action, mul_106]) v a
    have := (local_approximation_bound.matrix_pos_def_of_mem hy).dotProduct_mulVec_pos n
    rw [star_trivial, pairing_eq_of_polynomial_constraint ((mem_positive_part_iff_1 hy).1 b.1), ad_skew_adjoint, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have complex_linear_part_basis := Commute.map (p.inv i).2.2.2.2.2.1.symm rational_matrix_to_real_1
  have eval_product_coeff_relation : bifiltration_and_deriv_compatibility_of_over (e i) * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over (e i) := (map_mul rational_matrix_to_real_1 _ _).symm.trans (congrArg rational_matrix_to_real_1 (p.inv i).2.2.2.1)
  obtain ⟨bracket_quadratic_form_le, e1⟩ := commute_of_fixed_subspace (eval_lie_bracket p) 2 eval_product_coeff_relation block_matrix_complexity_bound (fun x => commute_of_mem_adjoin (commute_eval_extra_variable_base_change p x) p.cm.2.2.2.2.2.1) (commute_of_mem_adjoin complex_linear_part_basis p.cm.2.2.2.2.2.1) (by
    have : Commute (real_coordinate_matrix_1 ρ z y) (bifiltration_and_deriv_compatibility_of_over (e i)) := (commute_real_coordinate_matrix p complex_linear_part_basis (block_matrix_complexity_bound y exists_map_of_commuting_action).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 eval_product_coeff_relation, pow_succ', mul_assoc, show real_coordinate_matrix_1 ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m exists_map_of_commuting_action mul_106 c
  obtain ⟨definable_formula_exists_arrays, e2⟩ := commute_of_fixed_subspace (r := matrix_to_derivation_polynomial D.L ℝ) ad_mul_vec_eq_commutator 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← ad_eq_structure_matrix] using (mem_homogeneous_system_1 hy).1) m exists_map_of_commuting_action mul_106 c
  rw [one_pow, one_mul, mul_one, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ← dot_killing_mul_vec_eq_trace_2] at e2
  refine ⟨bracket_quadratic_form_le / 4 / definable_formula_exists_arrays, ?_⟩
  push_cast
  rw [← e1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (local_approximation_bound.matrix_pos_def_of_mem hy).dotProduct_mulVec_pos n'
    rw [star_trivial, local_approximation_bound.bilinear_form_eq_trace, shifted_commutator_sandwich_eq_zero, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), scaled_pairing_comm, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, exi_122⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((ad_sq_eq_neg hy a0).symm.trans (by rw [ad_mul_vec_eq_neg_swap y v₀, b, neg_zero, mulVec_zero]))
variable (k : AlgebraicCoordinateData ρ ψ z y)
include k
theorem exi_106 (a0 : a ≠ 0) {P : transform_compatible m ℝ} {c : ℝ} (h : bifiltration_and_deriv_compatibility_of_over a * bifiltration_and_deriv_compatibility_of_over a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, wed_100⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at wed_100
  have k : (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := bifiltration_and_deriv_compatibility_of_over a *ᵥ P *ᵥ v) fun e => wed_100 (mulVec_injective_of_isUnit
    ((exists_bounded_conjugate_fields p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map rational_matrix_to_real_1) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (bifiltration_and_deriv_compatibility_of_over a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, transpose_mul_eq_neg_mul p, neg_mul,
    mul_assoc, (commute_coordinate_exponent p (.refl _) (commute_of_representation p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (bifiltration_and_deriv_compatibility_of_over a), mulVec_mulVec _ (bifiltration_and_deriv_compatibility_of_over a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos wed_100).le
theorem exists_bounded_integral_polynomial (s : ∀ c : transform_compatible m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (frame_residual : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → transform_compatible m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → complex_coordinate_condition m ℚ) →ₗ[ℚ] complex_coordinate_condition m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases invariant_subspace_eq_bot_or_top p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, aeval_eq_zero_iff_of_prime_relation (t 0) u = u := fun u => (fixed_vector_iff_commute p 0 u).2 (by simp [eval_eq_sum_smul, r, matrix_lift_zero])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (frame_residual (eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ analytic_matrix_data.MatrixNorms.base_point_mem_1 (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((local_approximation_bound.matrix_pos_def_of_mem analytic_matrix_data.MatrixNorms.base_point_mem_1).dotProduct_mulVec_pos n)).ne' ((congrArg _ (pairing_eq_of_polynomial_constraint (adjoint_mul_vec_condition D.mem w) _)).trans
      (this.symm.trans (by simp [r, bifiltration_and_deriv_compatibility_of_over])))
  choose v wed_100 using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (wed_100 j) i⟩

end finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
