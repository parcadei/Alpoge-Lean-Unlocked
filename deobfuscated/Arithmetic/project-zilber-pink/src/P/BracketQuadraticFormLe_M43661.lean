import P.LinearFactorPowDvdOfWeightGap_M27517
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.NormalizedWeightCoordinates_M11044
import P.MapAevalEqZeroOfKerLe_M17883
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ProjectionMatrix
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.L PeriodDomainRepresentation Module
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (bounded_aeval_of_common_denominator algebraic_descent_of_valuation_tests toC rational_block_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_fraction_of_adjoin_eq {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem finrank_map_of_injective_on {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← exists_fraction_of_adjoin_eq f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def complex_of_rooted_direction_system (f : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ) : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem linear_functional_matrix_extension (f : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : complex_coordinate_condition n ℂ) : (complex_of_rooted_direction_system f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [complex_of_rooted_direction_system, Fintype.linearCombination_apply, Matrix.sum_apply, toC, is_admissible_matrix.exponential_coordinate_list.subadditive_iteration_bound]
theorem comp_scalar_extension (φ : ℂ →ₗ[ℚ] ℚ) (x : complex_coordinate_condition n ℚ) : φ ∘ derivation_valuation_bound_mono ℂ x = φ 1 • x := funext fun i => by
  simpa [derivation_valuation_bound_mono, mul_comm] using φ.map_smul (x i) 1
theorem complexification_apply (f : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ) (x : complex_coordinate_condition n ℚ) : complex_of_rooted_direction_system f (derivation_valuation_bound_mono ℂ x) = minpoly_eq_of_monic_irreducible ℂ (f x) := eq_of_rat_linear_forms fun φ => by
  rw [linear_functional_matrix_extension, comp_scalar_extension, map_smul, ← map_smul_rat_matrix, one_smul]
theorem map_projective_data (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : upper_half_plane_relation g ℂ) (v : is_admissible_matrix.is_projective_tensor_power g r ℂ) (S : is_admissible_matrix.IteratedIdealBounds r ℂ) :
    (bounded_aeval_of_common_denominator c a v S).map φ = bounded_aeval_of_common_denominator (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = minpoly_eq_of_monic_irreducible ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, minpoly_eq_of_monic_irreducible, one_apply, apply_ite], map_mul_algebra_map_matrix]; rfl
  rw [bounded_aeval_of_common_denominator, bounded_aeval_of_common_denominator, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j <;>
    simp [is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, one_apply, apply_ite φ]
theorem linear_map_mem_of_span {U : RootCorootAxioms n} {V : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ u ∈ U, derivation_valuation_bound_mono ℂ u ∈ V) : exists_uniform_bound_of_small_sq_integral U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem derivation_variable_mem_supported {U : RootCorootAxioms n} {u} (h : u ∈ U) : derivation_valuation_bound_mono ℂ u ∈ exists_uniform_bound_of_small_sq_integral U := Submodule.subset_span ⟨u, h, rfl⟩
theorem imaginary_smul_cancel {x y : complex_coordinate_condition n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : transform_compatible n ℂ) : Submodule ℂ (complex_coordinate_condition n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem snd_eq_projection_zeta {M : transform_compatible n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : transform_compatible n ℂ) (x : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ) (T : WittCoordinateLift G) : complex_coordinate_condition n ℂ →ₗ[ℂ] WittCoordinateLift G where
  toFun x := derivation_to_triples T * complex_of_rooted_direction_system f x * stacked_period_matrix T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem eval_rational_period_map (f : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation G ℚ) (T : WittCoordinateLift G) (x : complex_coordinate_condition n ℚ) : ev f T (derivation_valuation_bound_mono ℂ x) = derivation_to_triples T * toC (f x) * stacked_period_matrix T :=
  congrArg (fun A : upper_half_plane_relation G ℂ => derivation_to_triples T * A * stacked_period_matrix T) (complexification_apply f x)
theorem complex_structure_sq_eq_neg_one {T : WittCoordinateLift (g + r)} (d : (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T).det ≠ 0) : is_admissible_matrix.transfer_invariant_valuation_predicate T * is_admissible_matrix.transfer_invariant_valuation_predicate T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [is_admissible_matrix.transfer_invariant_valuation_predicate, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem hypersurface_adjoint_relation {T : WittCoordinateLift (g + r)} (d : (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial T).det ≠ 0) {A : upper_half_plane_relation (g + r) ℂ} (h : is_admissible_matrix.transfer_invariant_valuation_predicate T * A = A * is_admissible_matrix.transfer_invariant_valuation_predicate T - (2 * I) • A)
    (e : derivation_to_triples T * A * stacked_period_matrix T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (is_admissible_matrix.exponential_coordinate_list.exists_period_matrix_eigenbasis T _).1 ((is_admissible_matrix.exponential_coordinate_list.mem_graded_generators_iff d _).2 rfl)
  have a : A * stacked_period_matrix T = stacked_period_matrix T * (A * stacked_period_matrix T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * stacked_period_matrix T), derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [stacked_period_matrix, fromRows_mul, Matrix.one_mul, ← stacked_period_matrix, ← e, fromRows_toRows]
  have b : is_admissible_matrix.transfer_invariant_valuation_predicate T * (A * stacked_period_matrix T) = I • (A * stacked_period_matrix T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : is_admissible_matrix.transfer_invariant_valuation_predicate T * (A * is_admissible_matrix.exponential_coordinate_list.NormalizedWeightCoordinates T) = (-3 * I) • (A * is_admissible_matrix.exponential_coordinate_list.NormalizedWeightCoordinates T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * is_admissible_matrix.exponential_coordinate_list.NormalizedWeightCoordinates T)) (complex_structure_sq_eq_neg_one d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * is_admissible_matrix.exponential_coordinate_list.NormalizedWeightCoordinates T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, is_admissible_matrix.exponential_coordinate_list.homogeneous_sum_expansion, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : ApproximateRootTranslations n} {μ₀ μ ν : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {P : Matrix (Fin B.LieDirectSumDecomposition.n) (Fin n) ℚ} {U : RootCorootAxioms n}
theorem map_adjoint_mul_vec (x y : complex_coordinate_condition n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.exists_integral_commutator_expansion x).2.1, mulVec_mulVec]
theorem mul_vec_eq_zero_of_mem_succ_1 {k : ℕ} {x : complex_coordinate_condition n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := ad_skew_adjoint (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← map_adjoint_mul_vec, ← map_adjoint_mul_vec, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← exists_approx_of_decomposition_invariant (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (local_matrix_mul_vec_mem u), o _ _ (supported_monomial_degree_bound u), o _ _ (dot_product_singleton_words u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem eq_zero_of_valuation_and_mul_vec_eq_zero {x : complex_coordinate_condition n ℂ} (h : complex_of_rooted_direction_system e.ρ x = 0) (k : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_vanishes fun φ => e.inj.2.1 _
  (by rw [← linear_functional_matrix_extension, h, Matrix.map_zero _ φ.map_zero]) (by rw [← map_sum_mul_of_mem_subfield, k]; exact funext fun _ => φ.map_zero)
theorem representation_ad_eq_commutator_1 (x y : complex_coordinate_condition n ℂ) : complex_of_rooted_direction_system e.ρ (ad D.L ℂ x *ᵥ y) = complex_of_rooted_direction_system e.ρ x * complex_of_rooted_direction_system e.ρ y - complex_of_rooted_direction_system e.ρ y * complex_of_rooted_direction_system e.ρ x :=
  linear_map_mem_of_span (U := ⊤) (V := LinearMap.eqLocus (complex_of_rooted_direction_system e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (complex_of_rooted_direction_system e.ρ x) - LinearMap.mulRight ℂ (complex_of_rooted_direction_system e.ρ x)) ∘ₗ complex_of_rooted_direction_system e.ρ)) (fun u _ => eq_of_rat_linear_forms fun φ => by
      show (complex_of_rooted_direction_system e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * complex_of_rooted_direction_system e.ρ _ - complex_of_rooted_direction_system e.ρ _ * _).map φ
      rw [complexification_apply, Matrix.map_sub _ φ.map_sub, map_mul_algebra_map_matrix, map_mul_rational, linear_functional_matrix_extension, linear_functional_matrix_extension, ← (e.exists_integral_commutator_expansion _).2.2, ← S.linear_map_ad_mul_vec]
      exact congrArg _ (funext fun i => map_dot_product_rational φ _ u)) (mem_cell_iff_scaled_bounds.2 fun _ => trivial)
theorem mem_root_system_image_iff (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.root_system_element U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.exists_integral_commutator_expansion x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem frame_matrix_action_formula {R : Type} [Field R] (x : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R (H e P) *ᵥ x = fib_100.thi_100 B.e (minpoly_eq_of_monic_irreducible R P *ᵥ x) (minpoly_eq_of_monic_irreducible R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [fib_100.thi_100, H, minpoly_eq_of_monic_irreducible, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem field_realization_eq_coordinates {R : Type} {x x' : complex_coordinate_condition B.LieDirectSumDecomposition.n R} {y y' : complex_coordinate_condition B.D.n R} : fib_100.thi_100 B.e x y = fib_100.thi_100 B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [fib_100.thi_100] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [fib_100.thi_100] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem exists_common_kernel_vector {R : Type} [Field R] {x : complex_coordinate_condition n R} : minpoly_eq_of_monic_irreducible R (H e P) *ᵥ x = 0 ↔ minpoly_eq_of_monic_irreducible R P *ᵥ x = 0 ∧ minpoly_eq_of_monic_irreducible R e.α *ᵥ x = 0 := by
  rw [frame_matrix_action_formula, ← field_realization_eq_coordinates, show fib_100.thi_100 B.e (0 : complex_coordinate_condition _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [fib_100.thi_100]]
theorem period_vector_identity {z : B.P r} : block_mem_lie_algebra_iff (B.image_kernel_factorizations z) = I • minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ ν ↔ block_mem_lie_algebra_iff (B.π (is_admissible_matrix.local_component_lifting z.1)) = I • minpoly_eq_of_monic_irreducible ℂ P *ᵥ ν ∧ block_mem_lie_algebra_iff z.2 = I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, frame_matrix_action_formula, ← field_realization_eq_coordinates, show block_mem_lie_algebra_iff (B.image_kernel_factorizations z) = fib_100.thi_100 B.e (block_mem_lie_algebra_iff (B.π (is_admissible_matrix.local_component_lifting z.1))) (block_mem_lie_algebra_iff z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [fib_100.thi_100, image_kernel_factorizations, block_mem_lie_algebra_iff]]
variable (a : EmbeddingWeightHypotheses)
include a
theorem exists_rational_representation_matrix : ∃ P : Matrix (Fin B.LieDirectSumDecomposition.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = algebraic_descent_of_valuation_tests (e.ρ x) := by
  choose c h using fun i => (B.real_bound_of_theta_relations.2.1 _).1 (descent_mul_eq a (e.exists_integral_commutator_expansion (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, algebraic_descent_of_valuation_tests]
theorem exp_coordinate_formula (m : μ ∈ exists_uniform_specialization_bounds D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = bounded_aeval_of_common_denominator (-1) 0 v S := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), mem_cell_iff_scaled_bounds.1 ((exists_uniform_bound_of_small_sq_integral U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← map_sum_mul_of_mem_subfield, mulVec_smul, mul_smul, show I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ μ = _ from shifted_commutator_sandwich_eq_zero.symm]
    exact funext fun i => by simp [φ, block_mem_lie_algebra_iff]
  · rw [← linear_functional_matrix_extension, map_smul, show (2 * I) • complex_of_rooted_direction_system e.ρ μ = _ from mul_106.symm, (a.l.analytic_matrix_condition_20 g r _ k.1).2.2.1, map_projective_data]
    refine ⟨_, _, congrFun₂ (congrArg₂ bounded_aeval_of_common_denominator ?_ (Matrix.ext fun i j => by simp [φ, is_admissible_matrix.exists_nonzero_twisted_power_sum])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ exists_uniform_specialization_bounds D μ₀ U) {d} (h : d ∈ U) (k : algebraic_descent_of_valuation_tests (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, tez_100, twm_100, v₀, S₀, analytic_tensor_entry⟩ := exp_coordinate_formula e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (theta_elimination_iff a).1 (e.exists_integral_commutator_expansion d).1
  obtain rfl : b = 0 := (recover_common_denominator_parameter a c b v S).symm.trans (q ▸ k)
  have M := (a.l.scalar_field_condition g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = bounded_aeval_of_common_denominator 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = bounded_aeval_of_common_denominator 0 0 (v + t • v) (S + t • (is_admissible_matrix.bilinear_operation_bound v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w tez_100 x u)), by simp only [mulVec_add, mulVec_smul, map_adjoint_mul_vec, twm_100, ad_zero_2]; simp, by
      rw [map_add, map_smul, (e.exists_integral_commutator_expansion w).2.2, q, analytic_tensor_entry, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelGeometry.PlaceSpecialization]) (by simp [SiegelGeometry.PlaceSpecialization]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := st (-1) _ (add_mem h (U.smul_mem c tez_100)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, analytic_tensor_entry, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := st (-2⁻¹) x x1 _ _ cubic_parameter_bound
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, h_le_4472.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, deformed_anticommutator, mulVec_add, mulVec_smul, twm_100, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show is_admissible_matrix.bilinear_operation_bound v₀ 0 = 0 by simp [is_admissible_matrix.bilinear_operation_bound], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = algebraic_descent_of_valuation_tests (e.ρ x))
include p
theorem projection_intertwines_ad_1 (x : complex_coordinate_condition n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := matrix_ext_of_eval_eq fun y => by
  have h := frame_matrix_action_formula (R := ℚ) e (P := P)
  simp only [rat_matrix_base_change_self] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.prod_map_permuted_ratio.1, map_adjoint_mul_vec, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.LieDirectSumDecomposition.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.real_bound_of_theta_relations.1 (by rw [B.real_bound_of_theta_relations.2.2.2.1, p, p, p, (e.exists_integral_commutator_expansion x).2.2]; exact descent_lie_bracket a (e.exists_integral_commutator_expansion x).1 (e.exists_integral_commutator_expansion y).1)]
  simp [fib_100.block_diagonal_adjoint, fib_100.thi_100, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem pairing_transform_mul_vec (x y : complex_coordinate_condition n ℂ) : minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ x) *ᵥ minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, S.linear_map_ad_mul_vec, S.linear_map_ad_mul_vec, map_sum_mul_of_mem_subfield, projection_intertwines_ad_1 e a p])
omit a in
theorem root_system_element_snd : (e.root_system_element U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (frame_matrix_action_formula e x).trans (by rw [k, B.real_bound_of_theta_relations.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (frame_matrix_action_formula e x)⟩
theorem coordinate_product_eq_inf {T : WittCoordinateLift (g + r)} (k : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (h : is_admissible_matrix.transfer_invariant_valuation_predicate T = (2 * I) • complex_of_rooted_direction_system e.ρ ν) : block_mem_lie_algebra_iff (B.π (is_admissible_matrix.local_component_lifting T)) = I • minpoly_eq_of_monic_irreducible ℂ P *ᵥ ν := by
  have := congrArg algebraic_descent_of_valuation_tests h
  rw [(a.l.analytic_matrix_condition_20 g r _ k).2.2.1, ((a.l.scalar_field_condition g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.real_bound_of_theta_relations.2.2.2.2.2 (is_admissible_matrix.local_component_lifting T) k.2, ← map_smul,
    show algebraic_descent_of_valuation_tests (complex_of_rooted_direction_system e.ρ _) = complex_of_rooted_direction_system B.ρ (minpoly_eq_of_monic_irreducible ℂ P *ᵥ ((2 * I) • ν)) from eq_of_rat_linear_forms fun φ => by rw [linear_functional_matrix_extension, map_sum_mul_of_mem_subfield, p, ← linear_functional_matrix_extension]; rfl,
    show is_admissible_matrix.exists_nonzero_twisted_power_sum _ = complex_of_rooted_direction_system B.ρ ((2 : ℂ) • block_mem_lie_algebra_iff (B.π (is_admissible_matrix.local_component_lifting T))) from Matrix.ext fun i j => by
      simp [is_admissible_matrix.exists_nonzero_twisted_power_sum, complex_of_rooted_direction_system, Fintype.linearCombination_apply, Matrix.sum_apply, block_mem_lie_algebra_iff, SiegelGeometry.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := eq_zero_of_dual_vanishes fun φ => B.real_bound_of_theta_relations.1 ((linear_functional_matrix_extension B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem factorization_mul_vec_eq (m : μ ∈ prime_quotient_substitution_relations D μ₀) : e.σ μ ∈ B.X r ∧ is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 = (2 * I) • complex_of_rooted_direction_system e.ρ μ ∧ block_mem_lie_algebra_iff (B.image_kernel_factorizations (e.σ μ)) = I • minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ μ :=
  let ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, mul_106, (period_vector_identity e).2 ⟨coordinate_product_eq_inf e a p k.1 mul_106, shifted_commutator_sandwich_eq_zero⟩⟩
theorem valuation_bound_of_canonical_data {l : B.L r} (m : μ ∈ prime_quotient_substitution_relations D μ₀) : SmallRangeSequence l (e.σ μ) ↔ (∀ A ∈ l.1, rational_block_condition A) ∧ B.E.Sub l.2 ∧
    μ ∈ exists_uniform_bound_of_small_sq_integral (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := factorization_mul_vec_eq e a p m
  have h1 : is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [shifted_commutator_sandwich_eq_zero, Submodule.smul_mem_iff _ (by simp)]
    exact (is_admissible_matrix.exponential_coordinate_list.exists_finite_eval_expansion (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [linear_functional_matrix_extension]; rfl)
  have h2 : B.image_kernel_factorizations (e.σ μ) ∈ derivation_residue_set l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.root_coordinate_mem, mul_106, Submodule.smul_mem_iff _ I_ne_zero, mem_cell_iff_scaled_bounds, map_sum_mul_of_mem_subfield]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, mem_cell_iff_scaled_bounds.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (mem_cell_iff_scaled_bounds.1 h.2.2 φ).1⟩, (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (mem_cell_iff_scaled_bounds.1 h.2.2 φ).2⟩⟩
theorem small_range_of_specialization (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ exists_uniform_specialization_bounds D μ₀ U) : SmallRangeSequence (e.root_system_element U) (e.σ μ) :=
  (valuation_bound_of_canonical_data e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (mem_root_system_image_iff e s).1 h; k ▸ (e.exists_integral_commutator_expansion x).1, by
    rw [root_system_element_snd e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, projection_intertwines_ad_1 e a p]⟩,
  mem_cell_iff_scaled_bounds.2 fun φ => have u := mem_cell_iff_scaled_bounds.1 m.2 φ; ⟨(mem_root_system_image_iff e s).2 ⟨_, u, rfl⟩, (root_system_element_snd e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem mul_vec_mem_of_span {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : exists_uniform_bound_of_small_sq_integral (U.map A.mulVecLin) ≤ (exists_uniform_bound_of_small_sq_integral U).map (minpoly_eq_of_monic_irreducible ℂ A).mulVecLin :=
  linear_map_mem_of_span (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, derivation_variable_mem_supported u, rational_cast_mul_vec A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ exists_uniform_specialization_bounds D μ₀ U) {z} (h : SmallRangeSequence (e.root_system_element U) z) :
    z ∈ e.σ '' exists_uniform_specialization_bounds D μ₀ U := by
  obtain ⟨x, x1, deformed_anticommutator⟩ := (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral U).map (complex_of_rooted_direction_system e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (mem_root_system_image_iff e s).1 k
    exact ⟨_, derivation_variable_mem_supported u, complexification_apply _ x⟩) ((is_admissible_matrix.exists_uniform_bound_of_small_sq_integral _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := mul_vec_mem_of_span _ (root_system_element_snd e p ▸ (exists_uniform_bound_of_small_sq_integral _).smul_mem I⁻¹ (LT.A.root_coordinate_mem.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at deformed_anticommutator y2
  replace y2 := (period_vector_identity e).1 y2
  obtain ⟨k, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := linear_map_mem_of_span (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.ker (complex_of_rooted_direction_system e.ρ)).map (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin).comap
    (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨derivation_variable_mem_supported b, (complexification_apply _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (rational_cast_mul_vec _ d').trans (q ▸ (rational_cast_mul_vec _ d).symm)⟩)
    (mem_cell_iff_scaled_bounds.2 fun φ => ⟨mem_cell_iff_scaled_bounds.1 (sub_mem x1 mixed_anticommutator_eq_scaled_delta) φ, (map_sum_mul_of_mem_subfield φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((coordinate_product_eq_inf e a p h.1.1 deformed_anticommutator).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ k = minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ _ from ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mulVec_sub, sub_sub_cancel])),
    deformed_anticommutator.trans (congrArg _ (show _ = complex_of_rooted_direction_system e.ρ _ by rw [map_sub, show complex_of_rooted_direction_system e.ρ k = 0 from mul_106, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 shifted_commutator_sandwich_eq_zero⟩, this.2.symm⟩
variable (m : μ ∈ prime_quotient_substitution_relations D μ₀)
include m
theorem ad_action_eq_commutator (x) : (2 * I) • complex_of_rooted_direction_system e.ρ (ad D.L ℂ μ *ᵥ x) = is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 * complex_of_rooted_direction_system e.ρ x - complex_of_rooted_direction_system e.ρ x * is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1 := by
  rw [representation_ad_eq_commutator_1, (factorization_mul_vec_eq e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem adjoint_intertwining (x) : ad B.E.L ℂ (block_mem_lie_algebra_iff (B.image_kernel_factorizations (e.σ μ))) *ᵥ minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ x = I • minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [pairing_transform_mul_vec e a p, (factorization_mul_vec_eq e a p m).2.2, ad_smul_of_comm_ring, smul_mulVec]
theorem top : SmallRangeSequence (e.root_system_element ⊤) (e.σ μ) := small_range_of_specialization e a p (fun _ _ _ _ => trivial) ⟨m, mem_cell_iff_scaled_bounds.2 fun _ => trivial⟩
theorem det_eq_vandermonde_sum : (is_admissible_matrix.exists_homogeneous_of_bounded_polynomial (e.σ μ).1).det ≠ 0 := (a.l.analytic_matrix_condition_20 g r _ (factorization_mul_vec_eq e a p m).1.1).1
theorem bracket_quadratic_form_le (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := snd_eq_projection_zeta.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (eq_zero_of_valuation_and_mul_vec_eq_zero e ?_ ((exists_common_kernel_vector e (P := P)).1 ?_).2)
  · have := complex_structure_sq_eq_neg_one (det_eq_vandermonde_sum e a p m)
    rw [(factorization_mul_vec_eq e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, representation_ad_eq_commutator_1, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ x) (ad_cube_eq_neg (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, adjoint_intertwining e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, imaginary_smul_cancel this, sub_self])
theorem definable_formula_exists_arrays (x) : B.E.pm (B.image_kernel_factorizations (e.σ μ)) *ᵥ minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ x = minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, adjoint_intertwining e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem eva_104 (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := det_eq_vandermonde_sum e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ad_action_eq_commutator e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, is_admissible_matrix.exponential_coordinate_list.period_mul_complex_structure_1 d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (is_admissible_matrix.transfer_invariant_valuation_predicate _), ((is_admissible_matrix.exponential_coordinate_list.exists_period_matrix_eigenbasis _ _).1 ((is_admissible_matrix.exponential_coordinate_list.mem_graded_generators_iff d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem map_bilinear_expression : B.E.slice (e.root_system_element ⊤).2 (B.image_kernel_factorizations (e.σ μ)) = (E (ad D.L ℂ μ)).map (minpoly_eq_of_monic_irreducible ℂ (H e P)).mulVecLin := by
  rw [root_system_element_snd e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := mul_vec_mem_of_span _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, bracket_quadratic_form_le e a p m x, (definable_formula_exists_arrays e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, projection_idempotent_1 (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨mem_cell_iff_scaled_bounds.2 fun φ => ⟨_, trivial, (map_sum_mul_of_mem_subfield φ _ x).symm⟩, _, (definable_formula_exists_arrays e a p m x).trans (congrArg (minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, snd_eq_projection_zeta.1 h, mulVec_neg]; module
theorem e2 : is_admissible_matrix.dyadic_quadratic_valuation_bound ((e.root_system_element ⊤).1 ⊓ o153732 g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (minpoly_eq_of_monic_irreducible ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : RootCorootAxioms n), ∀ y ∈ (⊤ : RootCorootAxioms n), ad D.L ℚ x *ᵥ y ∈ (⊤ : RootCorootAxioms n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    linear_map_mem_of_span (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (mem_cell_iff_scaled_bounds.2 fun φ => (map_sum_mul_of_mem_subfield φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (mem_root_system_image_iff e s).1 u
    have v := ((mem_lie_iff_value_tests a).1 v).2
    obtain ⟨y, -, mixed_anticommutator_eq_scaled_delta, y2⟩ := split e a s ⟨m, mem_cell_iff_scaled_bounds.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (exists_common_kernel_vector e (R := ℚ)).2 ⟨B.real_bound_of_theta_relations.1 (by rw [rat_matrix_base_change_self, p, map_sub, mixed_anticommutator_eq_scaled_delta, sub_zero, v, map_zero]), by
      rw [rat_matrix_base_change_self, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨bracket_quadratic_form_le e a p m (derivation_valuation_bound_mono ℂ (x - y)), (definable_formula_exists_arrays e a p m _).symm.trans (by rw [rational_cast_mul_vec, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, eva_104 e a p m, eva_104 e a p m, eval_rational_period_map, map_sub, mixed_anticommutator_eq_scaled_delta, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(mem_root_system_image_iff e s).2 ⟨u, trivial, rfl⟩, (mem_lie_iff_value_tests a).2 ⟨(e.exists_integral_commutator_expansion u).1, by
      rw [← p, show P *ᵥ u = 0 from ((exists_common_kernel_vector e (R := ℚ)).1 t).1, map_zero]⟩⟩, (eval_rational_period_map _ _ u).symm⟩
  · rw [show minpoly_eq_of_monic_irreducible ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : dyadic_quadratic_valuation_bound (e.root_system_element ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.root_system_element ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.root_system_element ⊤).1, algebraic_descent_of_valuation_tests A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [root_system_element_snd e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (mem_root_system_image_iff e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from frame_matrix_action_formula (R := ℚ) e x]; simp [fib_100.thi_100, rat_matrix_base_change_self]))⟩
  have v := finrank_map_of_injective_on (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (minpoly_eq_of_monic_irreducible ℂ (H e P)).mulVecLin) fun x h z => eq_zero_of_valuation_and_mul_vec_eq_zero e (hypersurface_adjoint_relation (det_eq_vandermonde_sum e a p m) (by
    have := ad_action_eq_commutator e a p m x
    rw [snd_eq_projection_zeta.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((exists_common_kernel_vector e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [dyadic_quadratic_valuation_bound, inf_eq_left.2 u, ← (count_le_succ_height_mul_pi _ _ _ (lie_compatible_of_small_range (top e a p m).2)).2.2.2.2.2.2.1, map_bilinear_expression e a p m, ← o153732, e2 e a p m, v, add_comm, exists_fraction_of_adjoin_eq]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem valuation_criterion_for_integrality (x : LieHeightHypotheses) (l1 : analytic_regularity_hypothesis_3) : local_conjugate_weight_compatibility := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := exists_rational_representation_matrix e a
  have M := a.l.scalar_field_condition g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => mul_vec_eq_zero_of_mem_succ_1 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.count_le_succ_height_mul_pi, ?_, fun U s μ h => ⟨small_range_of_specialization e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (small_range_of_specialization e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ small_range_of_specialization e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : bounded_aeval_of_common_denominator 0 0 0 0 = (0 : upper_half_plane_relation (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : is_admissible_matrix.IteratedIdealBounds r ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ :=
      { toFun := bounded_aeval_of_common_denominator 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← finrank_map_of_injective_on f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← finrank_map_of_injective_on e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.auxiliary_polynomial_substitution_1.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.auxiliary_polynomial_substitution_1.2 A).1 u
    exact (mem_root_system_image_iff e s).2 ⟨y, k b, rfl⟩
  have t := (valuation_bound_of_canonical_data e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.exists_integral_commutator_expansion y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, projection_intertwines_ad_1 e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((valuation_bound_of_canonical_data e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.auxiliary_polynomial_substitution_1.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((exists_common_kernel_vector e (R := ℚ)).2 ⟨B.real_bound_of_theta_relations.1 (by rw [rat_matrix_base_change_self, p, q, recover_common_denominator_parameter a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end ArithmeticMatrix.ProjectionMatrix
