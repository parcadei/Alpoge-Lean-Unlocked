import P.FgAdjoinAndIsTranscendenceBasis_M87606
import P.EvalSumElimEqAlgebraMapMul_M24192
import P.NormalizedWeightCoordinates_M11044

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix Complex finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.fib_100.coordinate_neighborhood is_admissible_matrix.LT.ComplexMatrices PeriodDomainRepresentation
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal PlaceSpecialization GermExpressionBound exi_130)
open is_admissible_matrix (sum_root_multiplicity_eq_degree polynomial_sum_bound algebraic_descent_of_valuation_tests rational_block_condition low theta_coordinate_value_pow_four_transform local_component_lifting)
open is_admissible_matrix.small_range_lie_subspace_laws (pair_map_add block_matrix_sub smul_block_matrix place_specialization_sum_iff block_eigenvector_condition_iff paired_data_injective)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem paired_matrix_action_compatibility {R : Type} [CommRing R] (A B : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests (sum_root_multiplicity_eq_degree A B) = zero_free_polydisc_iff_ring_bifiltration g R (algebraic_descent_of_valuation_tests A, algebraic_descent_of_valuation_tests B) := block_matrix_ext fun u v => by
  have reindex_sigma_of_admissible : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (is_admissible_matrix.spe_100 g g u) = sum_order_index_equiv g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [is_admissible_matrix.spe_100, sum_order_equiv_inl_inl, sum_index_inl_inr, sum_order_equiv_inr_inl, sum_index_inr_inr]
  rw [algebraic_descent_of_valuation_tests, submatrix_apply, reindex_sigma_of_admissible, reindex_sigma_of_admissible, reindex_block_diagonal_apply_1]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def double_block_linear_map (R : Type) [CommRing R] : upper_half_plane_relation (g + r) R →ₗ[R] upper_half_plane_relation ((g + g) + (r + r)) R :=
  ⟨⟨sum_root_multiplicity_eq_degree 0, fun A B => by rw [pair_map_add, add_zero]⟩, fun c A => by rw [smul_block_matrix, smul_zero]; rfl⟩
def doubled_lie_embedding : upper_half_plane_relation (g + r) ℚ →ₗ⁅ℚ⁆ upper_half_plane_relation ((g + g) + (r + r)) ℚ where
  toLinearMap := double_block_linear_map ℚ
  map_lie' {A B} := show sum_root_multiplicity_eq_degree 0 (A * B - B * A) = sum_root_multiplicity_eq_degree 0 A * sum_root_multiplicity_eq_degree 0 B - sum_root_multiplicity_eq_degree 0 B * sum_root_multiplicity_eq_degree 0 A by
    rw [block_sum_mul, block_sum_mul, block_matrix_sub, sub_self]
theorem block_matrix_complexification (A : upper_half_plane_relation (g + r) ℚ) : is_admissible_matrix.toC (doubled_lie_embedding A) = sum_root_multiplicity_eq_degree 0 (is_admissible_matrix.toC A) :=
  (is_admissible_matrix.small_range_lie_subspace_laws.complexify_matrix_pair 0 A).trans (congrArg (sum_root_multiplicity_eq_degree · _) (Matrix.map_zero _ Rat.cast_zero))
theorem complexification_eq_map (𝔩 : SiegelGeometry.Lie (g + r)) : is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (𝔩.map doubled_lie_embedding) = (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩).map (double_block_linear_map ℂ) := by
  rw [is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' block_matrix_complexification))
theorem dyadic_valuation_bound_transport (𝔩 : SiegelGeometry.Lie (g + r)) (s T : WittCoordinateLift (g + r)) : is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩.map doubled_lie_embedding) (polynomial_sum_bound s T) = is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 T := by
  let β : WittCoordinateLift (g + r) →ₗ[ℂ] WittCoordinateLift ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (is_admissible_matrix.cone_add_add_swap g r g r) (is_admissible_matrix.cone_add_add_swap g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : is_admissible_matrix.eval_eq_sum_of_degree_cover (𝔩.map doubled_lie_embedding) (polynomial_sum_bound s T) = (is_admissible_matrix.eval_eq_sum_of_degree_cover 𝔩 T).map β := by
    rw [is_admissible_matrix.small_range_lie_subspace_laws.evaluation_eq_map, is_admissible_matrix.small_range_lie_subspace_laws.evaluation_eq_map, complexification_eq_map, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (is_admissible_matrix.small_range_lie_subspace_laws.polynomial_sum_evaluation_zero s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem commutator_annihilates_lower_vectors {A B : upper_half_plane_relation (g + r) ℚ} (a : rational_block_condition A) (b : rational_block_condition B) :
    PlaceSpecialization (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨commutator_mem_chart a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def block_lie_algebra (g r : ℕ) : SiegelGeometry.Lie (g + r) where
  carrier := {A | PlaceSpecialization A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(matrix_subspace_2 _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(matrix_subspace_2 _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(matrix_subspace_2 _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := commutator_annihilates_lower_vectors ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem rational_block_of_mem {A : upper_half_plane_relation (g + r) ℚ} (a : A ∈ block_lie_algebra g r) : rational_block_condition (doubled_lie_embedding A) :=
  ⟨place_specialization_sum_iff.2 ⟨(matrix_subspace_2 _ ℚ).zero_mem, a.1⟩, 0, (block_eigenvector_condition_iff 0).2 ⟨(block_lie_algebra g r).zero_mem.2, a.2⟩⟩
theorem image_mem_iff_of_transform (B : PeriodDomainRepresentation g) {x : B.P r} (m : x.1 ∈ theta_coordinate_value_pow_four_transform g r) : B.image_kernel_factorizations x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.prod_map_permuted_ratio.2.1 _ _).trans (and_iff_right (B.real_bound_of_theta_relations.2.2.2.2.1.1 m.2))
theorem descent_membership_iff {B : PeriodDomainRepresentation g} {𝔩 : SiegelGeometry.Lie (g + r)} {a : complex_coordinate_condition B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : complex_coordinate_condition B.E.n ℚ | ∃ A ∈ 𝔩, algebraic_descent_of_valuation_tests A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, algebraic_descent_of_valuation_tests A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : is_admissible_matrix.ComplexMatrixIdentities)
include l
theorem mem_zero_locus_iff_1 {A : upper_half_plane_relation (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : upper_half_plane_relation (g + r) ℚ | rational_block_condition A ∧ algebraic_descent_of_valuation_tests A = 0} ↔ rational_block_condition A ∧ algebraic_descent_of_valuation_tests A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.module_condition_1 g r).2.1
  have q := (l.scalar_field_condition g r).1 ℚ
  let W : SiegelGeometry.Lie (g + r) :=
    { carrier := {A | rational_block_condition A ∧ algebraic_descent_of_valuation_tests A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.scalar_field_condition g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.scalar_field_condition g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem analytic_sequence_of_matrix_bounds {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : is_admissible_matrix.lie_subspace_compatible (block_lie_algebra g r) T ∧ ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (block_lie_algebra g r) T := by
  have a := fun T h => ((l.module_condition_1 g r).2.2 T h).1
  refine ⟨(((l.module_condition_1 g r).2.2 T h).2.2.2.1 (block_lie_algebra g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => commutator_annihilates_lower_vectors ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ j, (is_admissible_matrix.transfer_invariant_valuation_predicate T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (is_admissible_matrix.small_range_lie_subspace_laws.transform_eq_iff_restriction_eq _ _ j).2 fun y => by
      rw [Matrix.map_apply, (is_admissible_matrix.small_range_lie_subspace_laws.transform_eq_iff_restriction_eq _ _ j).1 ((((l.analytic_matrix_condition_20 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(matrix_subspace_2 _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem map_real_local_component {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : algebraic_descent_of_valuation_tests (is_admissible_matrix.transfer_invariant_valuation_predicate T) = (SiegelGeometry.complex_of_rooted_direction_system (local_component_lifting T)).map ofReal := by
  rw [(l.analytic_matrix_condition_20 g r T h).2.2.1]
  exact ((l.scalar_field_condition g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {E₂ : IsHypersurfacePresentation} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b' : Fin B'.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b₂ : Fin B₂.LieDirectSumDecomposition.n → upper_half_plane_relation (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : SeparatingLevelCoordinates e e₂ b b' b₂ Λ)
include h
theorem SeparatingLevelCoordinates.image_kernel_factorizations {x : B.P r} {x' : B'.P r} (m : x.1 ∈ theta_coordinate_value_pow_four_transform g r) (m' : x'.1 ∈ theta_coordinate_value_pow_four_transform g r) :
    B₂.image_kernel_factorizations (r := r + r) (polynomial_sum_bound x.1 x'.1, thi_100 e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ bound_succ_of_transfer e₂ (B.image_kernel_factorizations x) (B'.image_kernel_factorizations x') := by
  have m₂ := (block_sum_mem_iff _ _).2 ⟨m, m'⟩
  have c : SiegelGeometry.complex_of_rooted_direction_system (local_component_lifting (polynomial_sum_bound x.1 x'.1)) = zero_free_polydisc_iff_ring_bifiltration g ℝ (SiegelGeometry.complex_of_rooted_direction_system (local_component_lifting x.1), SiegelGeometry.complex_of_rooted_direction_system (local_component_lifting x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← map_real_local_component l m₂, transform_bound_of_continuation l.analytic_matrix_condition_20 _ _ m₂, paired_matrix_action_compatibility, map_real_local_component l m, map_real_local_component l m', zero_free_polydisc_of_coeff_dependent _ ofReal_zero])
  rw [h.m₂.complex_of_rooted_direction_system (local_component_lifting _) m₂.2, h.m.complex_of_rooted_direction_system (local_component_lifting _) m.2, h.m'.complex_of_rooted_direction_system (local_component_lifting _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem SeparatingLevelCoordinates.mul_vec_mem_target {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) y
  rw [mem_product_domain_iff h.p₂, mem_product_domain_iff B.prod_map_permuted_ratio, mem_product_domain_iff B'.prod_map_permuted_ratio] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.continuous_group_condition g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.continuous_group_condition g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.image_kernel_factorizations l (x := (_, d)) (x' := (_, d')) u u' ▸ (image_mem_iff_of_transform B₂ ((block_sum_mem_iff _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem SeparatingLevelCoordinates.den (G : is_admissible_matrix.ValuationGrowthHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) : ∃ c : ℕ, ∀ U N y, E₂.lie_subspace_compatible U y → E₂.subalgebra_compatibility U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.subalgebra_compatibility (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply B₂.E
  choose C1 h1 using fun P : matrix_transformation_group E₂.n => InvariantSubmodule.exists_quadratic_lattice_bound x.exists_quadratic_lattice_bound P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := bounded_integral_flat_relation.exists_simple_lie_algebra_realization ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action t o).1
  have s := bounded_integral_flat_relation.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (local_approximation_bound.matrix_condition_map t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, exi_145⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (local_approximation_bound.int_mul_vec_cast_rat _ _).symm, fun i => bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.antilinear_part_eq.exists_spanning_field_generators (fun w => by rw [real_of_rat_int_matrix, h.exists_integral_commutator_expansion]) (h.mul_vec_mem_target l o'.1) o')
  obtain ⟨η, i, j⟩ := h.algebraic_adjoin_of_dimension_gap G.f.coefficient_norm_1 G.f.matrix_nondegenerate x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert local_approximation_bound.matrix_condition_map i exi_145 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (inv_height_bound_iff_mul_mem γ⁻¹), show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
theorem SeparatingLevelCoordinates.tendsto_of_flat_valuation_transfer (ρ' : B'.ρ = commute_or_bounded_common_multiple ℚ b') (ρ₂ : B₂.ρ = commute_or_bounded_common_multiple ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : lie_subspace_compatible k x')
    (z : k.1 ≤ block_lie_algebra g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (polynomial_sum_bound x.1 z.1, thi_100 e x.2 z.2)
      lie_subspace_compatible k₂ (j x') ∧ analytic_sequence_of_auxiliary_hypotheses k₂ (j x') = j '' analytic_sequence_of_auxiliary_hypotheses k x' ∧ dyadic_quadratic_valuation_bound k₂ (j x') = dyadic_quadratic_valuation_bound k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ bound_succ_of_transfer e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, transfer_eval_product_index]⟩
  have antilinear_part_eq : NaturalMatrixEmbedding B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [real_of_rat_int_matrix, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((pair_eq_pair_iff_1 _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.exists_integral_commutator_expansion, ad_pair_apply h.p₂, mulVec_zero]⟩
  have homogeneous_relation_matrix : ∀ z : B'.P r, z.1 ∈ theta_coordinate_value_pow_four_transform g r → B'.image_kernel_factorizations z ∈ B'.E.X → B₂.image_kernel_factorizations (r := r + r) (polynomial_sum_bound x.1 z.1, thi_100 e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (image_mem_iff_of_transform B₂ ((block_sum_mem_iff _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (image_mem_iff_of_transform B' u).1 v⟩)
  have partial_derivative_relations : ∀ w, ad B₂.E.L ℝ (B₂.image_kernel_factorizations (r := r + r) (polynomial_sum_bound x.1 x'.1, thi_100 e x.2 x'.2)) *ᵥ (exists_positive_trace_ratio (β.map Int.cast) *ᵥ w) =
      exists_positive_trace_ratio (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.image_kernel_factorizations x') *ᵥ w) := fun w => by
    rw [real_of_rat_int_matrix, hβ, hβ, h.image_kernel_factorizations l hx.1 o.1.1, ← h.exists_integral_commutator_expansion, ad_pair_apply h.p₂, mulVec_zero]
  have m₂ := (block_sum_mem_iff _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @transform_bound_of_continuation g r g r l.analytic_matrix_condition_20
  refine ⟨(k.1.map doubled_lie_embedding, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, antilinear_part_eq.exists_spanning_field_generators partial_derivative_relations (homogeneous_relation_matrix _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (is_admissible_matrix.dyadic_quadratic_valuation_bound · _) (le_antisymm ?_ ?_)).trans (dyadic_valuation_bound_transport _ _ _))
      ((congrArg (B₂.E.dyadic_quadratic_valuation_bound · _) (le_antisymm ?_ ?_)).trans (antilinear_part_eq.dyadic_quadratic_valuation_bound partial_derivative_relations (homogeneous_relation_matrix _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact rational_block_of_mem (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (complexification_eq_map _).ge ⟨_, o.1.2.2 A a, show sum_root_multiplicity_eq_degree 0 _ = is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound _ _) * is_admissible_matrix.toC (doubled_lie_embedding A) - is_admissible_matrix.toC (doubled_lie_embedding A) * is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound _ _) from ?_⟩
    rw [gb _ _ m₂, block_matrix_complexification, block_sum_mul, block_sum_mul, block_matrix_sub, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (complexification_eq_map _).le u
    replace c : is_admissible_matrix.transfer_invariant_valuation_predicate Z = sum_root_multiplicity_eq_degree (0 + is_admissible_matrix.transfer_invariant_valuation_predicate x.1) (Y + is_admissible_matrix.transfer_invariant_valuation_predicate x'.1) := by rw [← pair_map_add, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := is_admissible_matrix.small_range_lie_subspace_laws.eval_sum_elim_eq_algebra_map_mul l.analytic_matrix_condition_20 m c
    obtain ⟨y, y', rfl⟩ := exists_split_fin_vector e y
    obtain ⟨c1, c2⟩ := paired_data_injective ((gb _ _ m).symm.trans c)
    obtain ⟨m1, dot_product_singleton_words⟩ := (block_sum_mem_iff _ _).1 m
    obtain rfl : s = x.1 := is_admissible_matrix.exponential_coordinate_list.eq_of_transfer_invariant (l.analytic_matrix_condition_20 g r _ m1).1 (l.analytic_matrix_condition_20 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, exists_unique_adic_variable_lift⟩ := (map_mem_of_generators_mem _).le w
    rw [real_of_rat_int_matrix, mulVecLin_apply, hβ, h.image_kernel_factorizations l hx.1 o.1.1, ← field_realization_eq_coordinates y, h.image_kernel_factorizations l (x := (x.1, y)) (x' := (T, y')) m1 dot_product_singleton_words, ← mulVec_sub, transfer_sub] at exists_unique_adic_variable_lift
    obtain ⟨d1, rfl⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 (h.inj exists_unique_adic_variable_lift)
    obtain rfl : y = x.2 := ((pair_eq_pair_iff_1 _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨dot_product_singleton_words, by rwa [c2, add_sub_cancel_right]⟩, (image_mem_iff_of_transform B' dot_product_singleton_words).2 ((h.p.2.1 _ _).1 ((image_mem_iff_of_transform B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (block_sum_mem_iff _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (complexification_eq_map _).ge ⟨_, u, show sum_root_multiplicity_eq_degree 0 _ = is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound _ _) - is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound _ _) by rw [gb _ _ m', gb _ _ m₂, block_matrix_sub, sub_self]⟩⟩,
      homogeneous_relation_matrix y m v, (map_mem_of_generators_mem _).ge ⟨_, w, ?_⟩⟩
    rw [real_of_rat_int_matrix, mulVecLin_apply, hβ, h.image_kernel_factorizations l hx.1 o.1.1, h.image_kernel_factorizations l hx.1 m, ← mulVec_sub, transfer_sub, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (mem_zero_locus_iff_1 l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (translated_action_injective
      (((paired_matrix_action_compatibility 0 A).symm.trans ((mem_zero_locus_iff_1 l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (mem_zero_locus_iff_1 l).2 ⟨rational_block_of_mem (z a), (paired_matrix_action_compatibility 0 A).trans
      ((congrArg (fun C => zero_free_polydisc_iff_ring_bifiltration g ℚ (0, C)) ((mem_zero_locus_iff_1 l).1 c).2).trans (map_zero (zero_free_polydisc_iff_ring_bifiltration g ℚ)))⟩⟩
  all_goals
    have eventually_residue_span_bound : ∀ (w : complex_coordinate_condition B'.E.n ℚ) (A : upper_half_plane_relation (g + r) ℚ), (algebraic_descent_of_valuation_tests (doubled_lie_embedding A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        algebraic_descent_of_valuation_tests A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := exists_split_fin_vector B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← coordinate_pair_zero (e := B.e), u, transfer_inl, transfer_inl, ρ', ρ₂, v, map_zero, show algebraic_descent_of_valuation_tests (doubled_lie_embedding A) = _ from paired_matrix_action_compatibility 0 A, translated_action_injective.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := descent_membership_iff.1 c
    exact ⟨w, ⟨a, descent_membership_iff.2 ⟨A, u, (eventually_residue_span_bound w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := descent_membership_iff.1 c
    exact ⟨⟨w, a, rfl⟩, descent_membership_iff.2 ⟨_, ⟨A, u, rfl⟩, (eventually_residue_span_bound w A).2 v⟩⟩
omit h l

theorem exists_rescaled_parameter_bounds (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) : filtration_integrability_condition_1 := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨b', ρ', m'⟩ := exists_differential_span_certificate_1 B'.real_bound_of_theta_relations
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_differential_span_certificate_1 B₂.real_bound_of_theta_relations
  obtain ⟨Λ, h⟩ := exists_separating_coordinates p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.cont_diff_at_smul_fderiv_apply
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := analytic_sequence_of_matrix_bounds a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (block_lie_algebra g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
    have s : analytic_sequence_of_auxiliary_hypotheses k z' ⊆ analytic_sequence_of_auxiliary_hypotheses (block_lie_algebra g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, mem_derivation_residue_set_top⟩
    have := h.tendsto_of_flat_valuation_transfer a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, dot_product_singleton_words⟩ := (block_sum_mem_iff _ _).1 u.1
    refine and_congr ((image_mem_iff_of_transform B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (image_mem_iff_of_transform B m1) (image_mem_iff_of_transform B' dot_product_singleton_words))).symm))
      (and_congr h.antilinear_part_eq.fg_adjoin_and_is_transcendence_basis ?_)
    rw [h.image_kernel_factorizations a.l m1 dot_product_singleton_words, ← real_of_rat_int_matrix]
    exact h.antilinear_part_eq.pow_mul_mem_of_span_mul_le
end ArithmeticMatrix.T
