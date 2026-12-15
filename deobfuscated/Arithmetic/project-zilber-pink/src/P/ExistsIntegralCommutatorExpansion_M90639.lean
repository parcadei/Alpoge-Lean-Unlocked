import P.ExistsFiniteFiberOffExceptionalSet_M21202
import P.ExistsIntermediateFieldDescent_M42255
import P.ExistsIntegralAdjointSeparator_M70851

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.B
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.coordinate_neighborhood ArithmeticMatrix ArithmeticMatrix.L ArithmeticMatrix.PeriodDomainRepresentation
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform)
variable {g r j : ℕ} {B : PeriodDomainRepresentation g} {B' : PeriodDomainRepresentation (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b' : Fin B'.LieDirectSumDecomposition.n → upper_half_plane_relation (g * j) ℤ}

theorem block_diagonal_adjoint_injective {R : Type} : Function.Injective (PolynomialMethods.U.block_diagonal_adjoint (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [PolynomialMethods.U.block_diagonal_adjoint, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem block_diagonal_adjoint_reindex {R : Type} (z : complex_coordinate_condition B'.D.n R) : PolynomialMethods.U.block_diagonal_adjoint e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem ext_of_sum_coordinates {R : Type} {n : ℕ} {B : PeriodDomainRepresentation n} {z w : complex_coordinate_condition B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → complex_coordinate_condition B.E.n R} {z z' : complex_coordinate_condition B'.E.n R}
variable (e b b') in
def CanonicalAnticommutationRelations {R : Type} [Field R] (x : Fin j → complex_coordinate_condition B.E.n R) (z : complex_coordinate_condition B'.E.n R) : Prop :=
  commute_or_bounded_common_multiple R b' (z ∘ (B'.e ∘ .inl)) = exists_simple_lie_algebra_realization R j (fun i => commute_or_bounded_common_multiple R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = PolynomialMethods.U.block_diagonal_adjoint e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem common_multiple_map {n g : ℕ} (b : Fin n → upper_half_plane_relation g ℤ) (f : R →+ S) (x : complex_coordinate_condition n R) : commute_or_bounded_common_multiple S b (f ∘ x) = (commute_or_bounded_common_multiple R b x).map f := by
  ext p q
  simp only [fixed_pair_count, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem CanonicalAnticommutationRelations.map (h : CanonicalAnticommutationRelations e b b' x z) (f : R →+ S) : CanonicalAnticommutationRelations e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(common_multiple_map b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((map_iterated_block_embedding f.map_zero j _).trans
    (congrArg _ (funext fun _ => (common_multiple_map b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : PadicComplexRealization B.LieDirectSumDecomposition b B.π) (m' : PadicComplexRealization B'.LieDirectSumDecomposition b' B'.π)
include m' in
theorem CanonicalAnticommutationRelations.paired_splitting_comparison (h : CanonicalAnticommutationRelations e b b' x z) (h' : CanonicalAnticommutationRelations e b b' x z') : z = z' := ext_of_sum_coordinates (m'.common_multiple_map_injective (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem CanonicalAnticommutationRelations.inj (h : CanonicalAnticommutationRelations e b b' x z) (h' : CanonicalAnticommutationRelations e b b' x' z) : x = x' := funext fun i =>
  ext_of_sum_coordinates (m.common_multiple_map_injective (congrFun (iterated_block_embedding_injective j (h.1.symm.trans h'.1)) i)) (congrFun (block_diagonal_adjoint_injective (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem CanonicalAnticommutationRelations.exists_integral_commutator_expansion (p : PolynomialMethods.U.TupleClosureAxioms e) (h : CanonicalAnticommutationRelations e b b' x z) (h' : CanonicalAnticommutationRelations e b b' x' z') :
    CanonicalAnticommutationRelations e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [finite_witnesses_inl B'.prod_map_permuted_ratio, m'.exists_integral_commutator_expansion, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [finite_witnesses_inl B.prod_map_permuted_ratio, m.exists_integral_commutator_expansion]; rfl), by
  rw [finite_witnesses_comp_inr B'.prod_map_permuted_ratio, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (finite_witnesses_comp_inr B.prod_map_permuted_ratio _ _ _).symm)⟩
variable (e R) in
theorem exists_linear_relation_witness : ∃ t : (Fin j → complex_coordinate_condition B.E.n R) →ₗ[R] complex_coordinate_condition B'.E.n R, ∀ x, CanonicalAnticommutationRelations e b b' x (t x) := by
  choose s hs using fun x : Fin j → complex_coordinate_condition B.E.n R => m'.exists_specialization_preimage (specialization_block_sum j (fun i => commute_or_bounded_common_multiple R b (x i ∘ (B.e ∘ .inl))) fun _ => m.integral_matrix_over_ring _)
  obtain ⟨t, h⟩ : ∃ t : _ → complex_coordinate_condition B'.E.n R, ∀ x, CanonicalAnticommutationRelations e b b' x (t x) :=
    ⟨fun x => thi_100 B'.e (s x) _, fun x => ⟨(congrArg _ (block_projection_1 _ _)).trans (hs x), project_tail_blocks _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).paired_splitting_comparison m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).paired_splitting_comparison m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (commute_or_bounded_common_multiple R b) c (x i ∘ _)).symm)
end
theorem exists_additive_map_algebraic_kernel (a : EmbeddingWeightHypotheses) (p : PolynomialMethods.U.TupleClosureAxioms e) : ∃ q t, CompatibleLieEmbedding (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ theta_coordinate_value_pow_four_transform g r) → B'.image_kernel_factorizations (ArithmeticAlgebra.block_diagonal_adjoint e x) = t fun i => B.image_kernel_factorizations (x i) := by
  obtain ⟨b, -, m⟩ := exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨b', -, m'⟩ := exists_differential_span_certificate_1 B'.real_bound_of_theta_relations
  obtain ⟨q, hq⟩ := exists_linear_relation_witness e ℚ m m'
  obtain ⟨t, ht⟩ := exists_linear_relation_witness e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).exists_integral_commutator_expansion m m' p (hq y)).paired_splitting_comparison m' (hq _),
    fun x y => ((ht x).exists_integral_commutator_expansion m m' p (ht y)).paired_splitting_comparison m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).paired_splitting_comparison m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).paired_splitting_comparison m' (ht _)⟩, fun x h => CanonicalAnticommutationRelations.paired_splitting_comparison m' ⟨?_,
      (project_tail_blocks _ _).trans (congrArg (PolynomialMethods.U.block_diagonal_adjoint e) (funext fun i => (project_tail_blocks (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := local_components_realize_algebra a h
  rw [m'.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting _) (is_admissible_matrix.period_block_projection.block_matrix_pos_def j _ h).2, funext fun i => m.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting _) (h i).2] at c
  simp only [lie_filtration_coordinate, block_projection_1]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (exists_simple_lie_algebra_realization ℝ j) (2 : ℝ) fun i => commute_or_bounded_common_multiple ℝ b (B.π (is_admissible_matrix.local_component_lifting (x i).1))))
theorem map_update_sub_eq_single {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem eval_sum_elim_eq_algebra_map_mul (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : mv_polynomial_degree_bound_1 := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, ArithmeticAlgebra.block_diagonal_adjoint e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨mem_of_block_diagonal_mem j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨is_admissible_matrix.period_block_projection.block_matrix_pos_def j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := exists_additive_map_algebraic_kernel (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (block_diagonal_adjoint_eq_iff j (congrArg Prod.fst h)) i) 
      (congrFun (block_diagonal_adjoint_injective (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := exists_column_choice_for_det_product (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨mem_of_image_kernel m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (block_diagonal_adjoint_reindex _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, image_mem_iff_of_transform m, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩
  · have m := (X x).1 (mem_of_image_kernel o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := exi_113 a o.1 i
    obtain ⟨k, n', h'⟩ := L.exi_113 (f x (fun i => (m i).1) ▸ o.2) (image_mem_iff_of_transform (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (is_admissible_matrix.transfer_invariant_valuation_predicate z.1 - is_admissible_matrix.transfer_invariant_valuation_predicate (x i).1 ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔨 ↔
        is_admissible_matrix.transfer_invariant_valuation_predicate (ArithmeticAlgebra.block_diagonal_adjoint e (Function.update x i z)).1 - is_admissible_matrix.transfer_invariant_valuation_predicate (ArithmeticAlgebra.block_diagonal_adjoint e x).1 ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1) ∧ (B.image_kernel_factorizations z - B.image_kernel_factorizations (x i) ∈ derivation_residue_set k ↔
        B'.image_kernel_factorizations (ArithmeticAlgebra.block_diagonal_adjoint e (Function.update x i z)) - B'.image_kernel_factorizations (ArithmeticAlgebra.block_diagonal_adjoint e x) ∈ derivation_residue_set l.2) := fun u => ⟨by
      rw [h, ← map_update_sub_eq_single (fun z : B.P r => is_admissible_matrix.transfer_invariant_valuation_predicate z.1), map_sub, ← block_diagonal_adjoint_compatible a j _ fun i => (u i).1, ← block_diagonal_adjoint_compatible a j _ fun i => (m i).1]; rfl, by
      rw [h', ← map_update_sub_eq_single, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨mem_of_image_kernel v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, image_mem_iff_of_transform ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (mem_of_image_kernel v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, image_mem_iff_of_transform s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((analytic_of_height_hypotheses_1 a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => mem_of_image_kernel (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((exists_kernel_factorization_preimage a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (exists_kernel_factorization_preimage a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ image_mem_iff_of_transform ((X x).2 m))
    have spe_100 : ∑ i, is_admissible_matrix.dyadic_quadratic_valuation_bound (l.1 ⊓ is_admissible_matrix.subobject_of_weighted_submodule (x i).1 ⊓ o153732 g r) (x i).1 + ∑ i, B.E.dyadic_quadratic_valuation_bound (affine_lie_morphism_of_torsion_fixed l ⊓ B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations (x i))) (B.image_kernel_factorizations (x i)) ≤
        ∑ i, dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [twice_valuation_bound_eq_lift_add_finrank a (l := l ⊓ witt_lie_lift ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← witt_lie_lift_bot]
      exact add_le_add le_rfl (image_kernel_submodule_le a d y (s r) (n i))
    rw [lie_lift_dimension_estimate a d (s _) ((X x).2 m), witt_lie_lift_bot, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end ArithmeticAlgebra.B
