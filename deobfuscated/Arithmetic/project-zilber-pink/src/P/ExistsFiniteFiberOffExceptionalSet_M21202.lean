import P.ExistsFiniteFiberOffExceptionalSet_M33746
import P.BlockMatrixPosDef_M04731

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.B
open Matrix Module Complex is_admissible_matrix is_admissible_matrix.small_range_lie_subspace_laws is_admissible_matrix.LT.ComplexMatrices
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal PlaceSpecialization Lie complex_of_rooted_direction_system)
open is_admissible_matrix.period_block_projection (block_diagonal_adjoint block_matrix_pos_def)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def dot_product_singleton_words (g₁ r₁ g r : ℕ) : (upper_half_plane_relation (g₁ + r₁) R × upper_half_plane_relation (g + r) R) →ₐ[R] upper_half_plane_relation ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => sum_root_multiplicity_eq_degree p.1 p.2, fun _ _ => (pair_map_add ..).symm⟩, fun _ _ => (smul_block_matrix ..).symm⟩ block_embedding_one fun _ _ => (block_sum_mul ..).symm
theorem local_matrix_mul_vec_mem (A B : upper_half_plane_relation 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def adjoint_relation_of_comparison (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] upper_half_plane_relation 0 R := AlgHom.ofLinearMap 0 (local_matrix_mul_vec_mem R _ _) fun _ _ => local_matrix_mul_vec_mem R _ _
def optional_place_transition {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def combine_algebra_blocks : (j : ℕ) → (Fin j → upper_half_plane_relation (g + r) R) →ₐ[R] upper_half_plane_relation (g * j + r * j) R
  | 0 => adjoint_relation_of_comparison R _
  | j + 1 => (dot_product_singleton_words R (g * j) (r * j) g r).comp (optional_place_transition R (combine_algebra_blocks j))
def exists_simple_lie_algebra_realization : (j : ℕ) → (Fin j → upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (g * j) R
  | 0 => adjoint_relation_of_comparison R _
  | j + 1 => (dot_product_singleton_words R (g * j) 0 g 0).comp (optional_place_transition R (exists_simple_lie_algebra_realization j))
variable {R}
theorem fin_eq_of_init_and_last_eq {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem combine_algebra_blocks_injective : ∀ j, Function.Injective (combine_algebra_blocks (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := paired_data_injective (g₁ := g * j) (r₁ := r * j) h; fin_eq_of_init_and_last_eq (combine_algebra_blocks_injective j this.1) this.2
theorem iterated_block_embedding_injective : ∀ j, Function.Injective (exists_simple_lie_algebra_realization (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := paired_data_injective (g₁ := g * j) (r₁ := 0) (r := 0) h; fin_eq_of_init_and_last_eq (iterated_block_embedding_injective j this.1) this.2
theorem specialization_of_combine_blocks : ∀ j (A : Fin j → upper_half_plane_relation (g + r) R), PlaceSpecialization (combine_algebra_blocks R j A) → ∀ i, PlaceSpecialization (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (place_specialization_sum_iff (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨specialization_of_combine_blocks j (Fin.init A) this.1, this.2⟩
theorem specialization_block_sum : ∀ j (A : Fin j → upper_half_plane_relation g R), (∀ i, PlaceSpecialization (A i)) → PlaceSpecialization (exists_simple_lie_algebra_realization R j A)
  | 0, _, _ => local_matrix_mul_vec_mem R _ _
  | j + 1, A, h => (place_specialization_sum_iff (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨specialization_block_sum j (Fin.init A) fun _ => h _, h _⟩
theorem low_eigenvectors_of_combine_blocks (c : R) : ∀ j (A : Fin j → upper_half_plane_relation (g + r) R), (∀ k, combine_algebra_blocks R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (block_eigenvector_condition_iff (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨low_eigenvectors_of_combine_blocks c j (Fin.init A) this.1, this.2⟩
theorem paired_matrix_action_compatibility (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) : algebraic_descent_of_valuation_tests (sum_root_multiplicity_eq_degree A B) = sum_root_multiplicity_eq_degree (r₁ := 0) (r := 0) (algebraic_descent_of_valuation_tests A) (algebraic_descent_of_valuation_tests B) :=
  matrix_ext_of_eval_eq (r₁ := 0) (r := 0) fun u v => by
    have reindex_sigma_of_admissible : ∀ u : power_series_order_ideal g₁ ⊕ power_series_order_ideal g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (sum_order_index_equiv g₁ 0 g 0 u) =
        sum_order_index_equiv g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((sum_order_equiv_inl_inl _).trans (congrArg Sum.inl (cone_swap_left_cast (r₁ := 0) a)))).trans ((sum_order_equiv_inl_inl _).trans (congrArg Sum.inl (cone_swap_left_cast a))).symm,
        (congrArg _ ((sum_index_inl_inr _).trans (congrArg Sum.inr (cone_swap_left_cast (r₁ := 0) a)))).trans ((sum_index_inl_inr _).trans (congrArg Sum.inr (cone_swap_left_cast a))).symm,
        (congrArg _ ((sum_order_equiv_inr_inl _).trans (congrArg Sum.inl (cone_swap_right_cast (r := 0) a)))).trans ((sum_order_equiv_inr_inl _).trans (congrArg Sum.inl (cone_swap_right_cast a))).symm,
        (congrArg _ ((sum_index_inr_inr _).trans (congrArg Sum.inr (cone_swap_right_cast (r := 0) a)))).trans ((sum_index_inr_inr _).trans (congrArg Sum.inr (cone_swap_right_cast a))).symm]
    refine ((congrArg₂ (sum_root_multiplicity_eq_degree A B) (reindex_sigma_of_admissible u) (reindex_sigma_of_admissible v)).trans ((reindex_block_diagonal_apply_1 ..).trans ?_)).trans (reindex_block_diagonal_apply_1 ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem iterated_block_descent : ∀ j (A : Fin j → upper_half_plane_relation (g + r) R), algebraic_descent_of_valuation_tests (combine_algebra_blocks R j A) = exists_simple_lie_algebra_realization R j fun i => algebraic_descent_of_valuation_tests (A i)
  | 0, _ => local_matrix_mul_vec_mem R _ _
  | j + 1, A => (paired_matrix_action_compatibility (combine_algebra_blocks R j (Fin.init A)) _).trans (congrArg (sum_root_multiplicity_eq_degree (r₁ := 0) (r := 0) · _) (iterated_block_descent j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem root_multiplicity_sum_congr : ∀ j (A : Fin j → upper_half_plane_relation (g + r) R), (combine_algebra_blocks R j A).map f = combine_algebra_blocks S j fun i => (A i).map f
  | 0, _ => local_matrix_mul_vec_mem S _ _
  | j + 1, A => (map_block_matrix f h (combine_algebra_blocks R j (Fin.init A)) _).trans (congrArg (sum_root_multiplicity_eq_degree · _) (root_multiplicity_sum_congr j _))
theorem map_iterated_block_embedding : ∀ j (A : Fin j → upper_half_plane_relation g R), (exists_simple_lie_algebra_realization R j A).map f = exists_simple_lie_algebra_realization S j fun i => (A i).map f
  | 0, _ => local_matrix_mul_vec_mem S _ _
  | j + 1, A => (map_block_matrix (r₁ := 0) (r := 0) f h (exists_simple_lie_algebra_realization R j (Fin.init A)) _).trans (congrArg (sum_root_multiplicity_eq_degree (r₁ := 0) (r := 0) · _) (map_iterated_block_embedding j _))
end
theorem complexify_combine_blocks (A : Fin j → upper_half_plane_relation (g + r) ℚ) : toC (combine_algebra_blocks ℚ j A) = combine_algebra_blocks ℂ j fun i => toC (A i) := root_multiplicity_sum_congr Rat.cast_zero j A
theorem block_diagonal_adjoint_eq_iff : ∀ j, Function.Injective (block_diagonal_adjoint (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (cone_add_add_swap (g * j) (r * j) g r) _).injective h)
    fin_eq_of_init_and_last_eq (block_diagonal_adjoint_eq_iff j this.1) this.2.2.2
theorem mem_of_block_diagonal_mem : ∀ j (T : Fin j → WittCoordinateLift (g + r)), block_diagonal_adjoint j T ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) → ∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (block_sum_mem_iff (block_diagonal_adjoint j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨mem_of_block_diagonal_mem j _ this.1, this.2⟩
theorem commutator_single {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem witt_lie_lift_bot (T : WittCoordinateLift (g + r)) : witt_lie_lift ⊥ T = is_admissible_matrix.subobject_of_weighted_submodule T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem transfer_mem_subspace {𝔩 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (o : is_admissible_matrix.lie_subspace_compatible 𝔩 T) : ∀ Z ∈ exists_uniform_bound_of_small_sq_integral 𝔩, transfer_invariant_valuation_predicate T * Z - Z * transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔩 :=
  show exists_uniform_bound_of_small_sq_integral 𝔩 ≤ (exists_uniform_bound_of_small_sq_integral 𝔩).comap (analytic_matrix_data.ad (transfer_invariant_valuation_predicate T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : ArithmeticMatrix.EmbeddingWeightHypotheses)
include a
theorem block_diagonal_adjoint_compatible : ∀ j (T : Fin j → WittCoordinateLift (g + r)), (∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) → transfer_invariant_valuation_predicate (block_diagonal_adjoint j T) = combine_algebra_blocks ℂ j fun i => transfer_invariant_valuation_predicate (T i)
  | 0, _, _ => local_matrix_mul_vec_mem ℂ _ _
  | j + 1, T, h => (transform_bound_of_continuation a.l.analytic_matrix_condition_20 (block_diagonal_adjoint j (Fin.init T)) _ (block_matrix_pos_def (j + 1) T h)).trans (congrArg (sum_root_multiplicity_eq_degree · _) (block_diagonal_adjoint_compatible j _ fun _ => h _))
theorem exists_polynomial_growth_bound : ∀ j, ∀ Z ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j), ∀ A, transfer_invariant_valuation_predicate Z = combine_algebra_blocks ℂ j A → ∃ T, block_diagonal_adjoint j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := eval_sum_elim_eq_algebra_map_mul (g₁ := g * j) (r₁ := r * j) a.l.analytic_matrix_condition_20 m h
    obtain ⟨T', rfl⟩ := exists_polynomial_growth_bound j s ((block_sum_mem_iff s T).1 m).1 _ (paired_data_injective ((transform_bound_of_continuation a.l.analytic_matrix_condition_20 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ polynomial_sum_bound (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem exists_column_choice_for_det_product : ∃ 𝔨, ∀ Z, is_admissible_matrix.SmallRangeSequence 𝔨 Z ↔ Z ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) ∧ ∃ T, block_diagonal_adjoint j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.module_condition_1 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (combine_algebra_blocks ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (combine_algebra_blocks ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (complexify_combine_blocks A).symm⟩) o.2.2
    exact ⟨o.1, exists_polynomial_growth_bound a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, mem_cell_iff_scaled_bounds.2 fun f => ⟨mem_cell_iff_scaled_bounds.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (block_diagonal_adjoint_compatible a j T (mem_of_block_diagonal_mem j T m))).trans (root_multiplicity_sum_congr f.map_zero j _)).symm⟩⟩
variable {T : Fin j → WittCoordinateLift (g + r)}
theorem exi_113 {𝔩 : Lie (g * j + r * j)} (o : is_admissible_matrix.lie_subspace_compatible 𝔩 (block_diagonal_adjoint j T)) (i : Fin j) :
    ∃ 𝔨, is_admissible_matrix.lie_subspace_compatible 𝔨 (T i) ∧ ∀ A, A ∈ exists_uniform_bound_of_small_sq_integral 𝔨 ↔ combine_algebra_blocks ℂ j (Pi.single i A) ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((combine_algebra_blocks ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => upper_half_plane_relation (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := combine_algebra_blocks ℚ j (Pi.single i A)) (y := combine_algebra_blocks ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, commutator_single, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ exists_uniform_bound_of_small_sq_integral 𝔨 ↔ combine_algebra_blocks ℂ j (Pi.single i A) ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := fun A => by
    rw [mem_cell_iff_scaled_bounds, mem_cell_iff_scaled_bounds]
    refine forall_congr' fun f => ?_
    rw [root_multiplicity_sum_congr f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : upper_half_plane_relation (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := mem_of_block_diagonal_mem j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (combine_algebra_blocks ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using specialization_of_combine_blocks j _ s i, c, by simpa only [Pi.single_eq_same] using low_eigenvectors_of_combine_blocks c j _ t i⟩
  · have := transfer_mem_subspace o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [block_diagonal_adjoint_compatible a j T m, ← map_mul, ← map_mul, ← map_sub, commutator_single] at this
theorem lie_subspace_compatible_of_invariant {𝔩 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (o : is_admissible_matrix.lie_subspace_compatible 𝔩 T) {Z} (z : Z ∈ exists_uniform_bound_of_small_sq_integral 𝔩) : (1 + I • transfer_invariant_valuation_predicate T) * Z * (1 - I • transfer_invariant_valuation_predicate T) ∈ exists_uniform_bound_of_small_sq_integral 𝔩 := by
  obtain ⟨-, -, a3⟩ := analytic_matrix_data.exists_invariant_square_neg_one a.l.analytic_matrix_condition_20 o.1
  have := sub_mem ((exists_uniform_bound_of_small_sq_integral 𝔩).smul_mem I (transfer_mem_subspace o Z z)) ((exists_uniform_bound_of_small_sq_integral 𝔩).smul_mem (2 : ℂ)⁻¹ (transfer_mem_subspace o _ (transfer_mem_subspace o Z z)))
  generalize transfer_invariant_valuation_predicate T = K at a3 this
  have le_one_sub_inv_mul : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, le_one_sub_inv_mul, mul_neg]
  module
open ArithmeticMatrix.L (o153732 mem_lie_iff_value_tests lie_subspace_compatible_of_mem_1 lie_subspace_compatible_inf_1) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, is_admissible_matrix.lie_subspace_compatible 𝔩 (T i)) (d : ∀ i k, transfer_invariant_valuation_predicate (T i) - transfer_invariant_valuation_predicate (T k) ∈ exists_uniform_bound_of_small_sq_integral 𝔩) :
    is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.subobject_of_weighted_submodule (block_diagonal_adjoint j T) ⊓ o153732 _ _) (block_diagonal_adjoint j T) ≤ (g + r) ^ 2 + ∑ i, is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ is_admissible_matrix.subobject_of_weighted_submodule (T i) ⊓ o153732 g r) (T i) := by
  have m := block_matrix_pos_def j T fun i => (o i).1
  have G := block_diagonal_adjoint_compatible a j T fun i => (o i).1
  have b := fun i => (a.l.module_condition_1 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (local_condition_of_not_dvd (fun i => (is_admissible_matrix.subobject_of_weighted_submodule (T i)).toSubmodule) 𝔩.toSubmodule).map (combine_algebra_blocks ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(is_admissible_matrix.subobject_of_weighted_submodule (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have shifted_commutator_sandwich_eq_zero : is_admissible_matrix.subobject_of_weighted_submodule (block_diagonal_adjoint j T) ≤ 𝔮 := sInf_le (mem_cell_iff_scaled_bounds.2 fun f => ⟨fun i => (transfer_invariant_valuation_predicate (T i)).map f, fun i => ⟨mem_cell_iff_scaled_bounds.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ mem_cell_iff_scaled_bounds.1 (d i k) f⟩, by rw [G, root_multiplicity_sum_congr f.map_zero]; rfl⟩)
  have mul_106 : exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule (block_diagonal_adjoint j T) ⊓ o153732 _ _) ≤ (local_condition_of_not_dvd (fun i => exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule (T i) ⊓ o153732 g r)) (exists_uniform_bound_of_small_sq_integral 𝔩)).map (combine_algebra_blocks ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := shifted_commutator_sandwich_eq_zero u
      have z := iterated_block_embedding_injective j (((iterated_block_descent j A).symm.trans ((mem_lie_iff_value_tests a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (mem_lie_iff_value_tests a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (complexify_combine_blocks A).symm⟩)
  have N := lie_subspace_compatible_inf_1 a ((((a.l.module_condition_1 _ _).2.2 _ m).1).exists_spanning_field_generators a.l) (lie_subspace_compatible_of_mem_1 a m)
  have p := fun i => proj (analytic_matrix_data.exists_invariant_square_neg_one a.l.analytic_matrix_condition_20 (o i).1).1 (analytic_matrix_data.exists_invariant_square_neg_one a.l.analytic_matrix_condition_20 (o i).1).2.1
  have P : ∀ A, (1 + I • transfer_invariant_valuation_predicate (block_diagonal_adjoint j T)) * combine_algebra_blocks ℂ j A * (1 - I • transfer_invariant_valuation_predicate (block_diagonal_adjoint j T)) =
      combine_algebra_blocks ℂ j fun i => (1 + I • transfer_invariant_valuation_predicate (T i)) * A i * (1 - I • transfer_invariant_valuation_predicate (T i)) := fun A => by
    rw [G, ← map_one (combine_algebra_blocks ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have lie_bracket_matrix_intertwine : (4 : ℂ) ≠ 0 := by norm_num
  have := finrank_map_le_of_projections ((exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule (block_diagonal_adjoint j T) ⊓ o153732 _ _)).comap (combine_algebra_blocks ℂ j).toLinearMap) (ev (block_diagonal_adjoint j T) ∘ₗ (combine_algebra_blocks ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => eval_eq_sum_of_degree_cover (𝔩 ⊓ is_admissible_matrix.subobject_of_weighted_submodule (T i) ⊓ o153732 g r) (T i)) (fun A u => by
      have := (proj (analytic_matrix_data.exists_invariant_square_neg_one a.l.analytic_matrix_condition_20 m).1 (analytic_matrix_data.exists_invariant_square_neg_one a.l.analytic_matrix_condition_20 m).2.1 (combine_algebra_blocks ℂ j A)).1
      rw [P, show (fun i => (1 + I • transfer_invariant_valuation_predicate (T i)) * A i * (1 - I • transfer_invariant_valuation_predicate (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left lie_bracket_matrix_intertwine) fun k A u z i => by
      obtain ⟨B, v, e⟩ := mul_106 (lie_subspace_compatible_of_invariant a N u)
      obtain rfl := combine_algebra_blocks_injective j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [evaluation_eq_map]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (mem_cell_iff_scaled_bounds.2 fun f => ⟨⟨mem_cell_iff_scaled_bounds.1 w f, (mem_cell_iff_scaled_bounds.1 (v i).1 f).1⟩, (mem_cell_iff_scaled_bounds.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ lie_bracket_matrix_intertwine]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (mul_106.trans LinearMap.map_le_range), ← evaluation_eq_map, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem local_components_realize_algebra (m : ∀ i, T i ∈ theta_coordinate_value_pow_four_transform g r) : complex_of_rooted_direction_system (local_component_lifting (block_diagonal_adjoint j T)) = exists_simple_lie_algebra_realization ℝ j fun i => complex_of_rooted_direction_system (local_component_lifting (T i)) := by
  have e : ∀ g r, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, algebraic_descent_of_valuation_tests (transfer_invariant_valuation_predicate T) = (complex_of_rooted_direction_system (local_component_lifting T)).map ofReal := fun g r T h => by
    rw [(a.l.analytic_matrix_condition_20 g r T h).2.2.1]
    exact ((a.l.scalar_field_condition g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (block_matrix_pos_def j T m), block_diagonal_adjoint_compatible a j T m, iterated_block_descent, map_iterated_block_embedding ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end ArithmeticAlgebra.B
