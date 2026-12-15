import P.BlockDiagonalAdjoint_M91164
import P.EvalSumElimEqAlgebraMapMul_M24192

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix is_admissible_matrix.small_range_lie_subspace_laws is_admissible_matrix.LT.ComplexMatrices Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem bracket_block_diagonal (A A' : upper_half_plane_relation (g₁ + r₁) ℚ) (B B' : upper_half_plane_relation (g + r) ℚ) : ⁅sum_root_multiplicity_eq_degree A B, sum_root_multiplicity_eq_degree A' B'⁆ = sum_root_multiplicity_eq_degree ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, block_sum_mul, block_sum_mul, block_matrix_sub]; rfl
theorem paired_induction (h4 : upper_half_plane_action_laws) {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} (h : polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform _ _)
    (P : upper_half_plane_relation (g₁ + r₁) ℚ → upper_half_plane_relation (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (zero_free_polydisc_iff_ring_bifiltration : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (function_subring_on : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((transfer_invariant_valuation_predicate s).map f) ((transfer_invariant_valuation_predicate T).map f)) :
    ∀ Z ∈ subobject_of_weighted_submodule (polynomial_sum_bound s T), ∃ A B, P A B ∧ Z = sum_root_multiplicity_eq_degree A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = sum_root_multiplicity_eq_degree A B}
      zero_mem' := ⟨0, 0, p0, block_sum_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, pair_map_add ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, zero_free_polydisc_iff_ring_bifiltration c _ _ a, smul_block_matrix ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, bracket_block_diagonal ..⟩ }
  have k : subobject_of_weighted_submodule (polynomial_sum_bound s T) ≤ 𝔥 := sInf_le (mem_cell_iff_scaled_bounds.2 fun f => ⟨_, _, function_subring_on f, by
    rw [transform_bound_of_continuation h4 s T h, map_block_matrix _ f.map_zero]⟩)
  exact fun Z int_109 => k int_109

theorem eval_polynomial_sum (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (A : upper_half_plane_relation (g₁ + r₁) ℂ) (B : upper_half_plane_relation (g + r) ℂ) :
    ev (polynomial_sum_bound s T) (sum_root_multiplicity_eq_degree A B) = polynomial_sum_bound (ev s A) (ev T B) := by
  have h : -polynomial_sum_bound s T = polynomial_sum_bound (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [polynomial_sum_add, add_neg_cancel, add_neg_cancel, cone_sum_eq_reindex, fromBlocks_zero]; rfl)
  simp only [eval_eq_quadratic_remainder, h, block_glue_components, matrix_product_map_mul, polynomial_sum_add]
theorem submodule_projection_criterion {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def polynomial_sum_range_bound (g₁ r₁ g r : ℕ) : WittCoordinateLift (g₁ + r₁) × WittCoordinateLift (g + r) →ₗ[ℂ] WittCoordinateLift ((g₁ + g) + (r₁ + r)) where
  toFun p := polynomial_sum_bound p.1 p.2
  map_add' p q := (polynomial_sum_add ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def analytic_composition_bound (g₁ r₁ g r : ℕ) : WittCoordinateLift ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] WittCoordinateLift (g₁ + r₁) where
  toFun X := X.submatrix (fun i => cone_add_add_swap g₁ r₁ g r (.inl i)) fun i => cone_add_add_swap g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem left_projection_polynomial_sum (a : WittCoordinateLift (g₁ + r₁)) (b : WittCoordinateLift (g + r)) : analytic_composition_bound g₁ r₁ g r (polynomial_sum_bound a b) = a := by
  ext i j
  show polynomial_sum_bound a b (cone_add_add_swap g₁ r₁ g r (.inl i)) (cone_add_add_swap g₁ r₁ g r (.inl j)) = a i j
  simp [polynomial_sum_bound]

theorem differential_condition_of_matrix_identities (l : ComplexMatrixIdentities) : continuous_derivative_condition_16 := by
  intro g₁ r₁ g r s hs T hT
  have h := (block_sum_mem_iff s T).2 ⟨hs, hT⟩
  have ad := ((l.module_condition_1 _ _).2.2 _ h).1
  obtain ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_uniform_rep_norm_bound l.analytic_matrix_condition_20 _ s T ad
  refine ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, ?_⟩
  have a := paired_induction l.analytic_matrix_condition_20 h (fun A _ => A ∈ subobject_of_weighted_submodule s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (mem_cell_iff_scaled_bounds.1 ((l.module_condition_1 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (polynomial_sum_bound s T) (toC (sum_root_multiplicity_eq_degree A B)) = polynomial_sum_bound (ev s (toC A)) (ev T (toC B)) :=
    fun A B => complexify_matrix_pair A B ▸ eval_polynomial_sum s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, sum_root_multiplicity_eq_degree A B ∈ subobject_of_weighted_submodule (polynomial_sum_bound s T)}
      zero_mem' := ⟨0, by rw [block_sum_zero]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← pair_map_add]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← smul_block_matrix]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← bracket_block_diagonal]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : subobject_of_weighted_submodule s ≤ 𝔥 := sInf_le (mem_cell_iff_scaled_bounds.2 fun f => ⟨(transfer_invariant_valuation_predicate T).map f, by
    rw [← map_block_matrix _ f.map_zero, ← transform_bound_of_continuation l.analytic_matrix_condition_20 s T h]; exact mem_cell_iff_scaled_bounds.1 ad.2.2 f⟩)
  have c : (eval_eq_sum_of_degree_cover (subobject_of_weighted_submodule (polynomial_sum_bound s T)) (polynomial_sum_bound s T)).map (analytic_composition_bound g₁ r₁ g r) = eval_eq_sum_of_degree_cover (subobject_of_weighted_submodule s) s := by
    rw [eval_eq_sum_of_degree_cover, Submodule.map_span, eval_eq_sum_of_degree_cover]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, int_109, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z int_109
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (left_projection_polynomial_sum _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (left_projection_polynomial_sum _ _)⟩
  have d : eval_eq_sum_of_degree_cover (subobject_of_weighted_submodule (polynomial_sum_bound s T)) (polynomial_sum_bound s T) ≤ LinearMap.range (polynomial_sum_range_bound g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, int_109, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z int_109
    exact ⟨(_, _), (e A B).symm⟩)
  have := submodule_projection_criterion (eval_eq_sum_of_degree_cover (subobject_of_weighted_submodule (polynomial_sum_bound s T)) (polynomial_sum_bound s T)) (analytic_composition_bound g₁ r₁ g r) (polynomial_sum_range_bound g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (eval_eq_sum_of_degree_cover 𝔨 T) (le_antisymm (fun X ⟨x1, deformed_anticommutator⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (left_projection_polynomial_sum u v).symm.trans deformed_anticommutator
      exact ⟨v, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection v).2 x1, rfl⟩) (by
      rintro _ ⟨v, wed_100, rfl⟩
      exact ⟨(ad_mul_vec_eq_inclusion_mul_ad_mul_projection v).1 wed_100, left_projection_polynomial_sum 0 v⟩))
  rw [c] at this
  exact this

end is_admissible_matrix.period_block_projection
