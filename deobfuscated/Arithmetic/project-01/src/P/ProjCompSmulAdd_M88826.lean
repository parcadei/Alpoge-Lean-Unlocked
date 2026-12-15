import P.ChainOfInjectiveReindexing_M50399
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723
import P.ExAdd_M92845

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def proj_comp_smul_add (i : ι) : auxiliary_index_type (Σ i, n i) →ₗ[ℚ] auxiliary_index_type (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def flat_bound_of_surjective_tests (a : ∀ i, auxiliary_index_type (n i)) : auxiliary_index_type (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def sigma_fiber_coordinates_1 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def restrict_sigma_pair {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (sigma_fiber_coordinates_1 a.1 i, sigma_fiber_coordinates_1 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem dot_product_sigma {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, sigma_fiber_coordinates_1 x i ⬝ᵥ sigma_fiber_coordinates_1 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem block_projection_mul_vec {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    sigma_fiber_coordinates_1 (blockDiagonal' A *ᵥ x) i = A i *ᵥ sigma_fiber_coordinates_1 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [dot_product_sigma, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem block_diagonal_scale_component (a : V (Σ i, n i)) (i) :
    sigma_fiber_coordinates_1 (eve_101 (blockDiagonal' Ω) a) i = eve_101 (Ω i) (restrict_sigma_pair a i) :=
  congrArg (· + complex_of_rooted_direction_system (sigma_fiber_coordinates_1 a.2 i)) (block_projection_mul_vec Ω (complex_of_rooted_direction_system a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem adjoint_approximation_block_diagonal (h : ∀ i, Adj_101 (Ω i)) : Adj_101 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, dot_product_sigma]
  simp only [block_projection_mul_vec]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem theta_character_sum {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : auxiliary_index_type m → k} (h : EvenThetaCharacter r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem nondegenerate_iff_componentwise (a b : auxiliary_index_type (Σ i, n i)) (x : ∀ i, auxiliary_index_type (n i)) : (∀ i, proj_comp_smul_add i (flat_bound_of_surjective_tests x) = x i) ∧
    (flat_bound_of_surjective_tests fun i => proj_comp_smul_add i a) = a ∧ auxiliary_polynomial_substitution_1 a b = ∑ i, auxiliary_polynomial_substitution_1 (proj_comp_smul_add i a) (proj_comp_smul_add i b) ∧
      (a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ ↔ ∀ i, proj_comp_smul_add i a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [auxiliary_polynomial_substitution_1, dot_product_sigma, ← Finset.sum_sub_distrib]
    rfl
  · simp only [is_dependent_over_set.NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem pairing_eq_sum_projections (a b : auxiliary_index_type (Σ i, n i)) : auxiliary_polynomial_substitution_1 a b = ∑ i, auxiliary_polynomial_substitution_1 (proj_comp_smul_add i a) (proj_comp_smul_add i b) :=
  (nondegenerate_iff_componentwise a b 0).2.2.1

theorem nondegenerate_projection {a : auxiliary_index_type (Σ i, n i)} : a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ ↔ ∀ i, proj_comp_smul_add i a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ :=
  (nondegenerate_iff_componentwise a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem rational_projection_injective {a b : auxiliary_index_type (Σ i, n i)} (h : ∀ i, proj_comp_smul_add i a = proj_comp_smul_add i b) : a = b :=
  congrArg flat_bound_of_surjective_tests (funext h)

def sigma_linear_map (U : ∀ i, auxiliary_index_type (n i) →ₗ[ℚ] auxiliary_index_type (n i)) : auxiliary_index_type (Σ i, n i) →ₗ[ℚ] auxiliary_index_type (Σ i, n i) where
  toFun a := flat_bound_of_surjective_tests fun i => U i (proj_comp_smul_add i a)
  map_add' a b := rational_projection_injective fun i => by rw [map_add]; exact (U i ∘ₗ proj_comp_smul_add i).map_add a b
  map_smul' c a := rational_projection_injective fun i => by rw [map_smul]; exact (U i ∘ₗ proj_comp_smul_add i).map_smul c a

noncomputable def period_add_monoid_hom {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    auxiliary_index_type m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => eve_101 Ω (chain_of_injective_reindexing a)) fun a b => by
    rw [← scale_estimate_add]
    congr 1
    ext <;> simp [chain_of_injective_reindexing]

end PlaneCurveParametrizationData
