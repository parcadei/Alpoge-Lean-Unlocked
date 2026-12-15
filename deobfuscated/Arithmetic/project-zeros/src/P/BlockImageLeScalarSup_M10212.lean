module
public import P.ScalarSubobjectTransform_M21319
public import P.DomainMul_M02695
public import P.LieRepresentationOfAdjointGeneration_M35296

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem block_image_le_scalar_sup (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    block_matrix_image T ω t (scalar_subobject_transform T ω c (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D))) ≤
      scalar_subobject_transform T ω c (T.o.pow (κ' × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ' × D)) := by
  classical
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_mem_36 : T.o.pow (κ' × D) ∈ T.C (κ' × D) := Closed_1.origin_mem_unit_cone_1
  have hmo : (T.o.pow (κ × D)).map (derivation_frame_base_change ω t) ≤ T.o.pow (κ' × D) := valuation_descent.map_le_pow_of_le_pow _ le_rfl
  simp only [scalar_subobject_transform, block_matrix_image]
  rw [int_102.Sub.subspace_correspondence_map_sup]
  refine sup_le_sup ?_ ?_
  · have e : derivation_frame_base_change ω t * derivation_frame_base_change ω (c • (1 : Matrix κ κ O)) = derivation_frame_base_change ω (c • (1 : Matrix κ' κ' O)) * derivation_frame_base_change ω t := by
      rw [← domain_mul, ← domain_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [int_102.Sub.ring_map_comp_compatible, e, ← int_102.Sub.ring_map_comp_compatible]
    exact int_102.Sub.map_monomial_1 _ hmo
  · rw [← Closed_1.map_end_pow_apply _ _ h_loc_4813]
    exact (Closed_1.transform_le_transform_iff _ (T.matrix_mem_1 _ _ h_loc_4813) h_mem_36).2 hmo

theorem block_image_compatible_le {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) (t : Matrix κ' κ O) :
    block_matrix_image T ω t (u κ) ≤ u κ' := by
  have h_mem_1737 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed_1.le_of_forall_le_sup (T.matrix_mem_1 _ _ h_mem_1737) (hu κ').1 fun n => ?_
  simp only [Closed_1.exists_group_factorization]
  rw [(hu κ').2 n]
  calc block_matrix_image T ω t (u κ) ≤ block_matrix_image T ω t (u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D))) :=
        int_102.Sub.map_monomial_1 _ le_sup_left
    _ = block_matrix_image T ω t (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := block_image_le_scalar_sup T ω t (ε n) n

theorem admissible_action_fixes_family {P : Nat.Primes} (hT : T.matrix_measure_condition P) {ε : ℕ → O} (hε : adic_sequence_condition P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : subobject_family_compatible T ω ε u) {Γ : Type} [Group Γ]
    (a : T.AdmissibleSubobjectAction Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have h_loc_4813 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed_1.origin_mem_unit_cone_1
  have h_mem_1737 : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_mem_1455 : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ h_mem_1737
  have h_mem_156 : ∀ n : ℕ, T.exists_group_factorization n (a.app g (u κ)) = T.exists_group_factorization n (u κ) := by
    intro n
    have h_lt_457 : T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.iterate_mem_ratio_closure _ _ h_loc_4813
    have hsC : scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_1 _ _ h_loc_4813
    simp only [Closed_1.exists_group_factorization]
    calc a.app g (u κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D))) := by
          rw [a.sup g _ h_mem_1737 _ h_lt_457, a.scaled_power_eq_sup]
      _ = a.app g (scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = scalar_subobject_transform T ω (ε n) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ h_lt_457, a.scaled_power_eq_sup]
          congr 1
          simp only [scalar_subobject_transform, block_matrix_image]
          rw [a.map g _ _ h_loc_4813, a.o g]
      _ = u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (Closed_1.le_of_forall_le_sup h_mem_1455 h_mem_1737 fun n => (h_mem_156 n).symm ▸ le_sup_left)
    (Closed_1.le_of_forall_le_sup h_mem_1737 h_mem_1455 fun n => (h_mem_156 n) ▸ le_sup_left)

end com_125.Field
