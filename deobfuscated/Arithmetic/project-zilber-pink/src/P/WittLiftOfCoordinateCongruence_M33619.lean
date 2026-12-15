module

public import P.Core_M09732
public import P.Core_M98024
public import P.BasePowMono_M19577

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ThetaMeasureMatrices
universe u
open int_102 int_102.Sub

section PP
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem gradient_estimate_le_matrix_bound (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ is_unit_of_specialized_block_matrix v U := by
  exact Finset.le_sup (f := fun i => (U i).homogeneous_gradient_estimate fun j => v j i) (Finset.mem_univ i)
theorem witt_lift_of_coordinate_congruence {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ B) : is_unit_of_specialized_block_matrix v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem matrix_subspace_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    is_unit_of_specialized_block_matrix v U ≤ is_unit_of_specialized_block_matrix v V := by
  exact witt_lift_of_coordinate_congruence fun i => (gradient_estimate_mono _ (h i)).trans (gradient_estimate_le_matrix_bound v V i)
theorem block_specialization_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ is_unit_of_specialized_block_matrix v' fun i => U (.inr i) := by
  refine le_antisymm (witt_lift_of_coordinate_congruence ?_)
    (sup_le (witt_lift_of_coordinate_congruence fun i => gradient_estimate_le_matrix_bound (Matrix.fromCols v v') U (.inl i))
      (witt_lift_of_coordinate_congruence fun i => gradient_estimate_le_matrix_bound (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (gradient_estimate_le_matrix_bound v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (gradient_estimate_le_matrix_bound v' (fun i => U (.inr i)) i)
theorem gradient_le_pow (v : ρ → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
  exact int_102.Sub.aeval_mem_submodule_pow.2 fun i => U.1.smul_mem (v i) hw
theorem mem_integer_span_identity_of_bounded [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [int_102.Sub.block_subspace_eq_map_product]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert int_102.Sub.mem_weighted_product_iff.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, int_102.Sub.mem_weighted_product_iff.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem identity_block_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = is_unit_of_specialized_block_matrix 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, mem_integer_span_identity_of_bounded, int_102.Sub.aeval_mem_submodule_pow]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem row_condition_of_integer_matrix_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : integer_matrix_condition_4 v) : matrix_row_condition v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem relative_join_le_add (A A' B : M.toint_102.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.rel_triangle_1 _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.rel_finset_sup_le_integral A B A') (by simpa [sup_comm] using M.rel_finset_sup_le_integral A' B B)
theorem submodule_gradient_estimate (v : Matrix ρ κ R) (U : κ → M.toint_102.Sub Unit) (B : M.toint_102.Sub ρ) :
    M.rel (is_unit_of_specialized_block_matrix v U) B ≤ ∑ i, M.rel ((U i).homogeneous_gradient_estimate fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).homogeneous_gradient_estimate fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).homogeneous_gradient_estimate fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.ree_100 (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (relative_join_le_add M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_rel_eq_rel_of_monotone {A : ℕ → M.toint_102.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.ree_100 le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ρ : Type} [Fintype ρ]

theorem coordinate_sum_eq_identity_block [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => mem_integer_span_identity_of_bounded.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := int_102.Sub.mem_matrix_preimage_iff.1 ((iInf_le _ j : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine int_102.Sub.mem_matrix_preimage_iff.2 ?_
    convert (mem_integer_span_identity_of_bounded.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem rank_increment_bound {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    Fin_101.eta_100 (B ⊔ C) - Fin_101.eta_100 B ≤ Fin_101.eta_100 (A ⊔ C) - Fin_101.eta_100 A := by
  have h1 := Fin_101.weight_sup_add_weight_inf B C
  have h2 := Fin_101.weight_sup_add_weight_inf A C
  have h3 := Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_right C h)
  linarith
theorem relative_rank_eq_rank_sub (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.homogeneous_gradient_estimate v ≤ B) :
    Fin_101.eta_100 (B ⊔ U'.homogeneous_gradient_estimate v) - Fin_101.eta_100 B ≤ Fin_101.eta_100 U' - Fin_101.eta_100 U := by
  have h1 := rank_increment_bound hB (U'.homogeneous_gradient_estimate v)
  rw [sup_eq_right.2 (gradient_estimate_mono v h)] at h1
  have h2 : Fin_101.eta_100 U = Fin_101.eta_100 (U.homogeneous_gradient_estimate v) +
      Fin_101.eta_100 (U ⊓ int_102.Sub.exi_108 (Matrix.of fun i (_ : Unit) => v i) ⊥) := Fin_101.weight_eq_map_add_inf_ker _ U
  have h3 : Fin_101.eta_100 U' = Fin_101.eta_100 (U'.homogeneous_gradient_estimate v) +
      Fin_101.eta_100 (U' ⊓ int_102.Sub.exi_108 (Matrix.of fun i (_ : Unit) => v i) ⊥) := Fin_101.weight_eq_map_add_inf_ker _ U'
  have h4 := Fin_101.subspace_measure_strict_mono.monotone
    (inf_le_inf_right (int_102.Sub.exi_108 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem rank_of_coordinate_family [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U) = ∑ j, Fin_101.eta_100 (U j) := by
  have e : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U =
      (int_102.Sub.wei_100 U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    int_102.Sub.block_subspace_eq_map_product 1 U
  have hp : (is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = int_102.Sub.wei_100 U := by
    rw [e]
    refine (int_102.Sub.ring_map_comp_compatible _ _ _).trans ?_
    convert int_102.Sub.map_one_1 (int_102.Sub.wei_100 U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← Fin_101.product_dimension_eq_sum U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact Fin_101.map_size_le _ _
  · rw [← hp]
    exact Fin_101.map_size_le _ _
end Fin_101

end ThetaMeasureMatrices
end Ari_102
