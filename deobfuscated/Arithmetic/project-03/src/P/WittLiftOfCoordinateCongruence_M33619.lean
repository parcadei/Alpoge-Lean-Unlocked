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
    (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ is_unit_of_specialized_block_matrix v U :=
  Finset.le_sup (f := fun i => (U i).homogeneous_gradient_estimate fun j => v j i) (Finset.mem_univ i)

theorem witt_lift_of_coordinate_congruence {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ B) : is_unit_of_specialized_block_matrix v U ≤ B := Finset.sup_le fun i _ => h i

theorem matrix_subspace_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : is_unit_of_specialized_block_matrix v U ≤ is_unit_of_specialized_block_matrix v V :=
  witt_lift_of_coordinate_congruence fun i => (gradient_estimate_mono _ (h i)).trans (gradient_estimate_le_matrix_bound v V i)

theorem block_specialization_sup (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ is_unit_of_specialized_block_matrix v' fun i => U (.inr i) := by
  refine le_antisymm (witt_lift_of_coordinate_congruence ?_) (sup_le (witt_lift_of_coordinate_congruence fun i => ?_) (witt_lift_of_coordinate_congruence fun i => ?_))
  · rintro (i | i)
    · exact (gradient_estimate_le_matrix_bound v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (gradient_estimate_le_matrix_bound v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact gradient_estimate_le_matrix_bound (Matrix.fromCols v v') U (.inl i)
  · exact gradient_estimate_le_matrix_bound (Matrix.fromCols v v') U (.inr i)

theorem gradient_le_pow (v : ρ → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ρ := by
  have h := map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit_1] at h

theorem mem_integer_span_identity_of_bounded [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) U ≤ (U j).exi_108 (reindex_matrix R fun _ => j) := witt_lift_of_coordinate_congruence fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_scalar_family_iff.1 hy
      rw [mem_reindex_comap_iff]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact mem_reindex_comap_iff.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => gradient_estimate_le_matrix_bound 1 U i (mem_scalar_family_iff.2 ⟨x i, h i, rfl⟩)

theorem identity_block_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = is_unit_of_specialized_block_matrix 1 fun j => V ⊓ U j :=
  ext_apply_of_mem fun x => by
    simp only [mem_inf_iff_1, mem_integer_span_identity_of_bounded, aeval_mem_submodule_pow]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem row_condition_of_integer_matrix_condition [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : integer_matrix_condition_4 v) : matrix_row_condition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem relative_join_le_add (A A' B : M.toint_102.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.relative_measure_submodular A A' B)

theorem submodule_gradient_estimate (v : Matrix ρ κ R) (U : κ → M.toint_102.Sub Unit) (B : M.toint_102.Sub ρ) :
    M.rel (is_unit_of_specialized_block_matrix v U) B ≤ ∑ i, M.rel ((U i).homogeneous_gradient_estimate fun j => v j i) B := by
  classical
  unfold is_unit_of_specialized_block_matrix
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.ree_100 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (relative_join_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_rel_eq_rel_of_monotone {A : ℕ → M.toint_102.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_self]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ρ : Type} [Fintype ρ]

theorem coordinate_sum_eq_identity_block [DecidableEq ρ] (U : ρ → M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U := by
  have e : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = ⨅ j, (U j).exi_108 (reindex_matrix K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => mem_integer_span_identity_of_bounded.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact mem_reindex_comap_iff.1 (iInf_le (fun j => (U j).exi_108 (reindex_matrix K fun _ : Unit => j)) j hx)
  · exact mem_reindex_comap_iff.2 (mem_integer_span_identity_of_bounded.1 hx j)

theorem rank_increment_bound {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    Fin_101.eta_100 (B ⊔ C) - Fin_101.eta_100 B ≤ Fin_101.eta_100 (A ⊔ C) - Fin_101.eta_100 A := by
  have h₁ := Con_101.rel_antitone_right_1 C h
  rwa [Con_101.rel_eq_val_sup_sub, Con_101.rel_eq_val_sup_sub, sup_comm C, sup_comm C] at h₁

theorem relative_rank_eq_rank_sub (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.homogeneous_gradient_estimate v ≤ B) :
    Fin_101.eta_100 (B ⊔ U'.homogeneous_gradient_estimate v) - Fin_101.eta_100 B ≤ Fin_101.eta_100 U' - Fin_101.eta_100 U := by
  refine (rank_increment_bound hB _).trans ?_
  rw [sup_eq_right.2 (gradient_estimate_mono v h), ← Fin_101.relative_rank_eq_sub (gradient_estimate_mono v h), ← Fin_101.relative_rank_eq_sub h]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (M.toRelativeSubmoduleMeasure.rel_map_le _ _ _)

theorem rank_of_coordinate_family [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ K) U) = ∑ j, Fin_101.eta_100 (U j) := by
  unfold is_unit_of_specialized_block_matrix
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [Fin_101.bottom_weight_eq_zero]
  | insert i s hi ih =>
    have hcol : Fin_101.eta_100 (M := M) ((U i).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j i) = Fin_101.eta_100 (U i) := by
      have hs : reindex_matrix K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [row_selection_mul]
      have := Fin_101.weight_eq_map_add_inf_ker (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [map_bot_of_left_inverse hs, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero] at this
      exact this.symm
    have exists_det_difference_representation : (s.sup fun k => (U k).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).exi_108 (reindex_matrix K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := mem_scalar_family_iff.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine mem_reindex_comap_iff.2 (Sub.mem_bot_of_empty_variables.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := mem_scalar_family_iff.1 hy.1
      have h₀ := congrFun (Sub.mem_bot_of_empty_variables.1 (mem_reindex_comap_iff.1 (exists_det_difference_representation hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.mem_bot_of_empty_variables.2 ?_
      funext
      simp [h₀]
    have orbit_height := Fin_101.weight_sup_add_weight_inf (M := M) ((U i).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).homogeneous_gradient_estimate fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, Fin_101.bottom_weight_eq_zero, add_zero, hcol, ih] at orbit_height
    rw [Finset.sup_insert, Finset.sum_insert hi, orbit_height]
end Fin_101

end ThetaMeasureMatrices
end Ari_102
