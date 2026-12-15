module
public import P.Core_M91773
public import P.DifferentiableAtJacobianDet_M89238
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102.MeasuredSubspaces
open int_102 int_102.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem gradient_estimate_le_matrix_bound (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).homogeneous_gradient_estimate (fun j => v j i) ≤ is_unit_of_specialized_block_matrix v U :=
  Finset.le_sup (f := fun i => (U i).homogeneous_gradient_estimate fun j => v j i) (Finset.mem_univ i)

theorem matrix_subspace_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : is_unit_of_specialized_block_matrix v U ≤ is_unit_of_specialized_block_matrix v V :=
  Finset.sup_mono_fun fun i _ => int_102.Sub.gradient_estimate_mono _ (h i)

theorem gradient_le_pow (v : ρ → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ρ := by
  refine int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
  exact int_102.Sub.aeval_mem_submodule_pow.2 fun i => U.1.smul_mem (v i) hw

theorem block_submodule_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    is_unit_of_specialized_block_matrix v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (gradient_le_pow _ _).trans (int_102.Sub.span_insert_one_pow_mono (h i))

theorem block_from_cols_one [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : is_unit_of_specialized_block_matrix (Matrix.fromCols v 1) U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) fun _ => V := by
    refine int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => int_102.Sub.le_iff_pointwise.1 (gradient_estimate_le_matrix_bound (1 : Matrix ρ ρ R) (fun _ => V) j)
      (int_102.Sub.mem_scalar_family_iff.2 ⟨x j, int_102.Sub.aeval_mem_submodule_pow.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using gradient_estimate_le_matrix_bound v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact gradient_le_pow _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using gradient_estimate_le_matrix_bound (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using gradient_estimate_le_matrix_bound (Matrix.fromCols v 1) U (.inr j)
end PP

theorem submodule_gradient_estimate {R : Type} [CommRing R] (M : RelativeSubmoduleMeasure.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toint_102.Sub Unit) {V : κ → M.toint_102.Sub Unit} {B : M.toint_102.Sub ρ}
    (h : ∀ i, (V i).homogeneous_gradient_estimate (fun j => v j i) ≤ B) : M.rel (is_unit_of_specialized_block_matrix v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).homogeneous_gradient_estimate fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.ree_100 bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.relative_measure_submodular _ _ _).trans (add_le_add ?_ ih))
    exact (M.rel_antitone_right_1 _ (h a)).trans (M.rel_map_le _ _ _)

theorem multiplier_of_pointwise_le {R : Type} [CommRing R] {M : Fin_101.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v U) - Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v V) ≤ ∑ i, (Fin_101.eta_100 (U i) - Fin_101.eta_100 (V i)) := by
  have key := submodule_gradient_estimate M.toRelativeSubmoduleMeasure v U (V := V) (B := is_unit_of_specialized_block_matrix v V) fun i => gradient_estimate_le_matrix_bound v V i
  rw [← Fin_101.relative_rank_eq_sub (matrix_subspace_mono v h), ← Finset.sum_congr rfl fun i _ => Fin_101.relative_rank_eq_sub (h i),
    ← ENNReal.toReal_sum fun i _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _) key

section Closed
variable {T : Closed_1} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem relative_measure_ne_top (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed_1.transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ρ))).2 (T.toRelativeSubmoduleMeasure.rel_monotone_left ho _)

theorem scale_transform_mono (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.exists_monic_annihilator_of_commute S φ ≤ T.exists_monic_annihilator_of_commute S' φ :=
  ENNReal.toReal_mono (relative_measure_ne_top ho φ) (T.toRelativeSubmoduleMeasure.rel_monotone_left le _)

theorem lattice_rank_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.exi_111 (T.exists_nsmul_mem_lattice_span S) ≤ T.exi_111 (T.exists_nsmul_mem_lattice_span S') := by
  obtain ⟨hp, hle, -⟩ := Closed_1.principal_part_basis_limit hS' ho
  exact scale_transform_mono hp.2.1 (Closed_1.saturation_le_prime hS hp (le.trans hle)) 1

theorem rank_lattice_power_eq_card : T.exi_111 (T.exists_nsmul_mem_lattice_span (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed_1.saturation_le_prime Closed_1.origin_mem_unit_cone_1 Closed_1.principal_part_basis_pow.1 le_rfl) (Closed_1.principal_part_basis_limit Closed_1.origin_mem_unit_cone_1 le_rfl).2.1]
  exact Closed_1.principal_part_basis_pow.2

theorem monotone_on_annihilator_ratio (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.exists_monic_annihilator_of_commute S φ / φ) (Set.Ioi 0) := by
  have h0 : T.exists_monic_annihilator_of_commute S 0 = 0 := by
    rw [Closed_1.exists_monic_annihilator_of_commute, Closed_1.zero_stage_eq_self Closed_1.origin_mem_unit_cone_1, T.ree_100 ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (Closed_1.convex_on_rank_profile hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem minor_difference_le_sum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.PrincipalPartBasis (U i)) (hV : ∀ i, T.PrincipalPartBasis (V i))
    (h : ∀ i, V i ≤ U i) :
    T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v U)) - T.exi_111 (T.exists_nsmul_mem_lattice_span (is_unit_of_specialized_block_matrix v V)) ≤ ∑ i, (T.exi_111 (U i) - T.exi_111 (V i)) := by
  have h_loc_24371 : T.o.pow Unit = T.o := Closed_1.pow_unit_1 _
  have h_loc_4813 : T.o ∈ T.C Unit := by simpa [h_loc_24371] using Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.PrincipalPartBasis (W i)) → is_unit_of_specialized_block_matrix v W ∈ T.C ρ ∧ is_unit_of_specialized_block_matrix v W ≤ T.o.pow ρ :=
    fun W hW => ⟨Closed_1.block_subobject_mem v fun i => (hW i).1, block_submodule_le_pow v fun i => (hW i).2.1.trans h_loc_24371.le⟩
  have d (i) : 0 ≤ T.exi_111 (U i) - T.exi_111 (V i) := sub_nonneg.2 (scale_transform_mono (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.exists_monic_annihilator_of_commute (is_unit_of_specialized_block_matrix v U) φ ≤ φ * ∑ i, (T.exi_111 (U i) - T.exi_111 (V i)) + T.exists_monic_annihilator_of_commute (is_unit_of_specialized_block_matrix v V) φ := by
    have hcol (i) : (T.exists_group_factorization φ (V i)).homogeneous_gradient_estimate (fun j => v j i) ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ρ) ⊔ is_unit_of_specialized_block_matrix v V := by
      rw [Closed_1.exists_group_factorization, int_102.Sub.homogeneous_gradient_estimate, int_102.Sub.subspace_correspondence_map_sup, sup_comm]
      exact sup_le_sup ((gradient_le_pow _ _).trans_eq (by rw [h_loc_24371, Closed_1.transform_pow φ h_loc_4813])) (gradient_estimate_le_matrix_bound v V i)
    have hi (i) : T.rel (U i) (T.exists_group_factorization φ (V i)) ≤ ENNReal.ofReal (φ * (T.exi_111 (U i) - T.exi_111 (V i))) := by
      have := (hU i).principal_basis_estimate (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have exi_200 := (T.toRelativeSubmoduleMeasure.rel_triangle_1 _ _ _).trans (add_le_add ((submodule_gradient_estimate T.toRelativeSubmoduleMeasure v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.toRelativeSubmoduleMeasure.rel_sup_left_of_le le_rfl (is_unit_of_specialized_block_matrix v V)).le)
    have fin := relative_measure_ne_top (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) exi_200).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (Closed_1.principal_part_basis_limit (mem U hU).1 (mem U hU).2).2.2
    ((Closed_1.principal_part_basis_limit (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.exi_111 (U i) - T.exi_111 (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end Ari_102.MeasuredSubspaces
