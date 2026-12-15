module

public import P.RelTriangle_M51352
public import P.IsAlgebraicOfMemAdjoin_M49428

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102.MatrixSubspaces_1
universe u
open int_102 int_102.Sub

section CompleteStrictRank
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul :
    M.rel (⊤ : M.toint_102.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toint_102.Sub Unit) ⊥ := by
  simpa using rel_pow_eq_card_mul M.toRelativeSubmoduleMeasure ι (⊤ : M.toint_102.Sub Unit) ⊥

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toint_102.Sub ι) ⊥ ≠ ∞ :=
  rel_top_bot_eq_card_mul (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top_of_generic_fiberwise (A B : M.toint_102.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (integral_criterion_of_unit_scaling M.toRelativeSubmoduleMeasure le_top bot_le)

theorem i_sup_rel_ne_top (A B : ℕ → M.toint_102.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => integral_criterion_of_unit_scaling M.toRelativeSubmoduleMeasure le_top bot_le)

abbrev sum_nat_abs_coeff_le (A : M.toint_102.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem size_eq_relative_add_inf (A B : M.toint_102.Sub ι) : sum_nat_abs_coeff_le A = (M.rel A B).toReal + sum_nat_abs_coeff_le (A ⊓ B) := by
  unfold sum_nat_abs_coeff_le
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_inf_right,
    ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _)]

theorem size_eq_relative_add_of_le {A B : M.toint_102.Sub ι} (h : B ≤ A) : sum_nat_abs_coeff_le A = (M.rel A B).toReal + sum_nat_abs_coeff_le B := by
  rw [size_eq_relative_add_inf A B, inf_eq_right.2 h]

theorem rank_sup_add_rank_inf (A B : M.toint_102.Sub ι) : sum_nat_abs_coeff_le (A ⊔ B) + sum_nat_abs_coeff_le (A ⊓ B) = sum_nat_abs_coeff_le A + sum_nat_abs_coeff_le B := by
  rw [size_eq_relative_add_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right_1 M.toRelativeSubmoduleMeasure A B, size_eq_relative_add_inf A B]
  ring

theorem rank_strict_mono : StrictMono (sum_nat_abs_coeff_le : M.toint_102.Sub ι → ℝ) := fun A B hAB => by
  rw [size_eq_relative_add_of_le hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (rel_ne_top_of_generic_fiberwise B A)]

theorem exists_upper_bound_rank_tendsto (A : ℕ → M.toint_102.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => sum_nat_abs_coeff_le (A n)) atTop (𝓝 (sum_nat_abs_coeff_le B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (i_sup_rel_ne_top A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (size_eq_relative_add_of_le (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem exists_lower_bound_rank_tendsto (A : ℕ → M.toint_102.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => sum_nat_abs_coeff_le (A n)) atTop (𝓝 (sum_nat_abs_coeff_le B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (i_sup_rel_ne_top (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => size_eq_relative_add_of_le (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def continuous_subobject_valuation : Con_101 (M.toint_102.Sub ι) where
  val := sum_nat_abs_coeff_le
  sym_101 := rank_sup_add_rank_inf
  strict := rank_strict_mono
  up A h _ := exists_upper_bound_rank_tendsto A h
  down A h _ := exists_lower_bound_rank_tendsto A h

theorem exists_lub_mem_of_bounded (s : Set (M.toint_102.Sub ι)) : ∃ B, IsLUB s B :=
  @Con_101.exists_is_lub _ _ (continuous_subobject_valuation (M := M) (ι := ι)) _ s

theorem exists_glb_with_val_of_directed (s : Set (M.toint_102.Sub ι)) : ∃ B, IsGLB s B :=
  @Con_101.exists_glb_of_bounded_order _ _ (continuous_subobject_valuation (M := M) (ι := ι)) _ s

theorem rank_eq_image_add_kernel {A K : M.toint_102.Sub ι} {A' : M.toint_102.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    sum_nat_abs_coeff_le A = sum_nat_abs_coeff_le A' + sum_nat_abs_coeff_le (A ⊓ K) := by
  simpa only [sum_nat_abs_coeff_le, h] using size_eq_relative_add_inf A K
end CompleteStrictRank

theorem isup_column_images_eq_product_map {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.homogeneous_gradient_estimate (fun k => t k i) (U i)).1 =
      ((Sub.wei_100 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.mem_scalar_family_iff.1 hx
    refine Sub.variable_pow_eq_sum_iff_map.2 ⟨fun p => if p.2 = i then w else 0, Sub.mem_weighted_product_iff.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [binary_map_apply_eq_sum, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.variable_pow_eq_sum_iff_map.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.mem_scalar_family_iff.2 ⟨x ((), i), Sub.mem_weighted_product_iff.1 hx i, rfl⟩) using 1
    ext k
    simp [binary_map_apply_eq_sum, Fintype.sum_prod_type]

section h_arg_2434
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : BoundedLatticeHom L L')
  (wed_100 : ∀ a, val (f a) = val a)
include wed_100

theorem map_indexed_sup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (Con_101.eq_of_le_of_val_ge (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [wed_100]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_sup_approx_val a hε
  have := Con_101.val_mono ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [wed_100 (s.sup a)]

theorem map_indexed_inf {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine Con_101.eq_of_le_of_val_ge (OrderHomClass.mono f).map_iInf_le ?_
  rw [wed_100]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_inf_val_lt a hε
  have := Con_101.val_mono ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [wed_100 (s.inf a)]
end h_arg_2434

end Ari_102.MatrixSubspaces_1
