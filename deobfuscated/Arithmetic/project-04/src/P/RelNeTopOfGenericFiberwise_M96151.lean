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

theorem rel_top_bot_eq_card_mul : M.rel (⊤ : M.toint_102.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toint_102.Sub Unit) ⊥ := by
  rw [← rel_pow_eq_card_mul, mul_pow_factorization, bot_pow_1]

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toint_102.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_top_bot_eq_card_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top_of_generic_fiberwise (A B : M.toint_102.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (integral_criterion_of_unit_scaling _ le_top bot_le)

theorem i_sup_rel_ne_top (A B : ℕ → M.toint_102.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => integral_criterion_of_unit_scaling _ le_top bot_le)

abbrev sum_nat_abs_coeff_le (A : M.toint_102.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem size_eq_relative_add_inf (A B : M.toint_102.Sub ι) : sum_nat_abs_coeff_le A = (M.rel A B).toReal + sum_nat_abs_coeff_le (A ⊓ B) := by
  rw [sum_nat_abs_coeff_le, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf_right,
    ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _)]

theorem size_eq_relative_add_of_le {A B : M.toint_102.Sub ι} (h : B ≤ A) : sum_nat_abs_coeff_le A = (M.rel A B).toReal + sum_nat_abs_coeff_le B := by
  rw [size_eq_relative_add_inf A B, inf_eq_right.2 h]

theorem rank_sup_add_rank_inf (A B : M.toint_102.Sub ι) : sum_nat_abs_coeff_le (A ⊔ B) + sum_nat_abs_coeff_le (A ⊓ B) = sum_nat_abs_coeff_le A + sum_nat_abs_coeff_le B := by
  rw [size_eq_relative_add_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_right_1, size_eq_relative_add_inf A B, add_right_comm]

theorem rank_strict_mono : StrictMono (sum_nat_abs_coeff_le : M.toint_102.Sub ι → ℝ) := fun A B h => by
  rw [size_eq_relative_add_of_le h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_ne_top_of_generic_fiberwise _ _)

theorem exists_upper_bound_rank_tendsto (A : ℕ → M.toint_102.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => sum_nat_abs_coeff_le (A n)) atTop (𝓝 (sum_nat_abs_coeff_le B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (i_sup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (sum_nat_abs_coeff_le B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (size_eq_relative_add_of_le (M.strict (hB n)))

theorem exists_lower_bound_rank_tendsto (A : ℕ → M.toint_102.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => sum_nat_abs_coeff_le (A n)) atTop (𝓝 (sum_nat_abs_coeff_le B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (i_sup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (sum_nat_abs_coeff_le B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (size_eq_relative_add_of_le (M.strict (hB n))).symm

@[reducible] def continuous_subobject_valuation : Con_101 (M.toint_102.Sub ι) where
  val := sum_nat_abs_coeff_le
  sym_101 := rank_sup_add_rank_inf
  strict := rank_strict_mono
  up A h _ := exists_upper_bound_rank_tendsto A h
  down A h _ := exists_lower_bound_rank_tendsto A h

theorem exists_lub_mem_of_bounded (s : Set (M.toint_102.Sub ι)) : ∃ B, IsLUB s B :=
  letI := continuous_subobject_valuation (M := M) (ι := ι)
  Con_101.exists_is_lub s

theorem exists_glb_with_val_of_directed (s : Set (M.toint_102.Sub ι)) : ∃ B, IsGLB s B :=
  letI := continuous_subobject_valuation (M := M) (ι := ι)
  Con_101.exists_glb_of_bounded_order s

theorem rank_eq_image_add_kernel {A K : M.toint_102.Sub ι} {A' : M.toint_102.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    sum_nat_abs_coeff_le A = sum_nat_abs_coeff_le A' + sum_nat_abs_coeff_le (A ⊓ K) := by rw [size_eq_relative_add_inf A K, ← h]
end CompleteStrictRank

theorem isup_column_images_eq_product_map {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.homogeneous_gradient_estimate (fun k => t k i) (U i)).1 =
      ((Sub.wei_100 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_scalar_family_iff.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_weighted_product_iff.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [binary_map_apply_eq_sum, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : arithmeticAction_1 M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [binary_map_apply_eq_sum, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_scalar_family_iff.2 ⟨_, mem_weighted_product_iff.1 hx i, rfl⟩)

section h_arg_2434
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : BoundedLatticeHom L L') (wed_100 : ∀ a, val (f a) = val a)
include wed_100

theorem map_indexed_sup {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (Con_101.eq_of_le_of_val_ge (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_sup_approx_val (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← wed_100 (s.sup _), map_finset_sup] at hs
  rw [wed_100]
  exact hs.le.trans (add_le_add (Con_101.val_mono (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem map_indexed_inf {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine Con_101.eq_of_le_of_val_ge (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_inf_val_lt (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← wed_100 (s.inf _), map_finset_inf] at hs
  rw [wed_100]
  exact (Con_101.val_mono (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end h_arg_2434

end Ari_102.MatrixSubspaces_1
