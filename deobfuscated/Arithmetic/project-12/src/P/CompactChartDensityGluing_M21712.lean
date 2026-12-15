module

public import P.Core_M91773
import P.ContDiffAtComplexLinearApply_M52100
import P.RelToRealEqSub_M97063

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace Closed_1

structure AdmissibleSubobjectAction (T : Closed_1) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  subspace_correspondence_inf_matrix : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.exi_108 t) = app g S ⊓ (app g B).exi_108 t
  sum_index_submodule : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.sum_index_submodule B) = (app g S).sum_index_submodule (app g B)
  exists_uniform_valuation_bound_of_is_algebraic : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.exists_uniform_valuation_bound_of_is_algebraic t S) = T.exists_uniform_valuation_bound_of_is_algebraic t (app g S)

namespace AdmissibleSubobjectAction
variable {T : Closed_1} {Γ : Type} [Group Γ] (a : T.AdmissibleSubobjectAction Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem inv_mul_vec_mul_vec_and_converse (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem action_inv_cancel (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem valuation_le_iff_inv_mul_mem_comap (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.ree_100 h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.ree_100 h))⟩
theorem log_quadratic_bound (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [int_102.Sub.comap_valuation_eq_one_iff_3] using a.subspace_correspondence_inf_matrix g 1 S hS S' hS'
theorem box_parametrization_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [int_102.Sub.map_zero_matrix] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_action_eq (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ origin_mem_unit_cone_1 S hS, a.o]
theorem relative_measure_action_base (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ origin_mem_unit_cone_1, a.o]
theorem mem_of_finite_left_step (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.matrix_card_le ι hS
  rw [mem_iff_relative_measure_ne_top (a.mem g S hC), a.rel_action_eq g hC]
  exact (T.fin S hS).2
theorem compact_chart_density_gluing (g : Γ) (hS : S ∈ T.L ι) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a.app g S) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S := by
  rw [CommensurableSublatticeFamily.compact_chart_density_gluing, CommensurableSublatticeFamily.compact_chart_density_gluing, a.rel_action_eq g (T.matrix_card_le ι hS), a.relative_measure_action_base g (T.matrix_card_le ι hS)]
theorem scaled_power_eq_sup (g : Γ) (t : ℝ) : a.app g (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) := by rw [a.exists_uniform_valuation_bound_of_is_algebraic g t _ origin_mem_unit_cone_1, a.o]
theorem integral_factor_of_commuting_transform (g : Γ) (h : T.PrincipalPartBasis S) : T.PrincipalPartBasis (a.app g S) ∧ T.exi_111 (a.app g S) = T.exi_111 S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.valuation_le_iff_inv_mul_mem_comap g h.1 origin_mem_unit_cone_1).2 h.2.1
  · rw [← a.scaled_power_eq_sup g t, ← a.log_quadratic_bound g h.1 (T.iterate_mem_ratio_closure t _ origin_mem_unit_cone_1), h.2.2 t ht, a.exists_uniform_valuation_bound_of_is_algebraic g t S h.1]
  · rw [exi_111, exi_111, ← a.rel g S h.1 _ (T.iterate_mem_ratio_closure 1 _ origin_mem_unit_cone_1), a.scaled_power_eq_sup]
private theorem lattice_span_action_le (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.exists_nsmul_mem_lattice_span (a.app g S) ≤ a.app g (T.exists_nsmul_mem_lattice_span S) :=
  let ⟨p, le, _⟩ := principal_part_basis_limit hS ho
  saturation_le_prime (a.mem g S hS) (a.integral_factor_of_commuting_transform g p).1 ((a.valuation_le_iff_inv_mul_mem_comap g hS p.1).2 le)
theorem exists_nsmul_mem_lattice_span (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.exists_nsmul_mem_lattice_span S) = T.exists_nsmul_mem_lattice_span (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.valuation_le_iff_inv_mul_mem_comap g hS origin_mem_unit_cone_1).2 ho
  have mem := (principal_part_basis_limit (a.mem g S hS) ho').1.1
  have back := a.lattice_span_action_le g⁻¹ (a.mem g S hS) ho'
  rw [a.inv_mul_vec_mul_vec_and_converse g hS, ← a.valuation_le_iff_inv_mul_mem_comap g (principal_part_basis_limit hS ho).1.1 (a.mem _ _ mem), a.action_inv_cancel g mem] at back
  exact le_antisymm back (a.lattice_span_action_le g hS ho)
theorem action_preserves_measure_condition (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.subspace_family_condition s S) :
    T.subspace_family_condition (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.valuation_le_iff_inv_mul_mem_comap g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.action_inv_cancel g hB, a.valuation_le_iff_inv_mul_mem_comap g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.valuation_le_iff_inv_mul_mem_comap g hB' (hs A hA)).1 ?_
  rw [a.action_inv_cancel g hB]
  exact low _ ⟨A, hA, rfl⟩

def has_line_deriv_at_clm_apply (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.mem_of_finite_left_step g A.2⟩
theorem lattice_action_inf (g : Γ) (A B : T.L Unit) : a.has_line_deriv_at_clm_apply g (A ⊓ B) = a.has_line_deriv_at_clm_apply g A ⊓ a.has_line_deriv_at_clm_apply g B :=
  Subtype.ext (a.log_quadratic_bound g (T.matrix_card_le _ A.2) (T.matrix_card_le _ B.2))
theorem val_action_invariant (g : Γ) (A : T.L Unit) : val (a.has_line_deriv_at_clm_apply g A) = val A := a.compact_chart_density_gluing g A.2
theorem lattice_action_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.has_line_deriv_at_clm_apply g (ShiftedValuedLattice.shift s A) = ShiftedValuedLattice.shift s (a.has_line_deriv_at_clm_apply g A) := by
  have e : ∀ B : T.L Unit, (ShiftedValuedLattice.shift s B).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-s) B.1 := fun B => by rw [T.matrix_family_identity, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.exists_uniform_valuation_bound_of_is_algebraic g _ _ (T.matrix_card_le _ A.2)).trans (e (a.has_line_deriv_at_clm_apply g A)).symm))
theorem lattice_action_base (g : Γ) : a.has_line_deriv_at_clm_apply g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)
theorem action_shift_le (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.has_line_deriv_at_clm_apply g n.pt ≤ ShiftedValuedLattice.shift s (a.has_line_deriv_at_clm_apply g n.pt) :=
  (ProjectiveKobayashiChain.map_kobayashi_chain _ (a.lattice_action_inf g) (a.val_action_invariant g) (a.lattice_action_shift g) (a.lattice_action_base g) n).chain s hs
theorem continuous_relative_shift_right (g : Γ) (n : T.X) : IntegrableOn
    (fun r => Con_101.rel (a.has_line_deriv_at_clm_apply g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) :=
  (ProjectiveKobayashiChain.map_kobayashi_chain _ (a.lattice_action_inf g) (a.val_action_invariant g) (a.lattice_action_shift g) (a.lattice_action_base g) n).integrable_point_shift_base
theorem continuous_relative_shift_left (g : Γ) (n : T.X) : IntegrableOn
    (fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.has_line_deriv_at_clm_apply g n.pt))) (Set.Ioi 0) :=
  (ProjectiveKobayashiChain.map_kobayashi_chain _ (a.lattice_action_inf g) (a.val_action_invariant g) (a.lattice_action_shift g) (a.lattice_action_base g) n).integrable_base_shift_point
def ordered_iso_apply_mem (g : Γ) (n : T.X) : T.X := ⟨a.has_line_deriv_at_clm_apply g n.pt, a.action_shift_le g n, a.continuous_relative_shift_right g n, a.continuous_relative_shift_left g n⟩
theorem ordered_action_one (n : T.X) : a.ordered_iso_apply_mem 1 n = n := ProjectiveKobayashiChain.ext (Subtype.ext (a.one _ (T.matrix_card_le _ n.pt.2)))
theorem action_mul_apply_2 (g h : Γ) (n : T.X) : a.ordered_iso_apply_mem (g * h) n = a.ordered_iso_apply_mem g (a.ordered_iso_apply_mem h n) :=
  ProjectiveKobayashiChain.ext (Subtype.ext (a.mul g h _ (T.matrix_card_le _ n.pt.2)))
theorem isometry_action (g : Γ) : Isometry (a.ordered_iso_apply_mem g) :=
  ProjectiveKobayashiChain.isometry_of_integral_identity _ (a.lattice_action_inf g) (a.val_action_invariant g) (a.lattice_action_shift g) (a.lattice_action_base g)
theorem action_fixes_origin (g : Γ) : a.ordered_iso_apply_mem g ProjectiveKobayashiChain.o = ProjectiveKobayashiChain.o := ProjectiveKobayashiChain.ext (a.lattice_action_base g)
def weight_space_action : MulAction Γ T.X where
  smul := a.ordered_iso_apply_mem
  one_smul := a.ordered_action_one
  mul_smul := a.action_mul_apply_2
theorem exists_isometry_action : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.ordered_iso_apply_mem g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.ordered_iso_apply_mem g
      invFun := a.ordered_iso_apply_mem g⁻¹
      left_inv := fun n => by rw [← action_mul_apply_2, inv_mul_cancel, ordered_action_one]
      right_inv := fun n => by rw [← action_mul_apply_2, mul_inv_cancel, ordered_action_one]
      isometry_toFun := a.isometry_action g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.action_mul_apply_2 g h), fun _ _ => rfl⟩
end AdmissibleSubobjectAction

theorem base_preserving_action_on_lattice (T : Closed_1) {A : Type} (U : A → T.Sub Unit) (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (compact_chart_density_gluing : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), matrix_row_condition v →
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (ψ g (α i))) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.exists_uniform_valuation_bound_of_is_algebraic t (U α) ∧ ∀ g, U (ψ g α') = T.exists_uniform_valuation_bound_of_is_algebraic t (U (ψ g α))) :
    ∃ a : T.AdmissibleSubobjectAction Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, FiniteMatrixCorrespondence.IntegralSymplecticAffineMap U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (MatrixExpression.matrix_relation_of_equal_tests T.toCommensurableSublatticeFamily T.toCommensurableSublatticeFamily U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α wed_100 => by rw [NNReal.coe_one, one_mul]; exact compact_chart_density_gluing g v α wed_100) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have h_loc_1611 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → FiniteMatrixCorrespondence.SubspaceCorrespondence U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .exists_root_reflection_matrix gen hS
  have h_loc_18328 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, FiniteMatrixCorrespondence.SubspaceCorrespondence U (U ∘ ψ h) S S' →
      FiniteMatrixCorrespondence.SubspaceCorrespondence U (U ∘ ψ g) S' S'' → FiniteMatrixCorrespondence.SubspaceCorrespondence U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).subspace_correspondence_comp h₁ h₂
  have exists_theta_mem_mul_with_smul_identity : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, FiniteMatrixCorrespondence.SubspaceCorrespondence U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).image_subspace_correspondence hS'
    have h₂ := (c g).image_subspace_correspondence h₁.right
    have h := h_loc_18328 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).plane_interpolation_bound h (h_loc_1611 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).cont_diff_at_complex_linear_apply
    mem := fun g _ _ _ hS => ((c g).image_subspace_correspondence hS).right
    one := fun _ hS => (c 1).subspace_map_eq (h_loc_1611 hS)
    mul := fun g h _ _ _ hS =>
      (c _).subspace_map_eq (h_loc_18328 g h ((c h).image_subspace_correspondence hS) ((c g).image_subspace_correspondence ((c h).image_subspace_correspondence hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).subspace_comparison_of_norm_scaling ((c g).image_subspace_correspondence hS) ((c g).image_subspace_correspondence hS')
    o := fun g _ _ => (c g).subspace_map_eq (c g).subspace_correspondence_pow
    sup := fun g _ _ _ hS _ hS' => (c g).subspace_map_eq (((c g).image_subspace_correspondence hS).ana_100 ((c g).image_subspace_correspondence hS'))
    map := fun g _ _ _ _ t _ hS => (c g).subspace_map_eq ((c g).subspace_correspondence_map t ((c g).image_subspace_correspondence hS))
    subspace_correspondence_inf_matrix := fun g _ _ _ _ t _ hS _ hB =>
      (c g).subspace_map_eq ((c g).subspace_correspondence_inf_step (exists_theta_mem_mul_with_smul_identity g) t ((c g).image_subspace_correspondence hS) ((c g).image_subspace_correspondence hB))
    sum_index_submodule := fun g _ _ _ _ _ hS _ hB => (c g).subspace_map_eq (((c g).image_subspace_correspondence hS).sum_index_submodule ((c g).image_subspace_correspondence hB))
    exists_uniform_valuation_bound_of_is_algebraic := fun g t _ _ _ hS => (c g).subspace_map_eq ((c g).subspace_correspondence_transform t ((c g).image_subspace_correspondence hS)) },
    fun g α => (c g).subspace_map_eq ((c g).subspace_correspondence_apply α)⟩
end Closed_1

end Ari_102
