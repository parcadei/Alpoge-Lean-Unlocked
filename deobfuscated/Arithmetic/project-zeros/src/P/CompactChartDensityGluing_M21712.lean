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
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem action_inv_cancel (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem valuation_le_iff_inv_mul_mem_comap (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.ree_100 h
  · rw [a.rel g S hS S' hS']; exact T.ree_100 h
private theorem le_action_iff_inv_action_le (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.valuation_le_iff_inv_mul_mem_comap g (a.mem _ _ hS) hS', a.action_inv_cancel g hS]
theorem log_quadratic_bound (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have blo_104 := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.valuation_le_iff_inv_mul_mem_comap g hI hS).2 inf_le_left) ((a.valuation_le_iff_inv_mul_mem_comap g hI hS').2 inf_le_right)) ?_
  rw [a.le_action_iff_inv_action_le g blo_104 hI]
  exact le_inf ((a.le_action_iff_inv_action_le g blo_104 hS).1 inf_le_left) ((a.le_action_iff_inv_action_le g blo_104 hS').1 inf_le_right)
theorem box_parametrization_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.valuation_le_iff_inv_mul_mem_comap g h (a.mem _ _ h)).2 bot_le).trans_eq (a.action_inv_cancel g h))
theorem rel_action_eq (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ origin_mem_unit_cone_1 S hS, a.o]
theorem relative_measure_action_base (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ origin_mem_unit_cone_1, a.o]
theorem mem_of_finite_left_step (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.matrix_card_le ι hS
  rw [mem_iff_relative_measure_ne_top (a.mem g S hC), a.rel_action_eq g hC]
  exact (mem_iff_relative_measure_ne_top hC).1 hS
theorem compact_chart_density_gluing (g : Γ) (hS : S ∈ T.L ι) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a.app g S) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S := by
  rw [CommensurableSublatticeFamily.compact_chart_density_gluing, CommensurableSublatticeFamily.compact_chart_density_gluing, a.rel_action_eq g (T.matrix_card_le ι hS), a.relative_measure_action_base g (T.matrix_card_le ι hS)]
theorem scaled_power_eq_sup (g : Γ) (t : ℝ) : a.app g (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) = T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) := by
  rw [a.exists_uniform_valuation_bound_of_is_algebraic g t _ origin_mem_unit_cone_1, a.o]
theorem integral_factor_of_commuting_transform (g : Γ) (h : T.PrincipalPartBasis S) : T.PrincipalPartBasis (a.app g S) ∧ T.exi_111 (a.app g S) = T.exi_111 S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) ∈ T.C ι := fun t => T.iterate_mem_ratio_closure t _ origin_mem_unit_cone_1
  refine ⟨⟨a.mem g S hS, ((a.valuation_le_iff_inv_mul_mem_comap g hS origin_mem_unit_cone_1).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.scaled_power_eq_sup g t, ← a.log_quadratic_bound g hS (hp t), hw t ht, a.exists_uniform_valuation_bound_of_is_algebraic g t S hS]
  · rw [Closed_1.exi_111, Closed_1.exi_111, ← a.rel g S hS _ (hp 1), a.scaled_power_eq_sup]
private theorem lattice_span_action_le (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.exists_nsmul_mem_lattice_span (a.app g S) ≤ a.app g (T.exists_nsmul_mem_lattice_span S) := by
  obtain ⟨hp, hle, -⟩ := principal_part_basis_limit hS ho
  exact saturation_le_prime (a.mem g S hS) (a.integral_factor_of_commuting_transform g hp).1 ((a.valuation_le_iff_inv_mul_mem_comap g hS hp.1).2 hle)
theorem exists_nsmul_mem_lattice_span (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.exists_nsmul_mem_lattice_span S) = T.exists_nsmul_mem_lattice_span (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.valuation_le_iff_inv_mul_mem_comap g hS origin_mem_unit_cone_1).2 ho).trans (a.o g ι).le
  have hp := (principal_part_basis_limit hS' ho').1.1
  have key := a.lattice_span_action_le g⁻¹ hS' ho'
  rw [a.inv_mul_vec_mul_vec_and_converse g hS] at key
  refine le_antisymm ?_ (a.lattice_span_action_le g hS ho)
  rw [← a.action_inv_cancel g hp, a.valuation_le_iff_inv_mul_mem_comap g (principal_part_basis_limit hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem action_preserves_measure_condition (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.subspace_family_condition s S) :
    T.subspace_family_condition (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, h_arg_13248⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.valuation_le_iff_inv_mul_mem_comap g hS (hs A hA)).2 (low A hA)
  · rw [a.le_action_iff_inv_action_le g hB hS]
    exact h_arg_13248 _ (a.mem _ _ hB) fun A hA => (a.le_action_iff_inv_action_le g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def has_line_deriv_at_clm_apply (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.mem_of_finite_left_step g A.2⟩
theorem lattice_action_inf (g : Γ) (A B : T.L Unit) : a.has_line_deriv_at_clm_apply g (A ⊓ B) = a.has_line_deriv_at_clm_apply g A ⊓ a.has_line_deriv_at_clm_apply g B :=
  Subtype.ext (a.log_quadratic_bound g (T.matrix_card_le _ A.2) (T.matrix_card_le _ B.2))
theorem val_action_invariant (g : Γ) (A : T.L Unit) : val (a.has_line_deriv_at_clm_apply g A) = val A := a.compact_chart_density_gluing g A.2
private theorem series_hom_eq_comp_fin_succ (s : ℝ) (A : T.L Unit) : (ShiftedValuedLattice.shift s A).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.matrix_family_identity, neg_neg]
theorem lattice_action_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.has_line_deriv_at_clm_apply g (ShiftedValuedLattice.shift s A) = ShiftedValuedLattice.shift s (a.has_line_deriv_at_clm_apply g A) := by
  apply Subtype.ext
  show a.app g (ShiftedValuedLattice.shift s A).1 = (ShiftedValuedLattice.shift s (a.has_line_deriv_at_clm_apply g A)).1
  rw [series_hom_eq_comp_fin_succ, series_hom_eq_comp_fin_succ]
  exact a.exists_uniform_valuation_bound_of_is_algebraic g _ _ (T.matrix_card_le _ A.2)
theorem lattice_action_base (g : Γ) : a.has_line_deriv_at_clm_apply g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)
private theorem line_derivative_valuation_relation (g : Γ) (A B : T.L Unit) : Con_101.rel (a.has_line_deriv_at_clm_apply g A) (a.has_line_deriv_at_clm_apply g B) = Con_101.rel A B := by
  rw [Con_101.rel, Con_101.rel, ← a.lattice_action_inf, a.val_action_invariant, a.val_action_invariant]
theorem action_shift_le (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.has_line_deriv_at_clm_apply g n.pt ≤ ShiftedValuedLattice.shift s (a.has_line_deriv_at_clm_apply g n.pt) := by
  rw [← a.lattice_action_shift]
  exact (a.valuation_le_iff_inv_mul_mem_comap g (T.matrix_card_le _ n.pt.2) (T.matrix_card_le _ (ShiftedValuedLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem continuous_relative_shift_right (g : Γ) (n : T.X) : IntegrableOn
    (fun r => Con_101.rel (a.has_line_deriv_at_clm_apply g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  refine n.integrable_point_shift_base.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.line_derivative_valuation_relation g n.pt, a.lattice_action_shift, a.lattice_action_base]
theorem continuous_relative_shift_left (g : Γ) (n : T.X) : IntegrableOn
    (fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.has_line_deriv_at_clm_apply g n.pt))) (Set.Ioi 0) := by
  refine n.integrable_base_shift_point.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.line_derivative_valuation_relation g ShiftedValuedLattice.base, a.lattice_action_base, a.lattice_action_shift]
def ordered_iso_apply_mem (g : Γ) (n : T.X) : T.X := ⟨a.has_line_deriv_at_clm_apply g n.pt, a.action_shift_le g n, a.continuous_relative_shift_right g n, a.continuous_relative_shift_left g n⟩
theorem ordered_action_one (n : T.X) : a.ordered_iso_apply_mem 1 n = n := ProjectiveKobayashiChain.ext (Subtype.ext (a.one _ (T.matrix_card_le _ n.pt.2)))
theorem action_mul_apply_2 (g h : Γ) (n : T.X) : a.ordered_iso_apply_mem (g * h) n = a.ordered_iso_apply_mem g (a.ordered_iso_apply_mem h n) := ProjectiveKobayashiChain.ext (Subtype.ext (a.mul g h _ (T.matrix_card_le _ n.pt.2)))
theorem isometry_action (g : Γ) : Isometry (a.ordered_iso_apply_mem g) := Isometry.of_dist_eq fun n n' => by
  simp only [ProjectiveKobayashiChain.dist_eq_sqrt_integral, ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, ordered_iso_apply_mem, ← a.lattice_action_shift, a.line_derivative_valuation_relation]
theorem action_fixes_origin (g : Γ) : a.ordered_iso_apply_mem g ProjectiveKobayashiChain.o = ProjectiveKobayashiChain.o := ProjectiveKobayashiChain.ext (a.lattice_action_base g)
def weight_space_action : MulAction Γ T.X where
  smul := a.ordered_iso_apply_mem
  one_smul := a.ordered_action_one
  mul_smul := a.action_mul_apply_2
theorem exists_isometry_action : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.ordered_iso_apply_mem g n :=
  ⟨{ toFun := fun g => ⟨⟨a.ordered_iso_apply_mem g, a.ordered_iso_apply_mem g⁻¹, fun n => by rw [← a.action_mul_apply_2, inv_mul_cancel, a.ordered_action_one],
       fun n => by rw [← a.action_mul_apply_2, mul_inv_cancel, a.ordered_action_one]⟩, a.isometry_action g⟩
     map_one' := IsometryEquiv.ext a.ordered_action_one
     map_mul' := fun g h => IsometryEquiv.ext (a.action_mul_apply_2 g h) }, fun _ _ => rfl⟩
end AdmissibleSubobjectAction

theorem base_preserving_action_on_lattice (T : Closed_1) {A : Type} (U : A → T.Sub Unit) (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (compact_chart_density_gluing : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), matrix_row_condition v →
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (ψ g (α i))) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.exists_uniform_valuation_bound_of_is_algebraic t (U α) ∧ ∀ g, U (ψ g α') = T.exists_uniform_valuation_bound_of_is_algebraic t (U (ψ g α))) :
    ∃ a : T.AdmissibleSubobjectAction Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, FiniteMatrixCorrespondence.IntegralSymplecticAffineMap U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (MatrixExpression.matrix_relation_of_equal_tests T.toCommensurableSublatticeFamily T.toCommensurableSublatticeFamily U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α wed_100 => by simpa using compact_chart_density_gluing g v α wed_100) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : FiniteMatrixCorrespondence.IntegralSymplecticAffineMap U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have exists_theta_mem_mul_with_smul_identity : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, FiniteMatrixCorrespondence.SubspaceCorrespondence U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).image_subspace_correspondence hY
    have h₂ := (c g).image_subspace_correspondence h₁.right
    have h₃ := (c g).subspace_correspondence_comp (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.plane_interpolation_bound h₃ (FiniteMatrixCorrespondence.SubspaceCorrespondence.exists_root_reflection_matrix gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).cont_diff_at_complex_linear_apply S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).image_subspace_correspondence hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).subspace_map_eq (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact FiniteMatrixCorrespondence.SubspaceCorrespondence.exists_root_reflection_matrix gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).subspace_map_eq (by
              have h' := (c g).subspace_correspondence_comp (f := ψ h) ((c h).image_subspace_correspondence hS) ((c g).image_subspace_correspondence ((c h).image_subspace_correspondence hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).subspace_comparison_of_norm_scaling ((c g).image_subspace_correspondence hS) ((c g).image_subspace_correspondence hS')
            o := fun g ι [Fintype ι] => (c g).subspace_map_eq (c g).subspace_correspondence_pow
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).subspace_map_eq (((c g).image_subspace_correspondence hS).ana_100 ((c g).image_subspace_correspondence hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).subspace_map_eq ((c g).subspace_correspondence_map t ((c g).image_subspace_correspondence hS))
            subspace_correspondence_inf_matrix := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).subspace_map_eq ((c g).subspace_correspondence_inf_step (exists_theta_mem_mul_with_smul_identity g) t ((c g).image_subspace_correspondence hS) ((c g).image_subspace_correspondence hB))
            sum_index_submodule := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).subspace_map_eq (((c g).image_subspace_correspondence hS).sum_index_submodule ((c g).image_subspace_correspondence hB))
            exists_uniform_valuation_bound_of_is_algebraic := fun g t {ι} [Fintype ι] S hS => (c g).subspace_map_eq ((c g).subspace_correspondence_transform t ((c g).image_subspace_correspondence hS)) },
    fun g α => (c g).subspace_map_eq ((c g).subspace_correspondence_apply α)⟩
end Closed_1

end Ari_102
