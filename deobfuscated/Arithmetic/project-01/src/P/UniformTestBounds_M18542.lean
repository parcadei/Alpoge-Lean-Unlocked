module

public import P.ExistsNonzeroMinorAndLargerVanish_M09775
public import P.ContDiffAtComplexLinearApply_M23373
public import P.Core_M38654
public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.transform_submodule_mono (f : M.admissible_endomorphisms) {A B : M.Sub ι} (h : A ≤ B) : A.transform_submodule f ≤ B.transform_submodule f :=
  Submodule.map_mono h

def Sub.UniformTestBounds (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmetic_action_map (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction_1 M.W t (fun i => f (x i)) = fun k => f (arithmeticAction_1 M.W t x k) := by
  funext k
  simp [binary_map_apply_eq_sum]

theorem GeneratedSublattice.der_100 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.UniformTestBounds f) {S : M.Sub ι}
    (hS : GeneratedSublattice 𝒰 ι S) : S.UniformTestBounds f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.mem_bot_of_empty_variables.1 hx, Sub.mem_bot_of_empty_variables]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_adjoin_inv_iff_mul_pow_mem.1 hx
    exact Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, arithmetic_action_map f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.mem_matrix_preimage_iff, arithmetic_action_map]
    exact a _ hx

theorem Sub.split_submodule_iff_uniform_test_bounds {e : M.admissible_endomorphisms} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.transform_submodule e ⊤) ⊔ (S ⊓ Sub.transform_submodule (1 - e) ⊤) ↔ S.UniformTestBounds e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.mem_adjoin_inv_iff_mul_pow_mem.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end int_102

namespace Fin_101
open MetricCone int_102
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem transform_preserves_rank {f : M.toint_102.admissible_endomorphisms} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    eta_100 (S.transform_submodule f : M.Sub Unit) = eta_100 S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.exi_108 (complexity_select_option R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.mem_selection_preimage_iff
  have left : G.map (complexity_select_option R Sum.inl) = S := Sub.ext fun y => Sub.mem_map_reindex_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (complexity_select_option R Sum.inr) = S.transform_submodule f := Sub.ext fun y => Sub.mem_map_reindex_iff.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have h_loc_4112 : G ⊓ Sub.exi_108 (complexity_select_option R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.mem_bot_of_empty_variables.1 (Sub.mem_selection_preimage_iff.1 hx.2)) ())
  have h_loc_15462 : G ⊓ Sub.exi_108 (complexity_select_option R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.mem_bot_of_empty_variables.1 (Sub.mem_selection_preimage_iff.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := weight_eq_map_add_inf_ker (complexity_select_option R Sum.inl) G
  have h₂ := weight_eq_map_add_inf_ker (complexity_select_option R Sum.inr) G
  rw [left, h_loc_4112] at h₁
  rw [right, h_loc_15462] at h₂
  linarith

theorem exists_isometry_fixed_iff_uniform_bounds {f : M.toint_102.admissible_endomorphisms} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).UniformTestBounds f.1 := by
  have top : Sub.transform_submodule f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.transform_submodule f (A ⊓ B) = A.transform_submodule f ⊓ B.transform_submodule f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.transform_submodule f, fun _ _ => Sub.transform_submodule_mono f⟩
  refine ⟨Mri_100.ultraproduct_order_hom_transfer F (transform_preserves_rank hf.1) top, Isometry.of_dist_eq (Mri_100.dist_ultraproduct_transfer F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine Mri_100.ext (funext fun a => eq_of_le_of_rank_ge ?_ (transform_preserves_rank hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section SubspaceDivisorData
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_sublattice_mem_divisor_data_1 {S : M.Sub ι} (h : GeneratedSublattice 𝒰 ι S) : S ∈ M.SubspaceDivisorData 𝒰 ι := fun ε hε => ⟨S, h, by rwa [Con_101.controlled_product_self]⟩

theorem mem_divisor_data_of_approximation {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.SubspaceDivisorData 𝒰 ι, Con_101.is_term_conditional_prod S T < ε) : S ∈ M.SubspaceDivisorData 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [Con_101.symm_rel_triangle S T B]⟩

theorem subspace_divisor_of_le (h : 𝒰 ⊆ 𝒰') : M.SubspaceDivisorData 𝒰 ι ⊆ M.SubspaceDivisorData 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toint_102.Hom N.toint_102} (hφ : ∀ S : M.Sub ι, eta_100 (M := N) (φ.app ι S) = eta_100 S)
include hφ

theorem submodule_product_control (S T : M.Sub ι) : Con_101.is_term_conditional_prod (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ Con_101.is_term_conditional_prod S T :=
  Con_101.controlled_product_le_of_monotone_val_preserving (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem map_subspace_divisor_data (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι S ∈ N.SubspaceDivisorData 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.exists_eventual_affine_exponent (fun U hU => .gen (h U hU)) hB.1, (submodule_product_control hφ S B).trans_lt hB.2⟩
end SubspaceDivisorData

theorem fixed_on_divisor_data {𝒰 : Set (M.Sub Unit)} {φ : M.toint_102.Hom M.toint_102} (hφ : ∀ S : M.Sub ι, eta_100 (φ.app ι S) = eta_100 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι S = S := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.maps_agree_on_generated_sublattice (ψ := Hom.analytic_at_matrix_of _) h hB
  have h₁ := submodule_product_control hφ S B
  have h₂ := Con_101.symm_rel_triangle (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [Con_101.controlled_product_with_indicator_comm B S] at h₂
  linarith

section weighted_witt_matrix_condition
variable {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
include h hm

theorem filtration_compatible_iff_transform_le : ∃ E : Set M.toint_102.admissible_endomorphisms, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 x x' S ↔ ∀ e ∈ E, S.UniformTestBounds e.1 := by
  choose e he h₁ h₂ using exists_orthogonal_filtration_projections h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [filtration_split_iff h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.split_submodule_iff_uniform_test_bounds (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.split_submodule_iff_uniform_test_bounds (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem filtration_pair_of_subspace_divisor {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Mri_100.filtration_pair_compatible_1 x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.SubspaceDivisorData 𝒰 Unit) : Mri_100.filtration_pair_compatible_1 x x' S := by
  obtain ⟨E, -, hE⟩ := filtration_compatible_iff_transform_le h hm
  refine (is_closed_homogeneous_elimination_locus x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨Mri_100.algebraic_independent_of_adjoin_eq_top B, (hE B).2 fun e he => hB.der_100 fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← Mri_100.dist_sq_eq_controlled_product] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end weighted_witt_matrix_condition

theorem weighted_matrix_condition_transfer_1 {K : Type} [Field K] {M : Fin_101.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : Mri_100.compatible_ring_filtrations n n') (hn : n.mul_volume_ball_le_lintegral_of_circle_average = 0) (hm : Mri_100.compatible_ring_filtrations m m') (km : Mri_100.weighted_witt_matrix_condition n n' m) (h_arg_13152 : Mri_100.weighted_witt_matrix_condition n n' m')
    (eventually_residue_span_bound : Mri_100.weighted_witt_matrix_condition n n' y) : Mri_100.weighted_witt_matrix_condition n n' (Had_100.proj {z | HomogeneousEliminationData m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := filtration_compatible_iff_transform_le h hn
  refine fun a => (hE _).2 fun e he => ?_
  have eval_product_coeff_relation : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toint_102.admissible_endomorphisms := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, eval_product_coeff_relation] <;> match_scalars <;> field_simp <;> ring
  have der_100 : ∀ S : M.Sub Unit, S.UniformTestBounds f.1 ↔ S.UniformTestBounds e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := exists_isometry_fixed_iff_uniform_bounds bij
  have local_derivation_defect_le : ∀ z, Mri_100.weighted_witt_matrix_condition n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (der_100 _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := local_derivation_defect_le 0 ((h.filtration_split_iff 0).2 (vanishes_iff_of_homogeneous_elimination n n'))
  have cc := nonempty_closed_convex_elimination_locus hm
  have hp : HomogeneousEliminationData m m' (Had_100.proj {z | HomogeneousEliminationData m m' z} y) := Had_100.proj_mem cc y
  refine (der_100 _).1 ((fix _).1 (Had_100.eq_proj_of_dist_le cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, HomogeneousEliminationData, ← local_derivation_defect_le m km, ← local_derivation_defect_le m' h_arg_13152, pairing_preserved iso zero, pairing_preserved iso zero, local_derivation_defect_le m km,
      local_derivation_defect_le m' h_arg_13152]
  · nth_rw 1 [← local_derivation_defect_le y eventually_residue_span_bound]
    exact (iso.dist_eq _ _).le
end Fin_101

end Ari_102
