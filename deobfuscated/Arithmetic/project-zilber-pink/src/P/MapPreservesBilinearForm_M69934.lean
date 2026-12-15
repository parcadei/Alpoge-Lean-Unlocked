module

public import P.ContDiffAtComplexLinearApply_M23373
public import P.BoundedFiltration_M26432

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Fin_101
open MetricCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : Fin_101.{u} R} (φ : M.toint_102.Hom N.toint_102) {ι : Type} [Fintype ι]

theorem eventually_bounded_ratio (h : ∀ A : M.Sub ι, eta_100 (M := N) (φ.app ι A) = eta_100 A) (A B : M.Sub ι) :
    Con_101.is_term_conditional_prod (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = Con_101.is_term_conditional_prod A B := by
  unfold Con_101.is_term_conditional_prod
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, val_eq_ratio_multiplier, val_eq_ratio_multiplier, h, h,
    val_eq_ratio_multiplier, val_eq_ratio_multiplier]

theorem subspace_multiplier_bound (h : ∀ A : M.Sub ι, eta_100 (M := N) (φ.app ι A) = eta_100 A) :
    Function.Injective (φ.app ι) := fun A B e =>
  Con_101.eq_of_rel_add_rel_eq_zero (by rw [← eventually_bounded_ratio φ h, e, Con_101.controlled_product_self])

theorem map_finite_sup {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem measure_bound_of_generators {ψ : M.toint_102.Hom N.toint_102} {𝒰 : Set (M.Sub Unit)} (hgen : M.SubspaceDivisorData 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, eta_100 (M := N) (φ.app ι A) = eta_100 A)
    (hψ : ∀ A : M.Sub ι, eta_100 (M := N) (ψ.app ι A) = eta_100 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, int_102.GeneratedSublattice 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.map_polynomial_action, ψ.map_polynomial_action, ha]
    | comap t _ ha => rw [φ.matrix_identity_2, ψ.matrix_identity_2, ha]
  have hA : A ∈ M.SubspaceDivisorData 𝒰 ι := hgen ▸ Set.mem_univ A
  refine Con_101.eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := Con_101.symm_rel_triangle (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [eventually_bounded_ratio φ hφ, hw hB, eventually_bounded_ratio ψ hψ, Con_101.controlled_product_with_indicator_comm B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A)

theorem map_preserves_bilinear_form_1 (x y : M.F) : matrix_family_bilinear_form (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h y) = matrix_family_bilinear_form x y := pairing_map_map φ h x y

theorem cone_map_preserves_coordinate (x : M.F) : (map_mem_cone_of_maps_generators φ h x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, map_preserves_theta_level]

theorem compatible_pair_map_iff_1 {x y : M.F} : Mri_100.compatible_ring_filtrations (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h y) ↔ Mri_100.compatible_ring_filtrations x y := by
  unfold Mri_100.compatible_ring_filtrations
  rw [← map_binary_sum, ← cone_map_zero φ h]
  exact (isometry_cone_map φ h).injective.eq_iff

private theorem algebraic_independent_comparison (S : M.Sub Unit) : Mri_100.algebraic_independent_of_adjoin_eq_top (φ.app Unit S) = map_mem_cone_of_maps_generators φ h (Mri_100.algebraic_independent_of_adjoin_eq_top S) :=
  by unfold map_mem_cone_of_maps_generators; rw [Mri_100.residual_map_apply]; rfl

theorem map_weighted_matrix_condition {n n' x : M.F} (o : Mri_100.compatible_ring_filtrations n n') (k : Mri_100.weighted_witt_matrix_condition n n' x) :
    Mri_100.weighted_witt_matrix_condition (map_mem_cone_of_maps_generators φ h n) (map_mem_cone_of_maps_generators φ h n') (map_mem_cone_of_maps_generators φ h x) := by
  intro a
  have mem_level_three_of_related := k a
  unfold Mri_100.filtration_pair_compatible_1 at mem_level_three_of_related ⊢
  rw [map_filtration_step_2, algebraic_independent_comparison φ h, map_preserves_bilinear_form_1, map_preserves_bilinear_form_1]
  exact mem_level_three_of_related

theorem exists_preimage_of_step_mem_range {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, map_mem_cone_of_maps_generators φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := subspace_multiplier_bound φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have wed_100 : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, val_eq_ratio_multiplier, val_eq_ratio_multiplier, h]
  have hm : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = Ari_102.paired_integrals_eq_diagonal (N.Sub Unit) := by
    unfold Ari_102.paired_integrals_eq_diagonal
    rw [val_eq_ratio_multiplier, val_eq_ratio_multiplier, ← h, TopHomClass.map_top]
  have hs : IsCompleteFiltration g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      integrable_of_antitone := by simp only [wed_100]; exact y.integrable_of_antitone
      integral_difference_integrable := by simp only [wed_100, hm]; exact y.integral_difference_integrable }
  exact ⟨Mri_100.reindex_bounded_family g hs, Mri_100.ext (funext fun a => by rw [map_filtration_step_2]; exact hg a)⟩
end Isometric

section Gen
variable (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem generated_subobject_ratio_multiplier (A : (M.gen 𝒰).Sub ι) : eta_100 (M := M) ((M.generated_measure_inclusion 𝒰).app ι A) = eta_100 A := rfl

theorem mem_inclusion_range_iff {A : M.Sub ι} :
    A ∈ Set.range ((M.generated_measure_inclusion 𝒰).app ι) ↔ A ∈ M.SubspaceDivisorData 𝒰 ι := by
  rw [range_generated_measure_inclusion]

theorem generated_sublattice_mem_divisor_data {A : M.Sub ι} (h : int_102.GeneratedSublattice 𝒰 ι A) : A ∈ M.SubspaceDivisorData 𝒰 ι := mem_divisor_data_of_generated h

variable {M 𝒰}
theorem exists_generated_sublattice_preimage {N : Fin_101.{u} R} (φ : M.toint_102.Hom N.toint_102) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : int_102.GeneratedSublattice 𝒰 ι B) : ∃ A, int_102.GeneratedSublattice 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.map_polynomial_action t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.exi_108 t, .comap t hA, φ.matrix_identity_2 t A⟩

theorem generated_subspace_eq_univ {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.generated_measure_inclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).SubspaceDivisorData 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← generated_divisor_data_eq_univ (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine SubspaceDivisorData.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (measure_preserving_ultrafilter_map.fin_cast_injective e) ▸ mem_divisor_data_of_generated (.gen hV)
end Gen

end Ari_102.Fin_101
