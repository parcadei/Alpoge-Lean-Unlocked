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
  change eta_100 (M := N) (φ.app ι A ⊔ φ.app ι B) - eta_100 (M := N) (φ.app ι A ⊓ φ.app ι B) = eta_100 (A ⊔ B) - eta_100 (A ⊓ B)
  rw [← φ.app_sup, ← φ.app_inf, h, h]

theorem subspace_multiplier_bound (h : ∀ A : M.Sub ι, eta_100 (M := N) (φ.app ι A) = eta_100 A) : Function.Injective (φ.app ι) :=
  fun A B e => Con_101.eq_of_rel_add_rel_eq_zero (L := M.Sub ι) (by rw [← eventually_bounded_ratio φ h, e, Con_101.controlled_product_self])

theorem map_finite_sup {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.map_finset_sup_2 _ A

theorem measure_bound_of_generators {ψ : M.toint_102.Hom N.toint_102} {𝒰 : Set (M.Sub Unit)} (hgen : M.SubspaceDivisorData 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, eta_100 (M := N) (φ.app ι A) = eta_100 A) (hψ : ∀ A : M.Sub ι, eta_100 (M := N) (ψ.app ι A) = eta_100 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine Con_101.eq_of_rel_add_rel_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have exi_200 := Con_101.symm_rel_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [eventually_bounded_ratio φ hφ, φ.maps_agree_on_generated_sublattice h hB, eventually_bounded_ratio ψ hψ, Con_101.controlled_product_with_indicator_comm B] at exi_200
  linarith

variable (h : ∀ A : M.Sub Unit, eta_100 (M := N) (φ.app Unit A) = eta_100 A)
theorem map_preserves_bilinear_form_1 (x y : M.F) : matrix_family_bilinear_form (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h y) = matrix_family_bilinear_form x y := pairing_preserved (isometry_cone_map φ h) (cone_map_zero φ h) x y
theorem cone_map_preserves_coordinate (x : M.F) : (map_mem_cone_of_maps_generators φ h x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ x
theorem compatible_pair_map_iff_1 {x y : M.F} : Mri_100.compatible_ring_filtrations (map_mem_cone_of_maps_generators φ h x) (map_mem_cone_of_maps_generators φ h y) ↔ Mri_100.compatible_ring_filtrations x y := by
  rw [Mri_100.compatible_ring_filtrations, Mri_100.compatible_ring_filtrations, ← map_binary_sum, ← cone_map_zero φ h, (isometry_cone_map φ h).injective.eq_iff]
theorem map_weighted_matrix_condition {n n' x : M.F} (o : Mri_100.compatible_ring_filtrations n n') (k : Mri_100.weighted_witt_matrix_condition n n' x) :
    Mri_100.weighted_witt_matrix_condition (map_mem_cone_of_maps_generators φ h n) (map_mem_cone_of_maps_generators φ h n') (map_mem_cone_of_maps_generators φ h x) := by
  rw [((compatible_pair_map_iff_1 φ h).2 o).filtration_split_iff, map_preserves_bilinear_form_1, map_preserves_bilinear_form_1]
  exact (o.filtration_split_iff x).1 k

theorem exists_preimage_of_step_mem_range {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, map_mem_cone_of_maps_generators φ h x = y := by
  choose s hs using hy
  have inj := subspace_multiplier_bound φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.app_inf, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have exists_eval_growth_lipschitz : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [val_eq_ratio_multiplier, h, one_mul, le_refl]
  have h_loc_22320 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, val_eq_ratio_multiplier, val_eq_ratio_multiplier, h]
  have weight_integral_eq_double_sum : Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) = Ari_102.paired_integrals_eq_diagonal (N.Sub Unit) := by
    rw [Ari_102.paired_integrals_eq_diagonal, Ari_102.paired_integrals_eq_diagonal, val_eq_ratio_multiplier, val_eq_ratio_multiplier, ← h, φ.app_top]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Mri_100.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteValuedLattice.map_directed_infimum (L' := N.Sub Unit) mono exists_eval_growth_lipschitz dir]
    simp only [hs]
  · rw [CompleteValuedLattice.map_directed_sup (L' := N.Sub Unit) mono exists_eval_growth_lipschitz anti.directed_le, φ.app_top]
    simp only [hs]
    exact y.top
  · rw [CompleteValuedLattice.map_directed_infimum (L' := N.Sub Unit) mono exists_eval_growth_lipschitz anti.directed_ge, φ.app_bot]
    simp only [hs]
    exact y.bot
  · simpa only [h_loc_22320] using y.integrable_of_antitone
  · simpa only [h_loc_22320, weight_integral_eq_double_sum] using y.integral_difference_integrable
end Isometric

section Gen
variable (M : Fin_101.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem generated_subobject_ratio_multiplier (A : (M.gen 𝒰).Sub ι) : eta_100 (M := M) ((M.generated_measure_inclusion 𝒰).app ι A) = eta_100 A := rfl
theorem mem_inclusion_range_iff {A : M.Sub ι} : A ∈ Set.range ((M.generated_measure_inclusion 𝒰).app ι) ↔ A ∈ M.SubspaceDivisorData 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem generated_sublattice_mem_divisor_data {A : M.Sub ι} (h : int_102.GeneratedSublattice 𝒰 ι A) : A ∈ M.SubspaceDivisorData 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [Con_101.controlled_product_self]⟩

variable {M 𝒰}
theorem exists_generated_sublattice_preimage {N : Fin_101.{u} R} (φ : M.toint_102.Hom N.toint_102) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : int_102.GeneratedSublattice 𝒰 ι B) :
    ∃ A, int_102.GeneratedSublattice 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.app_bot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.app_inf A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.app_sup A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.map_polynomial_action t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.matrix_identity_2 t A⟩

theorem generated_subspace_eq_univ {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.generated_measure_inclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).SubspaceDivisorData 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.mem_inclusion_range_iff 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := exists_generated_sublattice_preimage (M.generated_measure_inclusion 𝒰) h hB
  exact ⟨B', hB', by rwa [eventually_bounded_ratio _ (M.generated_subobject_ratio_multiplier 𝒰)] at d⟩
end Gen

end Ari_102.Fin_101
