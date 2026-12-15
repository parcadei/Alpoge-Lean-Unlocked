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
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.UniformTestBounds (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmetic_action_map (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction_1 M.W t (fun i => f (x i)) = fun k => f (arithmeticAction_1 M.W t x k) := by
  funext k
  simp [binary_map_apply_eq_sum, map_sum, map_smul]

theorem GeneratedSublattice.der_100 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.UniformTestBounds f)
    {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : S.UniformTestBounds f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.UniformTestBounds, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, arithmetic_action_map f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [arithmetic_action_map] using hB _ hx

theorem Sub.split_submodule_iff_uniform_test_bounds {e : M.admissible_endomorphisms} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.transform_submodule e ⊤) ⊔ (S ⊓ Sub.transform_submodule (1 - e) ⊤) ↔ S.UniformTestBounds e.1 := by
  rw [← invariant_iff_inf_sup_complement he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end int_102

namespace Fin_101
open MetricCone int_102
variable {R : Type} [CommRing R] {M N : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem transform_preserves_rank {f : M.toint_102.admissible_endomorphisms} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    eta_100 (S.transform_submodule f : M.Sub Unit) = eta_100 S := by
  have hk : int_102.Sub.transform_submodule_2 f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [int_102.Sub.mem_transform_iff, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [submodule_measure_eq_image_add_kernel f S, hk, inf_bot_eq, bottom_weight_eq_zero, add_zero]

private theorem fixed_iff_step_bounds {f : M.toint_102.admissible_endomorphisms} {φ : M.toint_102.Hom M.toint_102} (hφ : is_measure_preserving φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.transform_submodule f) (y : M.F) :
    map_mem_cone_of_maps_generators φ (hφ Unit) y = y ↔ ∀ a, (y.step a).UniformTestBounds f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, map_filtration_step_2, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => Mri_100.filtration_ext_of_dense dense_univ fun a _ => ?_
    rw [map_filtration_step_2, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (subspace_measure_strict_mono hlt).ne (happ _ ▸ hφ Unit _)

private theorem compatible_inverse_of_bijective {f : M.toint_102.admissible_endomorphisms} (hf : Function.Bijective f.1) :
    M.toint_102.is_compatible_endomorphism (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((int_102.lattice_product_comparison f).exi_108 (complexity_select_option R Sum.swap)).1, ((int_102.lattice_product_comparison f).exi_108 (complexity_select_option R Sum.swap)).2,
    fun x => ?_⟩
  change arithmeticAction_1 M.W (complexity_select_option R Sum.swap) x ∈ (int_102.lattice_product_comparison f).1 ↔ _
  rw [int_102.mem_block_constraint_iff, action_select_eq_comp]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def unit_of_bijective {f : M.toint_102.admissible_endomorphisms} (hf : Function.Bijective f.1) : M.toint_102.admissible_endomorphismsˣ where
  val := f
  inv := ⟨_, compatible_inverse_of_bijective hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem exists_isometry_fixed_iff_uniform_bounds {f : M.toint_102.admissible_endomorphisms} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).UniformTestBounds f.1 := by
  obtain ⟨φ, hφ, happ⟩ := Fin_101.exists_measure_preserving_transform (unit_of_bijective hf)
  exact ⟨map_mem_cone_of_maps_generators φ (hφ Unit), isometry_cone_map _ _, fixed_iff_step_bounds hφ (happ Unit)⟩

private theorem generated_sublattice_map {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.toint_102.Hom N.toint_102}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : GeneratedSublattice 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact GeneratedSublattice.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ GeneratedSublattice.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using GeneratedSublattice.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using GeneratedSublattice.sup hA hB
  | map t _ hA => exact φ.map_polynomial_action t _ ▸ GeneratedSublattice.map t hA
  | comap t _ hB => exact φ.matrix_identity_2 t _ ▸ GeneratedSublattice.comap t hB

private theorem fix_generated_sublattice {𝒰 : Set (M.Sub Unit)} {φ : M.toint_102.Hom M.toint_102}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : GeneratedSublattice 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.map_polynomial_action t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.matrix_identity_2 t _).trans (congrArg _ hB)

section SubspaceDivisorData
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_sublattice_mem_divisor_data_1 {S : M.Sub ι} (h : GeneratedSublattice 𝒰 ι S) : S ∈ M.SubspaceDivisorData 𝒰 ι := mem_divisor_data_of_generated h

theorem mem_divisor_data_of_approximation {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.SubspaceDivisorData 𝒰 ι, Con_101.is_term_conditional_prod S T < ε) : S ∈ M.SubspaceDivisorData 𝒰 ι :=
  SubspaceDivisorData.ofl_100 h

theorem subspace_divisor_of_le (h : 𝒰 ⊆ 𝒰') : M.SubspaceDivisorData 𝒰 ι ⊆ M.SubspaceDivisorData 𝒰' ι :=
  SubspaceDivisorData.mono fun _ hU => mem_divisor_data_of_generated (GeneratedSublattice.gen (h hU))

variable {φ : M.toint_102.Hom N.toint_102} (hφ : ∀ S : M.Sub ι, eta_100 (M := N) (φ.app ι S) = eta_100 S)
include hφ

theorem submodule_product_control (S T : M.Sub ι) :
    Con_101.is_term_conditional_prod (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ Con_101.is_term_conditional_prod S T := by
  simp only [Con_101.is_term_conditional_prod, val_eq_ratio_multiplier, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem map_subspace_divisor_data (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.SubspaceDivisorData 𝒰 ι) :
    φ.app ι S ∈ N.SubspaceDivisorData 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, generated_sublattice_map h hB, (submodule_product_control hφ S B).trans_lt hd⟩
end SubspaceDivisorData

theorem fixed_on_divisor_data {𝒰 : Set (M.Sub Unit)} {φ : M.toint_102.Hom M.toint_102}
    (hφ : ∀ S : M.Sub ι, eta_100 (φ.app ι S) = eta_100 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.SubspaceDivisorData 𝒰 ι) : φ.app ι S = S := by
  refine Con_101.eq_of_rel_add_rel_eq_zero
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := fix_generated_sublattice h hB ▸ submodule_product_control hφ S B
  linarith [Con_101.symm_rel_triangle (φ.app ι S) B S, Con_101.controlled_product_with_indicator_comm B S]

private theorem eq_sup_inf_of_approximation {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ Con_101.is_term_conditional_prod S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine Con_101.eq_of_rel_add_rel_eq_zero
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (Con_101.controlled_product_nonneg_1 _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ Con_101.indicator_product_subadditivity (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [Con_101.controlled_product_nonneg_1 (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), Con_101.controlled_product_inf_le_1 S T A,
    Con_101.controlled_product_inf_le_1 S T B, Con_101.symm_rel_triangle S T ((S ⊓ A) ⊔ (S ⊓ B)),
    Con_101.controlled_product_with_indicator_comm T ((S ⊓ A) ⊔ (S ⊓ B))]

section weighted_witt_matrix_condition
variable {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') (hm : x.mul_volume_ball_le_lintegral_of_circle_average = 0)
include h hm

theorem filtration_compatible_iff_transform_le : ∃ E : Set M.toint_102.admissible_endomorphisms, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 x x' S ↔ ∀ e ∈ E, S.UniformTestBounds e.1 := by
  refine ⟨Set.range fun p : {a // x.exists_computable_theta_level {a} = 0} => (exists_orthogonal_filtration_projections h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (exists_orthogonal_filtration_projections h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [filtration_split_iff h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (exists_orthogonal_filtration_projections h a ha).choose_spec
  rw [← int_102.Sub.split_submodule_iff_uniform_test_bounds he, h1, h2]

theorem filtration_pair_of_subspace_divisor {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Mri_100.filtration_pair_compatible_1 x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.SubspaceDivisorData 𝒰 Unit) : Mri_100.filtration_pair_compatible_1 x x' S := by
  rw [filtration_split_iff h hm]
  intro a ha
  refine eq_sup_inf_of_approximation fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := compatible_of_generated_sublattice h h𝒰 hB
  rw [submodule_filtration_unit, submodule_filtration_unit] at hk
  exact ⟨B, (filtration_split_iff h hm B).1 hk a ha, hd⟩
end weighted_witt_matrix_condition

private theorem one_add_smul_idempotent_mul_eq_one {K : Type} [Field K] {M : Fin_101.{u} K} {e : M.toint_102.admissible_endomorphisms}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def unit_of_idempotent {K : Type} [Field K] {M : Fin_101.{u} K} (e : M.toint_102.admissible_endomorphisms) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.toint_102.admissible_endomorphismsˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := one_add_smul_idempotent_mul_eq_one he (by field_simp; ring)
  inv_val := one_add_smul_idempotent_mul_eq_one he (by field_simp; ring)

private theorem uniform_test_smul_iff {K : Type} [Field K] {M : Fin_101.{u} K} {e : M.toint_102.admissible_endomorphisms}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.UniformTestBounds (unit_of_idempotent e he h₀).1.1 ↔ S.UniformTestBounds e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [unit_of_idempotent]

theorem weighted_matrix_condition_transfer_1 {K : Type} [Field K] {M : Fin_101.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : Mri_100.compatible_ring_filtrations n n') (hn : n.mul_volume_ball_le_lintegral_of_circle_average = 0) (hm : Mri_100.compatible_ring_filtrations m m')
    (km : Mri_100.weighted_witt_matrix_condition n n' m) (h_arg_13152 : Mri_100.weighted_witt_matrix_condition n n' m')
    (eventually_residue_span_bound : Mri_100.weighted_witt_matrix_condition n n' y) : Mri_100.weighted_witt_matrix_condition n n' (Had_100.proj {z | HomogeneousEliminationData m m' z} y) := by
  obtain ⟨E, hE, h_loc_8860⟩ := filtration_compatible_iff_transform_le h hn
  have hK := nonempty_closed_convex_elimination_locus hm
  refine fun a => (h_loc_8860 _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := Fin_101.exists_measure_preserving_transform (unit_of_idempotent e (hE e he) h₀)
  have fix : ∀ z : M.F, Mri_100.weighted_witt_matrix_condition n n' z → map_mem_cone_of_maps_generators φ (hφ Unit) z = z := fun z hz =>
    (fixed_iff_step_bounds hφ (happ Unit) z).2 fun b =>
      (uniform_test_smul_iff (hE e he) h₀ h₁ _).2 ((h_loc_8860 _).1 (hz b) e he)
  have AdmissibleMatrixHypotheses : map_mem_cone_of_maps_generators φ (hφ Unit) (Had_100.proj {z | HomogeneousEliminationData m m' z} y) ∈ {z | HomogeneousEliminationData m m' z} := by
    show matrix_family_bilinear_form _ m + matrix_family_bilinear_form _ m' = 0
    rw [← fix m km, ← fix m' h_arg_13152, pairing_map_map, pairing_map_map, fix m km, fix m' h_arg_13152]
    exact Had_100.proj_mem hK y
  have d := fix y eventually_residue_span_bound ▸ (isometry_cone_map φ (hφ Unit)).dist_eq y (Had_100.proj {z | HomogeneousEliminationData m m' z} y)
  exact (uniform_test_smul_iff (hE e he) h₀ h₁ _).1 <|
    ((fixed_iff_step_bounds hφ (happ Unit)) _).1 (Had_100.eq_proj_of_dist_le hK AdmissibleMatrixHypotheses d.le) a
end Fin_101

end Ari_102
