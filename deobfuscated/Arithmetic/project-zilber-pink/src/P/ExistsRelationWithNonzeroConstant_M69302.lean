module

public import P.NormalizedMomentBounds_M23576
import P.PairedIntegralsEqDiagonal_M53438
import P.MapPreservesBilinearForm_M69934

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_uniform_section_delta eventual_residue_model_of_local)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.NormalizedMeasureAction.IsDense
export _root_.Ari_102.NormalizedMeasureAction.IsDense (dense)
end Ari_102.CompatibleLevelOperators.Ari_102.NormalizedMeasureAction.IsDense
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

structure Core {K : Type} [Field K] (W : NormalizedMeasureAction K) where
  W' : NormalizedMeasureAction K
  dense : W'.IsDense
  φ : W'.M.toint_102.Hom W.M.toint_102
  eta_100 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), Fin_101.eta_100 (M := W.M) (φ.app ι S) = Fin_101.eta_100 S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale ι
  F : ∀ x : configuration_space prime_measure_index, x.EventualResidueModel → Fin_101.map_mem_cone_of_maps_generators φ (eta_100 Unit) (W'.F x) = W.F x
  g : ∀ (g : residue_coordinate_space) (y : W'.M.F), Fin_101.map_mem_cone_of_maps_generators φ (eta_100 Unit) (g • y) = g • Fin_101.map_mem_cone_of_maps_generators φ (eta_100 Unit) y
attribute [instance] Core.dense

theorem degree_bound_of_fiberwise_lifting {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : NormalizedMeasureAction K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := exists_uniform_section_delta W
  exact ⟨⟨b.lifted_constraint_subspace, ⟨fun ι _ => b.arithmetic_bounds_eq_univ fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.the_104,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.cone_map_equivariant⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W) {Γ : Type}
def exi_102 (y : c.W'.M.F) : W.M.F := Fin_101.map_mem_cone_of_maps_generators c.φ (c.eta_100 Unit) y
theorem coordinate_map_isometry : Isometry c.exi_102 := Fin_101.isometry_cone_map _ _
theorem map_pair_add (x y : c.W'.M.F) : c.exi_102 (x ⊞₂ y) = c.exi_102 x ⊞₂ c.exi_102 y := Fin_101.map_binary_sum _ _ x y
theorem map_nnreal_smul (t : ℝ≥0) (x : c.W'.M.F) : c.exi_102 (t • x) = t • c.exi_102 x := Fin_101.map_cone_smul _ _ t x
theorem relation_at_zero : c.exi_102 0 = 0 := Fin_101.cone_map_zero _ _
theorem preserves_pairing_and_invariant (x y : c.W'.M.F) : matrix_family_bilinear_form (c.exi_102 x) (c.exi_102 y) = matrix_family_bilinear_form x y ∧ isi_100 (c.exi_102 x) = isi_100 x :=
  ⟨Fin_101.pairing_map_map _ _ x y, by simpa [isi_100, c.relation_at_zero] using c.coordinate_map_isometry.dist_eq x 0⟩
theorem transfer_preserves_invariants (x : c.W'.M.F) : (c.exi_102 x).exists_computable_theta_level = x.exists_computable_theta_level ∧ (c.exi_102 x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average :=
  ⟨Fin_101.map_preserves_theta_level _ _ x, Fin_101.cone_map_preserves_coordinate _ _ x⟩
theorem map_smul_residue (g : residue_coordinate_space) (x : c.W'.M.F) : c.exi_102 (g • x) = g • c.exi_102 x := c.g g x
theorem relation_prime_weight_bound (A : ℝ≥0) (x : c.W'.M.F) : c.exi_102 (x.prime_weight_bound_of_uniform_estimate A) = (c.exi_102 x).prime_weight_bound_of_uniform_estimate A :=
  Fin_101.map_prime_weight _ _ A x
theorem map_valuation_matrix_of_loc {Z : characteristic_locus → Γ} (h : Loc Z) : c.exi_102 (witt_lift_matrix_condition c.W' Z) = witt_lift_matrix_condition W Z := c.F _ (eventual_residue_model_of_local h)
theorem mem_range_iff_integrable (y : W.M.F) : y ∈ Set.range c.exi_102 ↔ integrable_vector_condition W y := by
  refine ⟨?_, fun h => Fin_101.exists_preimage_of_step_mem_range c.φ (c.eta_100 Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem bounded_parameter_set_iff (Z : characteristic_locus → Γ) (x : c.W'.M.F) : bou_100 Z (c.exi_102 x) ↔ bou_100 Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.map_smul_residue, c.coordinate_map_isometry.injective.eq_iff]
private theorem dist_embedding_eq (x y : c.W'.M.F) : dist (c.exi_102 x) (c.exi_102 y) = dist x y :=
  c.coordinate_map_isometry.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W)
private theorem bounded_observable_iff_image {Γ : Type} {Z : characteristic_locus → Γ} {y : W.M.F} :
    bounded_observable W Z y ↔ ∃ x, bounded_observable c.W' Z x ∧ c.exi_102 x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.mem_range_iff_integrable _).2 hX
    exact ⟨x, ⟨fun t => by simp [NormalizedMeasureAction.IsDense.dense], (c.bounded_parameter_set_iff Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.mem_range_iff_integrable _).1 ⟨x, rfl⟩, (c.bounded_parameter_set_iff Z x).2 hx⟩
private def transfer_moment_bounds [NeZero p] {n η Λ} (𝒥 : NormalizedMomentBounds c.W' n η Λ) : NormalizedMomentBounds W n η Λ where
  comb E a := c.exi_102 (𝒥.comb E a)
  weierstrass_operator_add E a b h := by rw [𝒥.weierstrass_operator_add E a b h, c.map_pair_add]
  valuation_witness_smul E t a h := by rw [𝒥.valuation_witness_smul E t a h, c.map_nnreal_smul]
  gram E a b h := by rw [(c.preserves_pairing_and_invariant _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  modular_action_equivariance E a g h := by rw [← c.map_smul_residue, 𝒥.modular_action_equivariance E a g h]
  valuation_transfer_of_scalar_tower E E' a h h' hd := by rw [𝒥.valuation_transfer_of_scalar_tower E E' a h h' hd]
  finite_polynomial_system_estimate E a α γ β χ i eva_108 h hl := by rw [𝒥.finite_polynomial_system_estimate E a α γ β χ i eva_108 h hl]
  independent_residue_law E Z κ a ϱ h int_109 h_loc_1054 := by
    rw [← c.map_valuation_matrix_of_loc int_109.2.1, ← c.map_nnreal_smul, ← c.map_pair_add, ← c.map_pair_add,
      𝒥.independent_residue_law E Z κ a ϱ h int_109 h_loc_1054]
  mass E a h := by rw [← c.map_valuation_matrix_of_loc h.1, (c.preserves_pairing_and_invariant _ _).1, 𝒥.mass E a h]
  independent_uniform_condition E Z a h int_109 := by rw [← c.map_valuation_matrix_of_loc (h.1.exi_114 int_109.2.1), (c.preserves_pairing_and_invariant _ _).1, 𝒥.independent_uniform_condition E Z a h int_109]
  target_mem_of_evaluation E a _ := (c.mem_range_iff_integrable _).1 ⟨_, rfl⟩
  prod E Z a b y y' h int_109 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.bounded_observable_iff_image.1 hy
    obtain ⟨x', hx', rfl⟩ := c.bounded_observable_iff_image.1 hy'
    rw [← c.map_pair_add, ← c.map_pair_add, c.dist_embedding_eq, c.dist_embedding_eq, c.dist_embedding_eq,
      𝒥.prod E Z a b x x' h int_109 hx hx']
  pos E Z a y h int_109 hy := by
    obtain ⟨x, hx, rfl⟩ := c.bounded_observable_iff_image.1 hy
    rw [(c.preserves_pairing_and_invariant _ _).1]
    exact 𝒥.pos E Z a x h int_109 hx
  moment E a k h := by
    rw [(c.transfer_preserves_invariants _).1, (c.preserves_pairing_and_invariant _ 0).2]
    exact 𝒥.moment E a k h
  exists_coprime_common_cube_multiple E E' a ϱ h h' h_loc_1054 := by
    rw [c.dist_embedding_eq]
    exact 𝒥.exists_coprime_common_cube_multiple E E' a ϱ h h' h_loc_1054
  mean E a h := by rw [(c.transfer_preserves_invariants _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem projective_residue_map [NeZero p] {n η Λ} (𝒥 : NormalizedMomentBounds c.W' n η Λ) (l j E₁ E₂ s) :
    (c.transfer_moment_bounds 𝒥).projective_residue_value l j E₁ E₂ s = c.exi_102 (𝒥.projective_residue_value l j E₁ E₂ s) := rfl
theorem rank_one_measure_comparison [NeZero p] {n η Λ} (𝒥 : NormalizedMomentBounds c.W' n η Λ) (h : 𝒥.normalized_moment_condition_1) :
    ∃ h_arg_12912 : NormalizedMomentBounds W n η Λ, h_arg_12912.normalized_moment_condition_1 ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → characteristic_locus → ZMod (p ^ n)) a, h_arg_12912.comb E a = c.exi_102 (𝒥.comb E a) := by
  refine ⟨c.transfer_moment_bounds 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators p)) (fun v => c.exi_102 (z v)) (exists_intermediate_field_with_indep_generators p s) =
      c.exi_102 (finite_point_modification p (N.map (exists_intermediate_field_with_indep_generators p)) z (exists_intermediate_field_with_indep_generators p s)) := (measure_hom_of_singleton_bounds p _ · _ c.φ (c.eta_100 Unit))
  simp only [projective_residue_map, ← c.map_nnreal_smul, hh, c.dist_embedding_eq]
  exact ⟨(c.preserves_pairing_and_invariant _ 0).2 ▸ h₁, h₂⟩
end Core

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
