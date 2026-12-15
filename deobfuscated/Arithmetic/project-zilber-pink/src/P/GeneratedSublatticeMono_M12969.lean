module
public import P.EmbeddingFamilyDescent_M85910
public import P.FramePredicateRename_M01681
public import P.ExistsCommonExceptionalInteger_M40893
public import P.BoundedFiltration_M26432
public import P.NormKroneckerEqMul_M07387
public import P.MatrixFamilyPairingComm_M10674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field.ContinuousGaloisActions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace NumberFieldTopology

theorem generated_sublattice_mono_1 {R : Type} [CommRing R] {M : int_102 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : int_102.GeneratedSublattice U ι S) : int_102.GeneratedSublattice V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem generated_sublattice_map {R : Type} [CommRing R] {M N : int_102 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : int_102.GeneratedSublattice U ι S) : int_102.GeneratedSublattice V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.map_polynomial_action]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_identity_2]; exact .comap t hb

end NumberFieldTopology

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem step_mem_configuration_lattice (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset prime_measure_index) (y' : h.W.M.F), dist y y' < ε ∧ h.type_a_weight_parity_condition y' ∧
      ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit (y'.step a) := by
  classical
  have hD := Mri_100.dense_finite_step_filtrations (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.GeneratedSublattice S})
    (int_102.GeneratedSublattice.gen h.W.top_mem_place_system) (int_102.GeneratedSublattice.bot Unit) (fun _ ha _ hb => int_102.GeneratedSublattice.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact eventual_residue_model_bound (W := h.W) (ha ▸ hw a)
  choose J blo_104 using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact NumberFieldTopology.generated_sublattice_mono_1
    (residue_model_set_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (blo_104 ⟨y'.step a, a, rfl⟩)

theorem disjoint_support_inner_product
    (hip : ∀ (I J : Finset prime_measure_index), Disjoint I J → ∀ (y u : h.W.M.F), h.type_a_weight_parity_condition y → h.type_a_weight_parity_condition u →
      (∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit (y.step a)) →
      (∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form y (h.embedding_family_descent σ u) = Fintype.card h.D * y.mul_volume_ball_le_lintegral_of_circle_average * u.mul_volume_ball_le_lintegral_of_circle_average)
    (p : h.W.M.F) (hp : admissible_point p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form y (h.embedding_family_descent σ p) = Fintype.card h.D * y.mul_volume_ball_le_lintegral_of_circle_average * p.mul_volume_ball_le_lintegral_of_circle_average := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form q.1 (h.embedding_family_descent σ q.2) - Fintype.card h.D * q.1.mul_volume_ball_le_lintegral_of_circle_average * q.2.mul_volume_ball_le_lintegral_of_circle_average
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact MetricCone.continuous_bilinear_form_1.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.dist_embedding_family_descent σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (Mri_100.continuous_projection_action.comp continuous_fst)).mul
        (Mri_100.continuous_projection_action.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', h_loc_21706, h_arg_6484⟩ := step_mem_configuration_lattice h y hε
    obtain ⟨J, q, hpq, h_loc_17049, h_le_6852⟩ := step_mem_configuration_lattice h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := Ari_102.FiniteRenaming.move_exceptional_integer_1 (I ∪ J)
    have h_loc_1315 : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [smul_step]
      exact NumberFieldTopology.generated_sublattice_map _ (fun S hS => action_mem_configuration_subspaces hf ho hS)
        (NumberFieldTopology.generated_sublattice_mono_1 (residue_model_set_mono Finset.subset_union_right) (h_le_6852 a))
    have huF : h.type_a_weight_parity_condition (g • q) := by
      refine ⟨(h_loc_17049.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (smul_step g q a).symm⟩
      · rw [smul_step]
        exact (h_loc_17049.2 a).arithmeticAction_1 g
    have h_le_57 : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' h_le_57 y' (g • q) h_loc_21706 huF h_arg_6484 h_loc_1315
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end com_125.Field.ContinuousGaloisActions
