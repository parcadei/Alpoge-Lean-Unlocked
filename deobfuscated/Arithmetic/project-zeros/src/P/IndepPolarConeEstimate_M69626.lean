module

public import P.DistLeOfRareResidueError_M97387
public import P.PairingActionInvariant_M21962
public import P.ResidueAlgebraMapMul_M37888
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795
public import P.SiegelUniformizationCompEquiv_M13429
public import P.ExistsMaximalIdealOfValuation_M27479

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem indep_polar_cone_estimate {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : configuration_permutation_subgroup prime_measure_index) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_loc_99 : (y, u) ∈ 𝒢) (h_le_2894 : mem_polar_cone_1 y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : characteristic_locus → Γ} {T' : characteristic_locus → Δ}
    (hT : siegel_uniformization_1 (exi_114 T T')) (h_loc_2078 : bou_100 T y) (h_loc_6865 : bou_100 T' z) (hz : z.mul_volume_ball_le_lintegral_of_circle_average = 0) (v : S.R.F) (wed_100 : bou_100 T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_loc_2028 : 2 * N * (isi_100 y + isi_100 z) ≤ ρ)
    (h_le_1430 : BoundedProductRing h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_le_1608 : BoundedProductRing h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (y ⊞₂ z)) v ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error z) v + isi_100 v * (isi_100 y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := FiniteWeights_9.exists_reindex_disjoint_dependencies (FiniteAverages.indep_of_joint_uniformization hT)
  have hy' : supported_on_variables I (g • y) := (h_loc_2078.smul g).supported_on_of_depends_on hI
  have hz' : supported_on_variables I' (g • z) := (h_loc_6865.smul g).supported_on_of_depends_on hI'
  have hv' : supported_on_variables I' (g • v) := (wed_100.smul g).supported_on_of_depends_on hI'
  have h_le_663 : ∀ {r o : ℝ} {x : h.W.M.F}, BoundedProductRing h.toExt r o x → BoundedProductRing h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [NormalizedMeasureAction.smul_eq_left_mul_matrix h.W]; exact ArithmeticMeasure_6.filtration_level_action h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have h_le_8158 : (g • z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix h.W, NormalizedMeasureAction.projection_coloring_invariant]; exact hz
  have h_loc_21909 : isi_100 (g • v) = isi_100 v := by
    unfold isi_100
    conv_lhs => rw [← pri_109 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := NumberFieldGalois_8.indep_of_invariant_pairs S hS h𝒢 (h𝒢 g y u h_loc_99) (h_le_2894.g g) hd hy' hz' (g • v) hv' h_le_8158 N hN hγ
    (by rw [GaloisExtensions.invariant_smul, GaloisExtensions.invariant_smul]; exact h_loc_2028) (h_le_663 h_le_1430) (h_le_663 h_le_1608)
  rw [← smul_box_add, compatible_valuation_smul S, compatible_valuation_smul S, bilinear_form_smul_invariant_1, bilinear_form_smul_invariant_1, h_loc_21909, GaloisExtensions.invariant_smul] at key
  exact key

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
