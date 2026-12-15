module
public import P.CompactChartDensityGluing_M69642
import P.AuxiliaryFiltrationEstimate_M33273

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem tendsto_mul_log_at_top {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (homogeneous_pred : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp homogeneous_pred).atTop_div_const pos)
  filter_upwards [hc, homogeneous_pred.eventually_ge_atTop 1] with J blo_104 h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    blo_104.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem ultrafilter_valuation_data_exists (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (homogeneous_pred : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterValuationData 𝒰 u lam) := by
  let σ : DivergentUltrafilterScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_mul_log_at_top homogeneous_pred hu⟩
  have hl : SubspaceSequence.AuxiliarySizeBounds σ lam := ⟨homogeneous_pred, hu.imp fun c hc => hc.mono fun J blo_104 =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨CanonicalAnticommutationRelations⟩ := (SubspaceSequence.exists_bounded_rational_witness d σ).exists_uniform_witt_bound_2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct_1 σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := SubspaceSequence.base_preserving_action_on_lattice CanonicalAnticommutationRelations
  obtain ⟨mv, h_cont_63⟩ := a.exists_isometry_action
  have exists_full_root_presentation : ∀ (g : ℕ → configuration_permutation_subgroup prime_measure_index) (c : ℕ) (y : ℕ → A.M.F), A.is_scale_bounded_sequence lam c y → ∀ n,
      (SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).exists_fixed_tripotent_of_idempotent (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) =
          a.ordered_iso_apply_mem g ((SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).exists_fixed_tripotent_of_idempotent (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y)) ∧
        (SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).b (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) (a.ordered_iso_apply_mem g n) =
          (SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).b (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, h_mem_1036, exists_square_parameter_configuration, -, hnb⟩ := SubspaceSequence.exists_filtration_action CanonicalAnticommutationRelations 𝔘 a ha g
    have e : SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam (fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) = γ (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y) := by
      ext β
      rw [SubspaceSequence.eigenvalue_multiple_action 𝔘 hl hy g h_mem_1036 β, exists_square_parameter_configuration]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘
    cls := SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam
    mv := mv
    mul_vec_apply_mem_subring := fun g n hn => (congrArg (· ∈ (SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).B) (h_cont_63 g n)).mpr (SubspaceSequence.action_mem_closure_points CanonicalAnticommutationRelations a ha g hn)
    chart_density_transport := fun g n => (congrArg (SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).compact_chart_density_gluing (h_cont_63 g n)).trans (a.compact_chart_density_gluing g n.pt.2)
    reindex_subspace_sequence_eq := fun g => (h_cont_63 g _).trans (a.action_fixes_origin g)
    tendsto_normalized_bilinear_form := fun _ _ _ hy hz => SubspaceSequence.tendsto_normalized_bilinear_form 𝔘 hl hy hz
    tendsto_normalized_action := fun _ _ hy => SubspaceSequence.tendsto_normalized_action 𝔘 hl hy
    scaled_limit_add := fun _ _ _ hy hz => SubspaceSequence.scaled_limit_add 𝔘 hl hy hz
    tendsto_scaled_dist_smul := fun _ _ _ ξ hy hz => SubspaceSequence.tendsto_scaled_dist_smul 𝔘 hl hy hz ξ
    equivariant_permutation := fun c y g hy => (exists_full_root_presentation g c y hy ProjectiveKobayashiChain.o).1.trans (h_cont_63 g _).symm
    pairing_action_invariant := fun c y g n hy => (congrArg ((SubspaceSequence.exists_alg_closed_valuation_extension CanonicalAnticommutationRelations 𝔘).b _) (h_cont_63 g n)).trans (exists_full_root_presentation g c y hy n).2
    local_measure_condition_3 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.local_factor_congruence.mono fun J blo_104 => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 blo_104)).symm)
      refine (SubspaceSequence.auxiliary_filtration_estimate CanonicalAnticommutationRelations 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    subspace_filter_bound := fun _ _ _ κ hy hz h n hn h0 =>
      SubspaceSequence.chart_density_zero_imp CanonicalAnticommutationRelations 𝔘 hl hy hz (h.mono fun J blo_104 => blo_104.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end SubspaceDegree
end Ari_102
