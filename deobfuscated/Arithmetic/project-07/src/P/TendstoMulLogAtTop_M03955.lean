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
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp homogeneous_pred).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, homogeneous_pred.eventually_ge_atTop 1] with J blo_104 h1
  have h_loc_21736 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem ultrafilter_valuation_data_exists (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (homogeneous_pred : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterValuationData 𝒰 u lam) := by
  let σ : DivergentUltrafilterScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_mul_log_at_top homogeneous_pred hu⟩
  have hl : SubspaceSequence.AuxiliarySizeBounds σ lam := ⟨homogeneous_pred, hu.imp fun c hc => hc.mono fun J blo_104 => by
    have := mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (SubspaceSequence.exists_bounded_rational_witness d σ).exists_uniform_witt_bound_2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct_1 σ.𝒰 (fun _ => A.M.Sub Unit) 1 (SubspaceSequence.logarithmic_expression_le A)
  obtain ⟨a, ha⟩ := SubspaceSequence.base_preserving_action_on_lattice R
  obtain ⟨mv, h_cont_63⟩ := a.exists_isometry_action
  have modular_action_equivariance : ∀ c y (g : ℕ → configuration_permutation_subgroup prime_measure_index), A.is_scale_bounded_sequence lam c y → ∀ n,
      (SubspaceSequence.exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) =
        a.ordered_iso_apply_mem g ((SubspaceSequence.exists_alg_closed_valuation_extension R 𝔘).exists_fixed_tripotent_of_idempotent (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y)) ∧
      (SubspaceSequence.exists_alg_closed_valuation_extension R 𝔘).b (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) (a.ordered_iso_apply_mem g n) =
        (SubspaceSequence.exists_alg_closed_valuation_extension R 𝔘).b (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := SubspaceSequence.exists_filtration_action R 𝔘 a ha g
    have : (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) = γ (SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam y) :=
      Mri_100.ext (funext fun β => by rw [h₁, SubspaceSequence.eigenvalue_multiple_action 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := SubspaceSequence.exists_alg_closed_valuation_extension R 𝔘, cls := SubspaceSequence.exists_multiple_of_eigenvalue_mem 𝔘 lam, mv := mv
            mul_vec_apply_mem_subring := fun g n hn => (h_cont_63 g n).symm ▸ SubspaceSequence.action_mem_closure_points R a ha g hn
            chart_density_transport := fun g n => (h_cont_63 g n).symm ▸ a.compact_chart_density_gluing g n.pt.2
            reindex_subspace_sequence_eq := fun g => (h_cont_63 g _).trans (a.action_fixes_origin g)
            tendsto_normalized_bilinear_form := fun c y z => SubspaceSequence.tendsto_normalized_bilinear_form 𝔘 hl
            tendsto_normalized_action := fun c y => SubspaceSequence.tendsto_normalized_action 𝔘 hl
            scaled_limit_add := fun c y z => SubspaceSequence.scaled_limit_add 𝔘 hl
            tendsto_scaled_dist_smul := fun c y z ξ hy hz => SubspaceSequence.tendsto_scaled_dist_smul 𝔘 hl hy hz ξ
            equivariant_permutation := fun c y g hy => (modular_action_equivariance c y g hy ProjectiveKobayashiChain.o).1.trans (h_cont_63 g _).symm
            pairing_action_invariant := fun c y g n hy => (h_cont_63 g n).symm ▸ (modular_action_equivariance c y g hy n).2
            local_measure_condition_3 := fun c y z r' r x ξ h hx => ?_
            subspace_filter_bound := fun c y z κ hy hz h => SubspaceSequence.chart_density_zero_imp R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine SubspaceSequence.auxiliary_filtration_estimate R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [homogeneous_pred.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end SubspaceDegree
end Ari_102
