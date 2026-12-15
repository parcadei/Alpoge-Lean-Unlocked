module

public import P.ExistsSubsetShiftOfNormLe_M59858
import P.ContDiffClmApplyOfContDiff_M70859

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
theorem valuation_bound_of_log_gap (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) z (α γ : σ) w (𝔭 : PadicComplexValuation), α ≠ γ →
    R.prime_residue_bounds Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.AffineRelationSystem R →
    weight_vector_condition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ residue_subspace_element, R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (isi_100 (S.K Z w) ^ 2 - (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valuation_estimate_of_local_coordinates.modular_matrix_entry 𝔭 x (S.valuation_estimate_of_local_coordinates.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 eva_108 int_109 hz h_prime_4 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
    linarith [Real.log_nonneg blo_104]
  set m := paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendsto_approx_self (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * isi_100 (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, mab_100, quadratic_form_comparison⟩ := FiniteWeights_8.con_101 (S := S) hn eva_108 int_109 hz' h_prime_4 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) quadratic_form_comparison⟩

private theorem bounded_integral_triple {x y z : S.A.M.F} (hx : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration x ρ) (hy : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration y ρ)
    (hz : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration z ρ) (v : Fin 3) : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem SubmoduleLimitModel.scaled_pair_sum {x : S.root_coroot_span} {y} (h : S.SubmoduleLimitModel y x) (i : ℕ) : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem integral_spanning_family {x y z u v w : S.root_coroot_span} {x' y' z' u' v' w'} (hx : S.SubmoduleLimitModel x' x) (hy : S.SubmoduleLimitModel y' y)
    (hz : S.SubmoduleLimitModel z' z) (hu : S.SubmoduleLimitModel u' u) (wed_100 : S.SubmoduleLimitModel v' v) (hw : S.SubmoduleLimitModel w' w) (i : ℕ) :
    MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i - MetricCone.isi_100 (S.exi_200 (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i ≤
      MetricCone.isi_100 (x' i) / S.lam i + MetricCone.isi_100 (y' i) / S.lam i + MetricCone.isi_100 (z' i) / S.lam i := by
  have exists_eval_growth_lipschitz := affine_pair_dist S.A.mass integral_block_form_injective (S.bounded_integral_triple (SubmoduleLimitModel.scaled_pair_sum S hx i) (SubmoduleLimitModel.scaled_pair_sum S hy i) (SubmoduleLimitModel.scaled_pair_sum S hz i))
    (S.bounded_integral_triple (SubmoduleLimitModel.scaled_pair_sum S hu i) (SubmoduleLimitModel.scaled_pair_sum S wed_100 i) (SubmoduleLimitModel.scaled_pair_sum S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at exists_eval_growth_lipschitz
  have exi_200 := dist_triangle (S.exi_200 (x' i) (y' i) (z' i)) (S.exi_200 (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 exi_200).trans exists_eval_growth_lipschitz.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right exists_eval_growth_lipschitz.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_normalized_ultralimit {x y z : S.root_coroot_span} {x' y' z'} (hx : S.SubmoduleLimitModel x' x) (hy : S.SubmoduleLimitModel y' y) (hz : S.SubmoduleLimitModel z' z) :
    Tendsto (fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (exists_pointwise_ultrafilter_limit R.U fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit hx).1.add (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit hy).1).add (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit hz).1
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := MetricCone.isi_100 x + MetricCone.isi_100 y + MetricCone.isi_100 z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (MetricCone.matrix_norm_nonneg _) (Nat.cast_nonneg _))]
  exact (integral_spanning_family hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem metric_cone_ultralimit_eq {x y z u v w : S.root_coroot_span} {x' y' z' u' v' w'} (hx : S.SubmoduleLimitModel x' x) (hy : S.SubmoduleLimitModel y' y)
    (hz : S.SubmoduleLimitModel z' z) (hu : S.SubmoduleLimitModel u' u) (wed_100 : S.SubmoduleLimitModel v' v) (hw : S.SubmoduleLimitModel w' w) :
    (exists_pointwise_ultrafilter_limit R.U fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i) -
      (exists_pointwise_ultrafilter_limit R.U fun i => MetricCone.isi_100 (S.exi_200 (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_normalized_ultralimit hx hy hz).sub (tendsto_normalized_ultralimit hu wed_100 hw))
    (((SubmoduleLimitModel.tendsto_dist_lift hx hu).add (SubmoduleLimitModel.tendsto_dist_lift hy wed_100)).add (SubmoduleLimitModel.tendsto_dist_lift hz hw))
    fun i => (integral_spanning_family hx hy hz hu wed_100 hw i).1

theorem tendsto_scaled_relation {x y z : S.X} {x' y' z'} (hx : S.SubmoduleLimitModel x' x.1) (hy : S.SubmoduleLimitModel y' y.1) (hz : S.SubmoduleLimitModel z' z.1) :
    Tendsto (fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.rel_101 x y z)) := by
  have le := metric_cone_ultralimit_eq hx hy hz (S.rep_limit_model x) (S.rep_limit_model y) (S.rep_limit_model z)
  have ge := metric_cone_ultralimit_eq (S.rep_limit_model x) (S.rep_limit_model y) (S.rep_limit_model z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [rel_101, le_antisymm ge le]
  exact tendsto_normalized_ultralimit hx hy hz
theorem relation_witness_lipschitz (x y z x' y' z' : S.X) : S.rel_101 x y z - S.rel_101 x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  metric_cone_ultralimit_eq (S.rep_limit_model x) (S.rep_limit_model y) (S.rep_limit_model z) (S.rep_limit_model x') (S.rep_limit_model y') (S.rep_limit_model z')
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
