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
      𝔭.depth R * (isi_100 (S.K Z w) ^ 2 - (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) -
          paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valuation_estimate_of_local_coordinates.modular_matrix_entry 𝔭 x (S.valuation_estimate_of_local_coordinates.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 eva_108 int_109 hz h_prime_4 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UltrafilterScale.index_tendsto_at_top.eventually_ge_atTop 1] with i hi blo_104
    linarith [Real.log_nonneg blo_104]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) -
      paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) -
      paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)))).sqrt
  have mollify_support_and_fderiv : Tendsto (fun k : ℕ => 𝔭.depth R * ((paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) -
      paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) -
      paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (mollify_support_and_fderiv.eventually (gt_mem_nhds
      e2))).exists
  have tendsto_coeff_sum_smul : Tendsto (fun a => dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.tendsto_approx_self (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) *
      isi_100 (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((tendsto_coeff_sum_smul.const_mul ((k : ℝ) + 3)).mul_const (isi_100 (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((tendsto_coeff_sum_smul.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := FiniteWeights_8.con_101 (S := S) hn eva_108 int_109 hz' h_prime_4 hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem exists_bounded_filtration_of_limit_model {x : S.root_coroot_span} {y : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) (i : ℕ) : ∃ ρ,
    weighted_atlas_transform.is_bounded_integral_filtration (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem bounded_filtration_comparison {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration a ρ) (hb : ∃ ρ,
    weighted_atlas_transform.is_bounded_integral_filtration b ρ)
    (hc : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration c ρ) (ha' : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration a' ρ) (hb' : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration b' ρ)
    (hc' : ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    MetricCone.isi_100 (S.exi_200 a b c) / l - MetricCone.isi_100 (S.exi_200 a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    MetricCone.isi_100 (S.exi_200 a b c) / l ≤ MetricCone.isi_100 a / l + MetricCone.isi_100 b / l + MetricCone.isi_100 c / l := by
  have h_le_2776 : ∀ {u v t : S.A.M.F}, (∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration u ρ) → (∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration v ρ) → (∃ ρ,
      weighted_atlas_transform.is_bounded_integral_filtration t ρ) →
      ∀ e : Fin 3, ∃ ρ, weighted_atlas_transform.is_bounded_integral_filtration (![u, v, t] e) ρ := fun hu wed_100 ht e => by
    fin_cases e
    exacts [hu, wed_100, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := affine_pair_dist S.A.mass integral_block_form_injective (h_le_2776 ha hb hc) (h_le_2776 ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have exi_200 := dist_triangle (affine_pair_value S.A.mass (integral_block_form ℚ) ![a, b, c] (0, 1)) (affine_pair_value S.A.mass (integral_block_form ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [MetricCone.isi_100, ResidueDerivationData.exi_200]
  linarith

theorem tendsto_scaled_relation {x y z : S.X} {x' y' z'} (hx : S.SubmoduleLimitModel x' x.1) (hy : S.SubmoduleLimitModel y' y.1) (hz : S.SubmoduleLimitModel z'
    z.1) :
    Tendsto (fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.rel_101 x y z)) := by
  set f := fun i => MetricCone.isi_100 (S.exi_200 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have exists_add_hom_ne_zero_on_family : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have mul_mem_both := fun (u : S.X) i => S.exists_bounded_filtration_of_limit_model (S.rep_limit_model u) i
  have exi_138 : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (MetricCone.isi_100 x.1 + 1) + (MetricCone.isi_100 y.1 + 1) +
      (MetricCone.isi_100 z.1 + 1) := by
    filter_upwards [(SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit (S.rep_limit_model x)).1.eventually_le_const (lt_add_one _),
      (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit (S.rep_limit_model y)).1.eventually_le_const (lt_add_one _),
      (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit (S.rep_limit_model z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (matrix_norm_nonneg _) (exists_add_hom_ne_zero_on_family i))]
    have := (S.bounded_filtration_comparison (mul_mem_both x i) (mul_mem_both y i) (mul_mem_both z i) (mul_mem_both x i) (mul_mem_both y i) (mul_mem_both z i) (exists_add_hom_ne_zero_on_family i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.rel_101 x y z)) := tendsto_ultrafilter_of_bounded_1 R.U exi_138
  have field_tower_derivation_property_of_uniformity : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((SubmoduleLimitModel.tendsto_dist_lift hx (S.rep_limit_model x)).add (SubmoduleLimitModel.tendsto_dist_lift hy (S.rep_limit_model y))).add
      (SubmoduleLimitModel.tendsto_dist_lift hz (S.rep_limit_model z))
  have mab_100 : Tendsto (fun i => MetricCone.isi_100 (S.exi_200 (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) field_tower_derivation_property_of_uniformity
    have up := (S.bounded_filtration_comparison (S.exists_bounded_filtration_of_limit_model hx i) (S.exists_bounded_filtration_of_limit_model hy i) (S.exists_bounded_filtration_of_limit_model hz i) (mul_mem_both x i) (mul_mem_both y
        i) (mul_mem_both z i)
      (exists_add_hom_ne_zero_on_family i)).1
    have down := (S.bounded_filtration_comparison (mul_mem_both x i) (mul_mem_both y i) (mul_mem_both z i) (S.exists_bounded_filtration_of_limit_model hx i) (S.exists_bounded_filtration_of_limit_model hy i)
        (S.exists_bounded_filtration_of_limit_model hz i)
      (exists_add_hom_ne_zero_on_family i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using mab_100.add lim
theorem relation_witness_lipschitz (x y z x' y' z' : S.X) : S.rel_101 x y z - S.rel_101 x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have exists_add_hom_ne_zero_on_family : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have mul_mem_both := fun (u : S.X) i => S.exists_bounded_filtration_of_limit_model (S.rep_limit_model u) i
  have field_tower_derivation_property_of_uniformity := ((SubmoduleLimitModel.tendsto_dist_lift (S.rep_limit_model x) (S.rep_limit_model x')).add (SubmoduleLimitModel.tendsto_dist_lift (S.rep_limit_model y)
    (S.rep_limit_model y'))).add (SubmoduleLimitModel.tendsto_dist_lift (S.rep_limit_model z) (S.rep_limit_model z'))
  exact le_of_tendsto_of_tendsto' ((S.tendsto_scaled_relation (S.rep_limit_model x) (S.rep_limit_model y) (S.rep_limit_model z)).sub
    (S.tendsto_scaled_relation (S.rep_limit_model x') (S.rep_limit_model y') (S.rep_limit_model z'))) field_tower_derivation_property_of_uniformity fun i =>
    (S.bounded_filtration_comparison (mul_mem_both x i) (mul_mem_both y i) (mul_mem_both z i) (mul_mem_both x' i) (mul_mem_both y' i) (mul_mem_both z' i) (exists_add_hom_ne_zero_on_family i)).1
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
