module
public import P.FieldRangeLeOfRatiosGenerate_M38207
public import P.ExistsBoundedCounterexampleCondition_M60024

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

theorem PadicComplexValuation.AffineRelationSystem.tendsto_log_ratio_and_depth_nonneg {R : UltrafilterScale} {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (UltrafilterScale.finite_family_count_condition.tendsto_log_ratio_and_nonneg h.2.1).1

theorem PadicComplexValuation.AffineRelationSystem.eventually_log_pos {R : UltrafilterScale} {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem scale_tendsto_at_top_1 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_at_top_1.mono_left R.hU)

theorem eventually_one_le_scales : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.scale_tendsto_at_top_1.eventually_ge_atTop 1).and (R.index_tendsto_at_top.eventually_ge_atTop 1)

theorem tendsto_normalized_scale_ratio {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((PadicComplexValuation.AffineRelationSystem.tendsto_log_ratio_and_depth_nonneg h).mul hf).congr' ?_
  filter_upwards [PadicComplexValuation.AffineRelationSystem.eventually_log_pos h, S.eventually_one_le_scales] with i hu ⟨hl, blo_104⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_normalized_log_ratio {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (PadicComplexValuation.AffineRelationSystem.tendsto_log_ratio_and_depth_nonneg h) hd.ne').congr' ?_
  filter_upwards [PadicComplexValuation.AffineRelationSystem.eventually_log_pos h, S.eventually_one_le_scales] with i hu ⟨hl, blo_104⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem SubmoduleLimitModel.tendsto_integral_of_submodule {x : S.X} {y} (h : S.SubmoduleLimitModel y x.1) :
    Tendsto (fun i => MetricCone.isi_100 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (isi_100 x)) :=
  (ResidueDerivationData.SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit h).1

theorem SubmoduleLimitModel.tendsto_scaled_dist_1 {x z : S.X} {y y'} (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  ResidueDerivationData.SubmoduleLimitModel.tendsto_dist_lift h h'

theorem exists_bounded_height_family {a : ℝ≥0} {x : S.X} (hx : x ∈ S.derivation_coordinate_valuation a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.SubmoduleLimitModel y x.1 ∧ S.ht y = S.D x ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.filtration_bound_of_weight hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem prime_weight_mem_filtration (a : ℝ≥0) (x : S.X) : S.prime_weight_bound_of_uniform_estimate a x ∈ S.derivation_coordinate_valuation (2 * a) :=
  S.comparison_mem_double_radius a x.1 x.2

namespace HadamardAction.EquivariantRadialContraction
variable {v : S.HadamardAction} (h : v.EquivariantRadialContraction)
include h

theorem modular_matrix_entry_zero (p : v.B) : v.modular_matrix_entry 0 p = 0 := by
  have h₀ := h.bound_smul 0 0 p
  rwa [MetricConeWithPairing.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem matrix_entry_sub_le (x y : S.X) (p q : v.B) :
    v.modular_matrix_entry x p - v.modular_matrix_entry y q ≤ dist x y * dist p (v.ν 0) + isi_100 y * dist p q := by
  have h₁ := h.abs_sub_le_mul_dist x y p (v.ν 0)
  have h₂ := h.abs_sub_le_mul_dist y 0 p q
  rw [h.busemann_basepoint_eq_zero, h.busemann_basepoint_eq_zero] at h₁
  rw [modular_matrix_entry_zero h, modular_matrix_entry_zero h] at h₂
  linarith

theorem tendsto_normalized_local_pairing {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.modular_matrix_entry (x a) (p a)) l (𝓝 (v.modular_matrix_entry x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.modular_matrix_entry x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + isi_100 (x a) * dist p₀ (p a))) l (𝓝 (v.modular_matrix_entry x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.modular_matrix_entry x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have height_linear_forms_le : Tendsto (fun a => v.modular_matrix_entry x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + isi_100 x₀ * dist (p a) p₀)) l (𝓝 (v.modular_matrix_entry x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.modular_matrix_entry x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo height_linear_forms_le (fun a => ?_) (fun a => ?_)
  · have := matrix_entry_sub_le h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := matrix_entry_sub_le h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem continuous_nu : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.dist_map_le_1 x y).continuous

theorem tendsto_scaled_matrix_entry (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate a y) (v.ν (ξ • S.prime_weight_bound_of_uniform_estimate a z))) atTop (𝓝 (v.modular_matrix_entry y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (MetricConeWithPairing.dist_smul_smul ξ a b).le).continuous
  exact tendsto_normalized_local_pairing h (S.tendsto_approx_self y)
    (((continuous_nu h).comp hs).tendsto z |>.comp (S.tendsto_approx_self z))
end HadamardAction.EquivariantRadialContraction
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
