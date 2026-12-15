module
public import P.PolynomialExpressionBoundMapOfMonomial_M76271
public import P.TendstoNormalizedDepthWeight_M17947

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem h_arg_9408.step_constant_on_left {L : Type*} [CompleteValuedLattice L] {x : Mri_100 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  obtain ⟨b, hb, hba⟩ := Mri_100.exists_left_step_eq hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem le_sqrt_of_quadratic_bound {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem cofinite_one_point_ne_bot [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace FixedPairDecomposition

def decomposition_of_finite_step_range (y : M.F) (hy : (Set.range y.step).Finite) : FixedPairDecomposition M where
  step a := SaturatedSiegelFamilyData.const (y.step a)
  fin := (hy.image SaturatedSiegelFamilyData.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedSiegelFamilyData.const_condition_and_bound _).1
  anti _ _ h _ := submodule_family_sum_mono fun _ => y.anti h
  left a := (h_arg_9408.step_constant_on_left hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (Mri_100.exists_bound_of_finite_step_range hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (Mri_100.exists_bound_of_finite_step_range hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem constant_fiber_apply (y : M.F) (hy) (p : K × K) : (decomposition_of_finite_step_range y hy).exi_113 p = y :=
  Mri_100.ext <| funext fun a => (IsCompleteFiltration.step_eq_1 _ a).trans (SaturatedSiegelFamilyData.const_fiber _ _)

theorem constant_residue_data (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (decomposition_of_finite_step_range y hy).exists_glued_residue_data g hg q = coordinate_filtration fun _ => y :=
  Mri_100.ext <| funext fun a =>
    (IsCompleteFiltration.step_eq_1 _ a).trans ((SaturatedSiegelFamilyData.glue_const _ hg q).trans (IsCompleteFiltration.step_eq_1 (complete_filtration_sum _) a).symm)

variable (c : FixedPairDecomposition M)

theorem fib_105 {p : K × K} (hp : p ≠ 0) : isi_100 (c.exi_113 p) = √(c.integral_constant_2 c) := by
  have h := (fiber_model_monotone (M := M) hp).scaled_self_pairing_eq_norm_sq (c := c) (x := c.exi_113 p) fun a => by
    rw [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  rw [← one_mul (c.integral_constant_2 c), h, Real.sqrt_sq (matrix_norm_nonneg _)]

theorem abs_difference_le_norm_mul_dist (z z' : M.F) (s : OnePoint K) :
    matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s)) - matrix_family_bilinear_form z' (c.exi_113 (field_range_le_of_ratios_generate s)) ≤ √(c.integral_constant_2 c) * dist z z' := by
  rw [matrix_family_pairing_comm z, matrix_family_pairing_comm z', ← c.fib_105 (one_point_factor_ne_zero s)]
  exact pairing_sub_le_dist_mul_norm _ _ _

variable [Infinite K]

theorem tendsto_pairing_one_point (y : M.F) (hy) : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form y (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite
    (𝓝 ((decomposition_of_finite_step_range y hy).integral_constant_2 c)) :=
  (FixedPairDecomposition.tendsto_pairing_cofinite (decomposition_of_finite_step_range y hy) c).congr fun s => by rw [constant_fiber_apply]

theorem fiber_pairing_bound (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r) := by
  have := cofinite_one_point_ne_bot (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.integral_constant_2 c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := Mri_100.exists_finite_step_approximation z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s)) - matrix_family_bilinear_form y (c.exi_113 (field_range_le_of_ratios_generate s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.abs_difference_le_norm_mul_dist z y s, dist_comm z y ▸ c.abs_difference_le_norm_mul_dist y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.integral_constant_2 c)])
  refine ⟨_, image_mem_map ((c.tendsto_pairing_one_point y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s)) - matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem mul_le_residue_pairing {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ matrix_family_bilinear_form (c.exists_glued_residue_data g hg q) (coordinate_filtration fun _ => z) := by
  have := cofinite_one_point_ne_bot (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.integral_constant_2 c) + isi_100 (c.exists_glued_residue_data g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (matrix_norm_nonneg _) (Real.sqrt_nonneg _))
  refine le_sqrt_of_quadratic_bound (C := (q : ℝ) * √(c.integral_constant_2 c) + isi_100 (c.exists_glued_residue_data g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := Mri_100.exists_finite_step_approximation z hδ
  have e₀ := (glued_model_monotone hg q).scaled_pairing_le_bilinear_form (c := decomposition_of_finite_step_range y hy) (c' := c)
    (x := coordinate_filtration fun _ : Fin q => y) (y := c.exists_glued_residue_data g hg q) (fun a => by rw [← constant_residue_data y hy hg q, FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1])
    (fun a => by rw [FixedPairDecomposition.exists_glued_residue_data, IsCompleteFiltration.step_eq_1])
  rw [matrix_family_pairing_comm] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_pairing_one_point y hy)) fun s => c.abs_difference_le_norm_mul_dist z y s) hq
  have exists_continuous_polynomial_divided_difference : dist (coordinate_filtration fun _ : Fin q => y) (coordinate_filtration fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, coordinate_dist_sq_eq_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := pairing_sub_le_dist_mul_norm (c.exists_glued_residue_data g hg q) (coordinate_filtration fun _ : Fin q => y) (coordinate_filtration fun _ => z)
  rw [exists_continuous_polynomial_divided_difference] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end FixedPairDecomposition
end weighted_atlas_transform
end Ari_102
