module

public import P.ExtremalGrowthParameter_M95702

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialMeasures_2
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem local_test_dist_bound (s : OnePoint K) (z z' : M.F) (ξ coordinate_values : TranscendentalParameter Λ M) :
    TranscendentalParameter.estimate_of_single_depth_weight s z ξ - TranscendentalParameter.estimate_of_single_depth_weight s z' coordinate_values ≤ dist z z' * isi_100 ξ + isi_100 z' * dist ξ coordinate_values := by
  linarith [TranscendentalParameter.weight_sub_le_dist_mul_sqrt ξ s z z', TranscendentalParameter.depth_weight_lipschitz_bound ξ coordinate_values s z']

theorem tendsto_single_depth_weight {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → TranscendentalParameter Λ M}
    {η : TranscendentalParameter Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => TranscendentalParameter.estimate_of_single_depth_weight s (z i) (ξ i)) l (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s y η)) := by
  have up : Tendsto (fun i => TranscendentalParameter.estimate_of_single_depth_weight s y η + (dist (z i) y * isi_100 (ξ i) + isi_100 y * dist (ξ i) η)) l
      (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s y η + (dist y y * isi_100 η + isi_100 y * dist η η))) := by
    unfold isi_100
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => TranscendentalParameter.estimate_of_single_depth_weight s y η - (dist y (z i) * isi_100 η + isi_100 (z i) * dist η (ξ i))) l
      (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s y η - (dist y y * isi_100 η + isi_100 y * dist η η))) := by
    unfold isi_100
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [local_test_dist_bound s y (z i) η (ξ i)]) fun i => by linarith [local_test_dist_bound s (z i) y (ξ i) η]

theorem tendsto_bilinear_form_1 {α X : Type*} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) l (𝓝 (matrix_family_bilinear_form a b)) := by
  unfold matrix_family_bilinear_form isi_100
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → TranscendentalParameter Λ M}

theorem cauchy_of_extremal_pointwise_limit (H : ∀ n, TranscendentalParameter.ExtremalGrowthParameter N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v wed_100 =>
      ((hz v wed_100).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v wed_100).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).dist_le_of_approx_minimizers (H m.2)) sum)

theorem extremal_of_tendsto (H : ∀ n, TranscendentalParameter.ExtremalGrowthParameter N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : TranscendentalParameter Λ M} (hg : Tendsto h atTop (𝓝 g)) : TranscendentalParameter.ExtremalGrowthParameter N y g := by
  have le : ∀ ξ : TranscendentalParameter Λ M, ξ.transcendental_parameter_condition → TranscendentalParameter.PolynomialGrowthFiltration N y ξ ≤ matrix_family_bilinear_form ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v wed_100 =>
      tendsto_single_depth_weight v (hz v wed_100) tendsto_const_nhds).sub_const ξ.coefficient_bound_of_algebraic_independence) (tendsto_bilinear_form_1 tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).coefficient_bound_of_algebraic_independence) atTop (𝓝 (∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y v) g - matrix_family_bilinear_form g g)) := by
    refine ((tendsto_finsetSum N fun v wed_100 => tendsto_single_depth_weight v (hz v wed_100) hg).sub (tendsto_bilinear_form_1 hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [TranscendentalParameter.PolynomialGrowthFiltration] at this
    rw [pairing_self_eq_norm_sq]
    linarith
  have Dg : Tendsto (fun n => (h n).ideal_tuple_condition) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y v) g - matrix_family_bilinear_form g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have eventually_rank_ge := (g.ideal_tuple_le_liminf h hg).trans_eq Dg.liminf_eq
  have fin : g.transcendental_parameter_condition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top eventually_rank_ge
  have index_le_of_coeff_not_dvd : g.coefficient_bound_of_algebraic_independence ≤ ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y v) g - matrix_family_bilinear_form g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) eventually_rank_ge
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (pairing_self_eq_norm_sq g)) ?_⟩
  rw [TranscendentalParameter.PolynomialGrowthFiltration, ← pairing_self_eq_norm_sq]
  linarith

omit [Infinite K] in
theorem lift_mem_polynomial_cone (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem up_zero (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem orbit_scale_recurrence (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [ThresholdIndexedPath.Q, pow_succ']

omit [Infinite K] in
theorem specialization_injective_1 (f : ℕ) : Function.Injective (Λ.coordinate_derivative_of_simple_root f) := Function.LeftInverse.injective (Λ.up_specialization f)

theorem finite_fiber_lift (f : ℕ) (ξ : TranscendentalParameter Λ M) (s : OnePoint K) : (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).exi_113 s = ξ.exi_113 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [up_zero, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', TranscendentalParameter.finite_fiber_shift_eq, ih, lift_mem_polynomial_cone f]

theorem orbit_parameter_estimate (f : ℕ) (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (x : M.F) :
    matrix_family_bilinear_form (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] η) = matrix_family_bilinear_form ξ η ∧ (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).ideal_tuple_condition = Λ.Q f * ξ.ideal_tuple_condition ∧
      TranscendentalParameter.estimate_of_single_depth_weight s (Λ.Q f • x) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) = Λ.Q f * TranscendentalParameter.estimate_of_single_depth_weight (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [ThresholdIndexedPath.Q, up_zero]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := TranscendentalParameter.depth_weight_frobenius_scaling (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', orbit_scale_recurrence, mul_smul, lift_mem_polynomial_cone f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem growth_filtration_insert {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : TranscendentalParameter Λ M) :
    TranscendentalParameter.PolynomialGrowthFiltration (insert s N) y' ξ = TranscendentalParameter.estimate_of_single_depth_weight s (y' s) ξ + TranscendentalParameter.PolynomialGrowthFiltration N y ξ := by
  rw [TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_insert hs, Finset.sum_congr rfl fun v wed_100 => congrArg (TranscendentalParameter.estimate_of_single_depth_weight v · ξ) (e v wed_100),
    add_sub_assoc]

theorem growth_filtration_frobenius_iterate (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : TranscendentalParameter Λ M) :
    TranscendentalParameter.PolynomialGrowthFiltration (N.image (Λ.coordinate_derivative_of_simple_root f)) (fun v => Λ.Q f • y (Λ.up f v)) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) = Λ.Q f * TranscendentalParameter.PolynomialGrowthFiltration N y ξ := by
  have con := fun s x => (orbit_parameter_estimate f ξ ξ s x).2.2
  simp only [TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.coefficient_bound_of_algebraic_independence, (orbit_parameter_estimate f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (specialization_injective_1 f).injOn, ThresholdIndexedPath.up_specialization, mul_sub, Finset.mul_sum]

theorem extremal_growth_of_frobenius (f : ℕ) {g : TranscendentalParameter Λ M}
    (H : TranscendentalParameter.ExtremalGrowthParameter (N.image (Λ.coordinate_derivative_of_simple_root f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] g)) :
    TranscendentalParameter.ExtremalGrowthParameter N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.re_quadratic_form_pos f
  have spec := fun ξ η : TranscendentalParameter Λ M => orbit_parameter_estimate f ξ η OnePoint.infty 0
  have fin : ∀ ξ : TranscendentalParameter Λ M, (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).transcendental_parameter_condition ↔ ξ.transcendental_parameter_condition := fun ξ => by
    simp [TranscendentalParameter.transcendental_parameter_condition, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.re_quadratic_form_pos f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.re_quadratic_form_pos f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [growth_filtration_frobenius_iterate, matrix_family_bilinear_form_smul_right, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [TranscendentalParameter.polynomial_growth_smul, growth_filtration_frobenius_iterate, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant, (spec g g).1, pairing_self_eq_norm_sq, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end PolynomialMeasures_2
end weighted_atlas_transform
end Ari_102
