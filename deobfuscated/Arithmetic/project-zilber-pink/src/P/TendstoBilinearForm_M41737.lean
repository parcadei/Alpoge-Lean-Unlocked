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
  have h₁ := TranscendentalParameter.weight_sub_le_dist_mul_sqrt ξ s z z'
  have h₂ := TranscendentalParameter.depth_weight_lipschitz_bound ξ coordinate_values s z'
  linarith

theorem tendsto_single_depth_weight {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → TranscendentalParameter Λ M}
    {η : TranscendentalParameter Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => TranscendentalParameter.estimate_of_single_depth_weight s (z i) (ξ i)) l (𝓝 (TranscendentalParameter.estimate_of_single_depth_weight s y η)) := by
  have derivation_eq_on_transcendence_basis : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have h_loc_4391 : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => isi_100 (z i)) l (𝓝 (isi_100 y)) := hz.dist tendsto_const_nhds
  have h_loc_21314 : Tendsto (fun i => isi_100 (ξ i)) l (𝓝 (isi_100 η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (isi_100 (ξ i) + isi_100 η) + (isi_100 (z i) + isi_100 y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (derivation_eq_on_transcendence_basis.mul (h_loc_21314.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul h_loc_4391)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := local_test_dist_bound s (z i) y (ξ i) η
  have b := local_test_dist_bound s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := matrix_norm_nonneg (ξ i)
  have := matrix_norm_nonneg η
  have := matrix_norm_nonneg (z i)
  have := matrix_norm_nonneg y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem tendsto_bilinear_form_1 {α X : Type*} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => matrix_family_bilinear_form (x i) (y i)) l (𝓝 (matrix_family_bilinear_form a b)) :=
      by
  unfold matrix_family_bilinear_form isi_100
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → TranscendentalParameter Λ M}

theorem cauchy_of_extremal_pointwise_limit (H : ∀ n, TranscendentalParameter.ExtremalGrowthParameter N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v wed_100 => tendsto_iff_dist_tendsto_zero.1 (hz v wed_100)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).dist_le_of_approx_minimizers (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem extremal_of_tendsto (H : ∀ n, TranscendentalParameter.ExtremalGrowthParameter N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : TranscendentalParameter Λ M} (hg : Tendsto h atTop (𝓝 g)) : TranscendentalParameter.ExtremalGrowthParameter N y g := by
  have hle : ∀ ξ : TranscendentalParameter Λ M, ξ.transcendental_parameter_condition → TranscendentalParameter.PolynomialGrowthFiltration N y ξ ≤ matrix_family_bilinear_form ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v wed_100 => tendsto_single_depth_weight v (hz v wed_100) tendsto_const_nhds).sub_const ξ.coefficient_bound_of_algebraic_independence)
      (tendsto_bilinear_form_1 tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y v) g - isi_100 g ^ 2
  have con_105 : Tendsto (fun n => (h n).coefficient_bound_of_algebraic_independence) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v wed_100 => tendsto_single_depth_weight v (hz v wed_100) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold TranscendentalParameter.PolynomialGrowthFiltration isi_100 at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' con_105 fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).ideal_tuple_condition) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal con_105).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have h_mem_2490 : g.ideal_tuple_condition ≤ ENNReal.ofReal L := (TranscendentalParameter.ideal_tuple_le_liminf g h hg).trans_eq hD.liminf_eq
  have fin : g.transcendental_parameter_condition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_mem_2490
  have hgd : g.coefficient_bound_of_algebraic_independence ≤ L := ENNReal.toReal_le_of_le_ofReal hL h_mem_2490
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (pairing_self_eq_norm_sq g)) ?_⟩
  delta TranscendentalParameter.PolynomialGrowthFiltration
  linarith

omit [Infinite K] in
theorem lift_mem_polynomial_cone (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem up_zero (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem orbit_scale_recurrence (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold ThresholdIndexedPath.Q
  push_cast
  ring

omit [Infinite K] in
theorem specialization_injective_1 (f : ℕ) : Function.Injective (Λ.coordinate_derivative_of_simple_root f) := fun a b hab => by
  rw [← Λ.up_specialization f a, hab, Λ.up_specialization]

theorem finite_fiber_lift (f : ℕ) (ξ : TranscendentalParameter Λ M) (s : OnePoint K) : (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).exi_113 s = ξ.exi_113 (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, up_zero]
  | succ f ih => rw [Function.iterate_succ_apply', TranscendentalParameter.finite_fiber_shift_eq, ih, lift_mem_polynomial_cone f s]

theorem orbit_parameter_estimate (f : ℕ) (ξ η : TranscendentalParameter Λ M) (s : OnePoint K) (x : M.F) :
    matrix_family_bilinear_form (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] η) = matrix_family_bilinear_form ξ η ∧ (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).ideal_tuple_condition = Λ.Q f * ξ.ideal_tuple_condition ∧
      TranscendentalParameter.estimate_of_single_depth_weight s (Λ.Q f • x) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) = Λ.Q f * TranscendentalParameter.estimate_of_single_depth_weight (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [ThresholdIndexedPath.Q, up_zero]
  | succ f ih =>
    obtain ⟨ist_101, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨ite_101, d2, c2⟩ := TranscendentalParameter.depth_weight_frobenius_scaling (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨ite_101.trans ist_101, ?_, ?_⟩
    · rw [d2, d1, orbit_scale_recurrence]
      push_cast
      ring
    · rw [orbit_scale_recurrence, mul_smul, c2, c1, lift_mem_polynomial_cone f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem growth_filtration_insert {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : TranscendentalParameter Λ M) :
    TranscendentalParameter.PolynomialGrowthFiltration (insert s N) y' ξ = TranscendentalParameter.estimate_of_single_depth_weight s (y' s) ξ + TranscendentalParameter.PolynomialGrowthFiltration N y ξ := by
  have : ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y' v) ξ = ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (y v) ξ :=
    Finset.sum_congr rfl fun v wed_100 => by rw [e v wed_100]
  delta TranscendentalParameter.PolynomialGrowthFiltration
  rw [Finset.sum_insert hs, this]
  ring

theorem growth_filtration_frobenius_iterate (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : TranscendentalParameter Λ M) :
    TranscendentalParameter.PolynomialGrowthFiltration (N.image (Λ.coordinate_derivative_of_simple_root f)) (fun v => Λ.Q f • y (Λ.up f v)) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) = Λ.Q f * TranscendentalParameter.PolynomialGrowthFiltration N y ξ :=
      by
  have hc : ∀ v, TranscendentalParameter.estimate_of_single_depth_weight (Λ.coordinate_derivative_of_simple_root f v) (Λ.Q f • y (Λ.up f (Λ.coordinate_derivative_of_simple_root f v))) (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) =
      Λ.Q f * TranscendentalParameter.estimate_of_single_depth_weight v (y v) ξ := fun v => by
    rw [(orbit_parameter_estimate f ξ ξ _ _).2.2, Λ.up_specialization]
  have hd : (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).coefficient_bound_of_algebraic_independence = Λ.Q f * ξ.coefficient_bound_of_algebraic_independence := by
    show ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).ideal_tuple_condition).toReal = (Λ.Q f : ℝ) * ξ.ideal_tuple_condition.toReal
    rw [(orbit_parameter_estimate f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta TranscendentalParameter.PolynomialGrowthFiltration
  simp only [Finset.sum_image fun a _ b _ hab => specialization_injective_1 f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem extremal_growth_of_frobenius (f : ℕ) {g : TranscendentalParameter Λ M}
    (H : TranscendentalParameter.ExtremalGrowthParameter (N.image (Λ.coordinate_derivative_of_simple_root f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] g)) :
    TranscendentalParameter.ExtremalGrowthParameter N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.re_quadratic_form_pos f
  have h_loc_2606 : ∀ ξ : TranscendentalParameter Λ M, (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ).ideal_tuple_condition = Λ.Q f * ξ.ideal_tuple_condition :=
    fun ξ => (orbit_parameter_estimate f ξ ξ OnePoint.infty 0).2.1
  have h_loc_6445 : ∀ ξ : TranscendentalParameter Λ M, isi_100 (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] ξ) = isi_100 ξ := fun ξ => by
    have := (orbit_parameter_estimate f ξ ξ OnePoint.infty 0).1
    rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at this
    exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 this
  have fin : g.transcendental_parameter_condition := by
    intro htop
    have h1 : (Λ.Q f • TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] g).ideal_tuple_condition ≠ ∞ := H.fin
    simp [TranscendentalParameter.differential_operator_smul, h_loc_2606, htop, (Λ.re_quadratic_form_pos f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [h_loc_2606]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [growth_filtration_frobenius_iterate, matrix_family_bilinear_form_smul_right, (orbit_parameter_estimate f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [TranscendentalParameter.polynomial_growth_smul, growth_filtration_frobenius_iterate, gauss_valuation_smul, h_loc_6445] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * TranscendentalParameter.PolynomialGrowthFiltration N y g) = Λ.Q f * (Λ.Q f * isi_100 g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end PolynomialMeasures_2
end weighted_atlas_transform
end Ari_102
