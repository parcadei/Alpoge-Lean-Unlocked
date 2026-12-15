module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.ContinuousProjectiveWeightSum_M32328

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IntegrableProduct
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def measurable_weight_condition (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem add_sq_le_weighted (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def weighted_scale_value (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem projection_value_eq_integral [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 =
      ∫ μ in ima_100 p, ∑ i, weighted_scale_value (r := r) N ω c i μ ^ 2 ∂rea_101 p := by
  simp only [bound, weighted_scale_value, com_125.Cone.fin_112, com_125.Cone.pri_103, Nat.zero_lt_one, ite_true]

theorem weighted_sum_difference_bound (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * projective_weight_sum_2 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := abs_weight_sum_sub_le N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem abs_adjoint_weight_le_half (i : Fin (r + 1)) : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation]
  rw [abs_le]
  constructor <;> linarith

theorem weighted_scale_value_bound (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {h_arg_5219 Int_101 : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ h_arg_5219 v)
    (hc : ∀ v μ, c v μ ≤ Int_101 v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    |weighted_scale_value (r := r) N ω c i μ| ≤
      ((p : ℝ) * projective_weight_sum_2 N (fun _ => 0) + ∑ v ∈ N, (h_arg_5219 v : ℝ)) * r + ∑ v ∈ N, ((Int_101 v : ℝ) + r * h_arg_5219 v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := weighted_sum_difference_bound N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * projective_weight_sum_2 N (fun _ => 0) + ∑ v ∈ N, (h_arg_5219 v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (projective_weight_sum_2 N (fun _ => 0) : ℝ) ≤ p * projective_weight_sum_2 N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (h_arg_5219 v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((Int_101 v : ℝ) + r * h_arg_5219 v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ Int_101 v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ h_arg_5219 v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have hlo_150 := abs_adjoint_weight_le_half i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold weighted_scale_value
  calc _ ≤ |((μ.toNNReal * projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (hlo_150.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem measurable_weighted_scale_value [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (weighted_scale_value (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (com_125.Cone.ContinuousPrimeMeasures.continuous_projective_weight_sum N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold weighted_scale_value
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem integrable_on_of_bounded (hW : com_125.pri_102) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ ima_100 p, |f μ| ≤ C) : IntegrableOn f (ima_100 p) (rea_101 p) := by
  have : IsFiniteMeasure (rea_101 p) := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem integrable_sq_sub_1 (hW : com_125.pri_102) {X Y : ℝ → ℝ≥0} (hX : measurable_weight_condition X) (hY : measurable_weight_condition Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (ima_100 p) (rea_101 p) := by
  obtain ⟨hXm, is_degree_bound, hBX⟩ := hX
  obtain ⟨h_le_4947, ternary_matrix, scale_eq⟩ := hY
  refine integrable_on_of_bounded hW ((hXm.coe_nnreal_real.sub h_le_4947.coe_nnreal_real).pow_const 2)
    (C := ((is_degree_bound : ℝ) + ternary_matrix) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ is_degree_bound := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ ternary_matrix := by exact_mod_cast scale_eq μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem integrable_weighted_scale_sum (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, measurable_weight_condition (ω v)) (hc : ∀ v, measurable_weight_condition (c v)) :
    IntegrableOn (fun μ => ∑ i, weighted_scale_value (r := r) N ω c i μ ^ 2) (ima_100 p) (rea_101 p) := by
  choose h_arg_5219 h_le_4376 using fun v => (hω v).2
  choose Int_101 hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => weighted_scale_value (r := r) N ω c i μ ^ 2) (ima_100 p) (rea_101 p) := fun i =>
    integrable_on_of_bounded hW ((measurable_weighted_scale_value N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := weighted_scale_value_bound hW N h_le_4376 hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((rea_101 p).restrict (ima_100 p)))

omit [Fact p.Prime] in
theorem prime_projection_pairing [Fact p.Prime] (hW : com_125.pri_102) (X Y : ℝ → ℝ≥0) :
    ∫ μ in ima_100 p, ((X μ : ℝ) - Y μ) ^ 2 ∂rea_101 p =
      com_125.Cone.subspace_comparison p 1 (com_125.Cone.pri_103 1 X) (com_125.Cone.pri_103 1 Y) := by
  have hs : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [com_125.Cone.subspace_comparison, Finset.sum_range_one, com_125.Cone.pri_103, Nat.zero_lt_one, ite_true, summable_on_cone_of_polynomial_bound]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs <;> simp

theorem weighted_scale_value_comparison (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := weighted_sum_difference_bound N ω' ω hμ
  have hlo_150 := abs_adjoint_weight_le_half i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have h_ne_zero_861 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have analytic_geometry : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * projective_weight_sum_2 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * projective_weight_sum_2 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold weighted_scale_value
    rw [show ∀ a b x y : ℝ, (a * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + x) - (b * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + y) = (a - b) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA hlo_150 (abs_nonneg _) h_ne_zero_861
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have analytic_norm_bound_eq : (weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := analytic_norm_bound_eq
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem integrable_family_error (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, measurable_weight_condition (ω v)) (hc : ∀ v, measurable_weight_condition (c v))
    (h_loc_10146 : ∀ v, measurable_weight_condition (ω' v)) (hc' : ∀ v, measurable_weight_condition (c' v)) {δ : ℝ}
    (hdω : ∀ v, com_125.Cone.subspace_comparison p 1 (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, com_125.Cone.subspace_comparison p 1 (com_125.Cone.pri_103 1 (c v)) (com_125.Cone.pri_103 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => com_125.Cone.pri_103 1 (ω' v)) (fun v => com_125.Cone.pri_103 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [projection_value_eq_integral, projection_value_eq_integral]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have first_period_eq : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (ima_100 p) (rea_101 p) := fun v _ => (integrable_sq_sub_1 hW (hω v) (h_loc_10146 v)).add (integrable_sq_sub_1 hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (ima_100 p) (rea_101 p) := (integrable_finsetSum _ hQi : Integrable _ ((rea_101 p).restrict (ima_100 p)))
  have hH := integrable_weighted_scale_sum (r := r) hW N hω hc
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ ∈ ima_100 p, ∑ i, weighted_scale_value (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, weighted_scale_value (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have h_loc_13060 : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, weighted_scale_value (r := r) N ω' c' i μ ^ 2
        = ∑ i, (weighted_scale_value (r := r) N ω c i μ + (weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * weighted_scale_value (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => add_sq_le_weighted _ _ hε
      _ = (1 + ε) * ∑ i, weighted_scale_value (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (weighted_scale_value (r := r) N ω' c' i μ - weighted_scale_value (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h_loc_13060)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => weighted_scale_value_comparison N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have h_le_7456 := integrable_weighted_scale_sum (r := r) hW N h_loc_10146 hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, weighted_scale_value (r := r) N ω c i μ ^ 2) (ima_100 p) (rea_101 p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (ima_100 p) (rea_101 p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on h_le_7456 (Integrable.add hA hB) hs exists_ad_nilpotent_eigenvector_of_row_pairings
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in ima_100 p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂rea_101 p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (integrable_sq_sub_1 hW (hω v) (h_loc_10146 v)) (integrable_sq_sub_1 hW (hc v) (hc' v)),
            prime_projection_pairing hW, prime_projection_pairing hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_loc_13060 : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ first_period_eq) h_loc_13060)).trans (le_of_eq ?_))
  rw [hM]
  ring

end ExtendedRiemannHypothesis_1.IntegrableProduct
