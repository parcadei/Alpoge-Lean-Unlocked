module

public import P.SmulEqLeftMulMatrix_M44585
public import P.ResidueWeightEqSucc_M71103
public import P.FiltrationSumProjection_M65838
public import P.IntegralZeroSetBounds_M47483

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

def admissible_field_set (z : Mri_100 𝔏) : Prop := z.mul_volume_ball_le_lintegral_of_circle_average = 0

def filtration_condition_1 (z : Mri_100 𝔏) : Prop := ∃ a, filtration_level_condition z a

structure MetricApproximationData (𝔏 : Type*) [CompleteValuedLattice 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  AnalyticParametrization : Set X
  R : X → Mri_100 𝔏 → X
  b : Mri_100 𝔏 → X → ℝ
  parametrization_subset : AnalyticParametrization ⊆ Z
  maps_into_target : ∀ n ∈ AnalyticParametrization, ∀ z, admissible_field_set z → R n z ∈ Z
  parametrization_closed : ∀ n ∈ AnalyticParametrization, ∀ z, admissible_field_set z → ∀ a, filtration_level_condition z a → R n z ∈ AnalyticParametrization
  eq_zero_iff_of_rel : ∀ n ∈ AnalyticParametrization, R n 0 = n
  nonexpansive_on : ∀ n ∈ AnalyticParametrization, ∀ z z', admissible_field_set z → admissible_field_set z' → dist (R n z) (R n z') ≤ dist z z'
  dist_le_dist : ∀ n ∈ AnalyticParametrization, ∀ n' ∈ AnalyticParametrization, ∀ z, admissible_field_set z → dist (R n z) (R n' z) ≤ dist n n'
  dist_transform_eq : ∀ n ∈ AnalyticParametrization, ∀ z, admissible_field_set z → dist (R n z) n = isi_100 z
  add_bilinear_le_transform : ∀ n ∈ AnalyticParametrization, ∀ y z, admissible_field_set y → admissible_field_set z → b y n + matrix_family_bilinear_form y z ≤ b y (R n z)
  cmp : ∀ n ∈ AnalyticParametrization, ∀ m ∈ Z, ∀ y, admissible_field_set y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + isi_100 y ^ 2 - 2 * (b y m - b y n)
  abs_sub_le_mul_dist : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', admissible_field_set y → admissible_field_set y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  eq_zero_of_derivation_relation : ∀ m ∈ Z, b 0 m = 0
  bound_smul : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, admissible_field_set y → b (ξ • y) m = ξ * b y m
  finite_valuation_condition_2 : ∀ n ∈ AnalyticParametrization, ∀ y z, admissible_field_set y → admissible_field_set z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace MetricApproximationData

variable (S : MetricApproximationData 𝔏 X)

def local_exponent_sum_sub_correction (n : X) (y : Mri_100 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def local_derivation_defect (n : X) (y z : Mri_100 𝔏) : ℝ := S.local_exponent_sum_sub_correction n y (S.R n z) - matrix_family_bilinear_form y z

theorem admissible_field_set_smul {z : Mri_100 𝔏} (hz : admissible_field_set z) (t : ℝ≥0) : admissible_field_set (t • z) := by
  unfold admissible_field_set at *
  rw [Mri_100.residue_weight_eq_succ, hz, mul_zero]

theorem local_derivation_defect_nonneg {n : X} (hn : n ∈ S.AnalyticParametrization) {y z : Mri_100 𝔏} (hy : admissible_field_set y) (hz : admissible_field_set z) :
    0 ≤ S.local_derivation_defect n y z := by
  have := S.add_bilinear_le_transform n hn y z hy hz
  unfold local_derivation_defect local_exponent_sum_sub_correction
  linarith

theorem local_derivation_defect_smul_mono {n : X} (hn : n ∈ S.AnalyticParametrization) {y z : Mri_100 𝔏} (hy : admissible_field_set y) (hz : admissible_field_set z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.local_derivation_defect n y (s • z) ≤ S.local_derivation_defect n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have h_loc_21646 : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.finite_valuation_condition_2 n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.local_derivation_defect n y (u • z) = f u - S.b y n - u * matrix_family_bilinear_form y z := by
    intro u
    rw [hf]
    simp only [local_derivation_defect, local_exponent_sum_sub_correction, matrix_family_bilinear_form_smul_right, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * matrix_family_bilinear_form y z := fun u =>
    hD u ▸ S.local_derivation_defect_nonneg hn hy (admissible_field_set_smul hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * matrix_family_bilinear_form y z) - (f t - S.b y n - t * matrix_family_bilinear_form y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, adj_101, h_loc_10696, h_loc_17865⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * matrix_family_bilinear_form y z) <
        (T - s) * ((f s - S.b y n - s * matrix_family_bilinear_form y z) - (f t - S.b y n - t * matrix_family_bilinear_form y z)) := by
    set LieDirectSumDecomposition := f s - S.b y n - s * matrix_family_bilinear_form y z
    set e := (f s - S.b y n - s * matrix_family_bilinear_form y z) - (f t - S.b y n - t * matrix_family_bilinear_form y z)
    have hX : 0 ≤ ((t : ℝ) - s) * LieDirectSumDecomposition / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * LieDirectSumDecomposition / e * e = ((t : ℝ) - s) * LieDirectSumDecomposition := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * LieDirectSumDecomposition / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have eva_108 : T - s ≠ 0 := hTs.ne'
  have key := h_loc_21646.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr adj_101)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq eva_108]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff eva_108]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have grading_compatibility_of_conjugation : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ eva_108]
    linarith
  have h_loc_21738 : S.b y n + T * matrix_family_bilinear_form y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ adj_101] at this
    linarith
  have h_finite_34 := mul_le_mul_of_nonneg_left h_loc_21738 (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def reachable_vertex_lift (SmallRangeSequence : Set (Mri_100 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => reachable_vertex_lift SmallRangeSequence n k ∪ {m | ∃ n' ∈ reachable_vertex_lift SmallRangeSequence n k, ∃ z ∈ SmallRangeSequence, m = S.R n' z}

theorem reachable_vertices_subset_chart {SmallRangeSequence : Set (Mri_100 𝔏)} (h_loc_5708 : ∀ z ∈ SmallRangeSequence, admissible_field_set z ∧ filtration_condition_1 z)
    {n : X} (hn : n ∈ S.AnalyticParametrization) (k : ℕ) : S.reachable_vertex_lift SmallRangeSequence n k ⊆ S.AnalyticParametrization := by
  induction k with
  | zero => simpa [reachable_vertex_lift] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := h_loc_5708 z hz
      exact S.parametrization_closed n' (ih hn') z hc a ha

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100
