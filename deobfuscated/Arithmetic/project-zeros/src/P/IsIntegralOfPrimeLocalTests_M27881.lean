module

public import P.Core_M84332

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

class MetricConeWithPairing (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matrix_family_bilinear_form : X → X → ℝ
  matrix_family_pairing_comm : ∀ x y, matrix_family_bilinear_form x y = matrix_family_bilinear_form y x
  frame_dist_sq_eq_integral : ∀ x y, dist x y ^ 2 = matrix_family_bilinear_form x x + matrix_family_bilinear_form y y - 2 * matrix_family_bilinear_form x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  bilinear_form_smul_invariant : ∀ (t : ℝ≥0) x y, matrix_family_bilinear_form (t • x) y = t * matrix_family_bilinear_form x y
  pairing_box_superadditive : ∀ z x y, matrix_family_bilinear_form z x + matrix_family_bilinear_form z y ≤ matrix_family_bilinear_form z (box x y)
  binary_sum_comm : ∀ x y, box x y = box y x
  box_zero_eq_top : ∀ x, box x 0 = x
  smul_metric_cone_box : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  add_self_eq_two_smul : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  pairing_box_self : ∀ x y, matrix_family_bilinear_form (box x y) (box x y) = matrix_family_bilinear_form x x + matrix_family_bilinear_form y y + 2 * matrix_family_bilinear_form x y
  box_nonexpansive_right : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export MetricConeWithPairing (matrix_family_bilinear_form)
infixl:65 " ⊞ " => MetricConeWithPairing.box

noncomputable abbrev isi_100 {X : Type*} [MetricConeWithPairing X] (x : X) : ℝ := dist x 0

section bounded_convex_lie_chart_laws
variable {Y : Type*} [MetricSpace Y] [MetricCone Y] [Had_100 Y]
theorem matrix_family_form_comm (x y : Y) : MetricCone.matrix_family_bilinear_form x y = MetricCone.matrix_family_bilinear_form y x := by
  exact MetricCone.matrix_family_pairing_comm x y
theorem dist_sq_eq_pairing (x y : Y) : dist x y ^ 2 = MetricCone.matrix_family_bilinear_form x x + MetricCone.matrix_family_bilinear_form y y - 2 * MetricCone.matrix_family_bilinear_form x y := by
  rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq]
theorem pairing_smul_left (t : ℝ≥0) (x y : Y) : MetricCone.matrix_family_bilinear_form (t • x) y = t * MetricCone.matrix_family_bilinear_form x y := by
  exact MetricCone.bilinear_form_smul_left t x y
theorem box_comm (x y : Y) : MetricCone.box x y = MetricCone.box y x := by
  exact MetricCone.binary_sum_comm x y
theorem box_zero_1 (x : Y) : MetricCone.box x 0 = x := by
  exact MetricCone.box_zero_eq_top x
theorem smul_box (t : ℝ≥0) (x y : Y) : t • MetricCone.box x y = MetricCone.box (t • x) (t • y) := by
  exact MetricCone.smul_metric_cone_box t x y
theorem box_smul_same (s t : ℝ≥0) (x : Y) : MetricCone.box (s • x) (t • x) = (s + t) • x := by
  exact MetricCone.smul_add_smul_same s t x
theorem pairing_box_self_1 (x y : Y) : MetricCone.matrix_family_bilinear_form (MetricCone.box x y) (MetricCone.box x y) =
    MetricCone.matrix_family_bilinear_form x x + MetricCone.matrix_family_bilinear_form y y + 2 * MetricCone.matrix_family_bilinear_form x y := by
  rw [MetricCone.pairing_self_eq_norm_sq, MetricCone.norm_add_sq_1, MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq]
theorem box_dist_le_right (x y y' : Y) : dist (MetricCone.box x y) (MetricCone.box x y') ≤ dist y y' := by
  have h := MetricCone.dist_translate_scaled_sum x y x y'
  rwa [dist_self, zero_add] at h
end bounded_convex_lie_chart_laws

@[reducible] noncomputable def MetricConeWithPairing.subcone_with_pairing {Y : Type*} [MetricSpace Y] [MetricCone Y] [Had_100 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, MetricCone.box x y ∈ S) :
    MetricConeWithPairing S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨MetricCone.box x.1 y.1, hb _ x.2 _ y.2⟩
  matrix_family_bilinear_form x y := MetricCone.matrix_family_bilinear_form x.1 y.1
  matrix_family_pairing_comm x y := matrix_family_form_comm x.1 y.1
  frame_dist_sq_eq_integral x y := dist_sq_eq_pairing x.1 y.1
  zero_smul' x := Subtype.ext (MetricCone.zero_smul' x.1)
  bilinear_form_smul_invariant t x y := pairing_smul_left t x.1 y.1
  pairing_box_superadditive z x y := MetricCone.pairing_box_add_of_opposite z.1 x.1 y.1
  binary_sum_comm x y := Subtype.ext (box_comm x.1 y.1)
  box_zero_eq_top x := Subtype.ext (box_zero_1 x.1)
  smul_metric_cone_box t x y := Subtype.ext (smul_box t x.1 y.1)
  add_self_eq_two_smul s t x := Subtype.ext (box_smul_same s t x.1)
  pairing_box_self x y := pairing_box_self_1 x.1 y.1
  box_nonexpansive_right x y y' := box_dist_le_right x.1 y.1 y'.1

namespace MetricConeWithPairing
variable {X : Type*} [MetricConeWithPairing X]
@[simp] theorem matrix_family_bilinear_form_zero_left (x : X) : matrix_family_bilinear_form 0 x = 0 := by
  have h := bilinear_form_smul_invariant (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem bilinear_form_zero_right_2 (x : X) : matrix_family_bilinear_form x 0 = 0 := by
  rw [matrix_family_pairing_comm]
  exact matrix_family_bilinear_form_zero_left x
theorem norm_sq_eq_step_sum (x : X) : isi_100 x ^ 2 = matrix_family_bilinear_form x x := by
  have h := frame_dist_sq_eq_integral x 0
  simp only [bilinear_form_zero_right_2, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem cone_smul_zero (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem bilinear_form_smul_right (t : ℝ≥0) (x y : X) : matrix_family_bilinear_form x (t • y) = t * matrix_family_bilinear_form x y := by
  rw [matrix_family_pairing_comm x (t • y), bilinear_form_smul_invariant, matrix_family_pairing_comm y x]
theorem independent_sum_matrix_estimate (x y : X) : matrix_family_bilinear_form x y = (isi_100 x ^ 2 + isi_100 y ^ 2 - dist x y ^ 2) / 2 := by
  have h := frame_dist_sq_eq_integral x y
  rw [norm_sq_eq_step_sum, norm_sq_eq_step_sum]
  linarith
theorem abs_bilinear_form_le_1 (x y : X) : |matrix_family_bilinear_form x y| ≤ isi_100 x * isi_100 y := by
  have height_linear_forms_le : dist x y ≤ isi_100 x + isi_100 y := dist_triangle_right x y 0
  have h_loc_3218 : |isi_100 x - isi_100 y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ isi_100 x := dist_nonneg
  have hy : 0 ≤ isi_100 y := dist_nonneg
  have h_loc_17090 : dist x y ^ 2 ≤ (isi_100 x + isi_100 y) ^ 2 := pow_le_pow_left₀ hd height_linear_forms_le 2
  have h_le_358 : (isi_100 x - isi_100 y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h_loc_3218 2
  rw [independent_sum_matrix_estimate, abs_le]
  constructor <;> nlinarith
theorem dist_smul_smul (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, bilinear_form_smul_invariant, bilinear_form_smul_invariant, bilinear_form_smul_right, bilinear_form_smul_right, bilinear_form_smul_invariant, bilinear_form_smul_right]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem gauss_valuation_smul (t : ℝ≥0) (x : X) : isi_100 (t • x) = t * isi_100 x := by
  unfold isi_100
  conv_lhs => rw [← cone_smul_zero (X := X) t]
  exact dist_smul_smul t x 0
theorem dist_nnreal_smul (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * isi_100 x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * isi_100 x) ^ 2 := by
    rw [mul_pow, sq_abs, norm_sq_eq_step_sum, frame_dist_sq_eq_integral]
    simp only [bilinear_form_smul_invariant, bilinear_form_smul_right]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem bilinear_form_sub_le (x y y' : X) : matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' ≤ isi_100 x * dist y y' := by
  set d := dist y y'
  set K := matrix_family_bilinear_form y y + 2 * isi_100 y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' - isi_100 x * d)) ≤ K := by
    intro t
    have h_loc_16003 : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg h_loc_16003 2
    have h_le_8549 : dist (t • x) y ≤ t * isi_100 x + isi_100 y :=
      calc dist (t • x) y ≤ isi_100 (t • x) + isi_100 y := dist_triangle_right _ _ _
        _ = t * isi_100 x + isi_100 y := by rw [gauss_valuation_smul]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ matrix_family_bilinear_form y' y' := by rw [← norm_sq_eq_step_sum]; positivity
    have hmul : dist (t • x) y * d ≤ (t * isi_100 x + isi_100 y) * d := mul_le_mul_of_nonneg_right h_le_8549 hd
    rw [add_sq, frame_dist_sq_eq_integral (t • x) y, frame_dist_sq_eq_integral (t • x) y', bilinear_form_smul_invariant t x y, bilinear_form_smul_invariant t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' - isi_100 x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (matrix_family_bilinear_form x y - matrix_family_bilinear_form x y' - isi_100 x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem dist_box_le (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [binary_sum_comm x y, binary_sum_comm x' y]
    exact box_nonexpansive_right y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := box_nonexpansive_right x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem dist_add_le_norm (x y : X) : dist x (x ⊞ y) ≤ isi_100 y := by
  have h := box_nonexpansive_right x 0 y
  rw [box_zero_eq_top, dist_comm (0 : X) y] at h
  exact h
theorem common_zero_iff_of_span_eq (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have height_bound_scaled_monomial := pairing_box_superadditive z x y
  simp only [frame_dist_sq_eq_integral, bilinear_form_smul_invariant, bilinear_form_smul_right, pairing_box_self]
  push_cast
  nlinarith
theorem continuous_bilinear_form_1 : Continuous fun p : X × X => matrix_family_bilinear_form p.1 p.2 := by
  have h : (fun p : X × X => matrix_family_bilinear_form p.1 p.2) = fun p => (isi_100 p.1 ^ 2 + isi_100 p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact independent_sum_matrix_estimate p.1 p.2
  rw [h]
  fun_prop
theorem continuous_pair_add : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => dist_box_le q.1 p.1 q.2 p.2) hlim
theorem continuous_nonnegative_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * isi_100 p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [dist_smul_smul, dist_nnreal_smul] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * isi_100 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * isi_100 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end MetricConeWithPairing

structure ConeGramRealization (X : Type*) [MetricConeWithPairing X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  weierstrass_operator_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  valuation_witness_smul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  bilinear_form_eq_sum_pairings : ∀ a b, matrix_family_bilinear_form (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace ConeGramRealization
variable {X : Type*} [MetricConeWithPairing X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : ConeGramRealization X ι Γ)
theorem valuation_witness_zero : c.comb 0 = 0 := by
  have h := c.valuation_witness_smul 0 0
  rw [zero_smul, MetricConeWithPairing.zero_smul'] at h
  exact h
theorem dist_comb_sq_eq_gram_sum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * matrix_family_bilinear_form (c.comb a) (c.comb b) = matrix_family_bilinear_form (c.comb a) (c.comb b) + matrix_family_bilinear_form (c.comb b) (c.comb a) := by
    rw [MetricConeWithPairing.matrix_family_pairing_comm (c.comb b) (c.comb a)]
    ring
  rw [MetricConeWithPairing.frame_dist_sq_eq_integral, hsym]
  simp only [c.bilinear_form_eq_sum_pairings, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem continuous_comb : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have complex_function_pairing : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_comb_sq_eq_gram_sum, Real.sqrt_sq dist_nonneg]
  rw [complex_function_pairing]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem pairing_linear_combination {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matrix_family_bilinear_form (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matrix_family_bilinear_form (c.comb (e k)) (c.comb a) := by
  simp only [c.bilinear_form_eq_sum_pairings, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem linear_combination_of_unit_det {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : ConeGramRealization X κ fun k l => matrix_family_bilinear_form (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have log_height_add_le_of_finrank_le : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.weierstrass_operator_add]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have aeval_smul_of_homogeneous_2 : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.valuation_witness_smul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, matrix_family_bilinear_form (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * matrix_family_bilinear_form (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.pairing_linear_combination]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricConeWithPairing.matrix_family_pairing_comm, c.pairing_linear_combination, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricConeWithPairing.matrix_family_pairing_comm]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end ConeGramRealization

end Ari_102.number_field_zeta_condition
