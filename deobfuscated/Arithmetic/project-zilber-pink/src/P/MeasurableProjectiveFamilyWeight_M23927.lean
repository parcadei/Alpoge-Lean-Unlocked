module
public import P.EventuallyCommonZeroCondition_M42578
public import P.ProjectiveScalarExtension_M37276
public import P.RealLineMeasureFinite_M84783

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.polynomial_map_family_condition
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def fiber_weight_profile (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem projective_weight_sum_congr {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : projective_weight_sum_2 N ω = projective_weight_sum_2 N ω' := by
  have hl := abs_weight_sum_sub_le N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v wed_100 => by simp [h v wed_100]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem continuous_projective_weight_sum (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => projective_weight_sum_2 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(projective_weight_sum_2 N ω : ℝ) - projective_weight_sum_2 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := abs_weight_sum_sub_le N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_finite_residue_bound (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => com_125.Cone.fin_112 N g m μ := by
  unfold com_125.Cone.fin_112
  exact measurable_real_toNNReal.mul ((continuous_projective_weight_sum N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurable_projective_family_weight (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => com_125.Cone.projective_family_weight N g m μ := by
  unfold com_125.Cone.projective_family_weight
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem push_div_const (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem projective_weight_push (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (com_125.Cone.fin_112 (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (com_125.Cone.projective_family_weight (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * eventually_common_zero_condition (fun i => d i / μ.toNNReal) x := by
  have h_loc_2581 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (com_125.Cone.fin_112 (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * projective_weight_sum_2 (projective_coordinate_set x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [com_125.Cone.fin_112, push_div_const, NNReal.coe_mul, h_loc_2581]
  have h2 : (com_125.Cone.projective_family_weight (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (projective_subset_weight (projective_coordinate_set x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [com_125.Cone.projective_family_weight, projective_subset_weight, push_div_const, NNReal.coe_div, h_loc_2581, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, eventually_common_zero_condition]
  ring

private theorem sum_push_eq_sum (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ projective_coordinate_set x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [projective_coordinate_set]

private theorem collision_weight_le_sum_sq (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : eventually_common_zero_condition w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (projective_weight_sum_2 (projective_coordinate_set x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := projective_weight_sum_le_sum_1 (projective_coordinate_set x) (push w x)
    rw [sum_push_eq_sum] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ projective_weight_sum_2 (projective_coordinate_set x) (push w x) := NNReal.coe_nonneg _
  unfold eventually_common_zero_condition
  nlinarith [sq_nonneg (max (projective_subset_weight (projective_coordinate_set x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem class_weight_concentration_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_lt_505 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (mul_map_div_of_fixed : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((com_125.Cone.fin_112 (projective_coordinate_set fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (com_125.Cone.projective_family_weight (projective_coordinate_set fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have h_loc_2581 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, h_loc_2581]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have h_mem_2487 : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans mul_map_div_of_fixed)
  have h_loc_21451 := weighted_product_sum_bound w cls π hπ hρ ha h_mem_2487
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * eventually_common_zero_condition w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [projective_weight_push d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (common_zero_bound_nonneg w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * eventually_common_zero_condition w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_loc_21451 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem measurable_class_weight_estimate (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_lt_505 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (h_loc_18809 : ∀ μ ∈ ima_100 p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ ima_100 p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ ima_100 p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (mul_map_div_of_fixed : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          com_125.Cone.projective_pair_sum p n (projective_coordinate_set fun j => cls j (τ j)) (fiber_weight_profile A fun j => cls j (τ j))
            (fiber_weight_profile C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have h_measurable_32 : MeasurableSet (ima_100 p) := (show MeasurableSet (ima_100 p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (rea_101 p) := real_line_measure_finite
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (com_125.Cone.fin_112 (projective_coordinate_set x) (fiber_weight_profile A x - fiber_weight_profile C x) m μ : ℝ) ^ 2 -
      (com_125.Cone.projective_family_weight (projective_coordinate_set x) (fiber_weight_profile A x - fiber_weight_profile C x) m μ : ℝ) ^ 2 with h_loc_13165
  have h_loc_15537 : ∀ x, com_125.Cone.projective_pair_sum p n (projective_coordinate_set x) (fiber_weight_profile A x) (fiber_weight_profile C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, F m x μ ∂rea_101 p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ projective_coordinate_set x,
      (fiber_weight_profile A x - fiber_weight_profile C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v wed_100
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp wed_100
    have bounded_field_representation_one : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, fiber_weight_profile]
    rw [bounded_field_representation_one (fun i => A i m μ), bounded_field_representation_one (fun i => C i m μ), bounded_field_representation_one (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      com_125.Cone.fin_112 (projective_coordinate_set x) (fiber_weight_profile A x - fiber_weight_profile C x) m μ =
        com_125.Cone.fin_112 (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold com_125.Cone.fin_112
    congr 1
    exact projective_weight_sum_congr fun v wed_100 => by simp only [hsub x hx m μ v wed_100]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      com_125.Cone.projective_family_weight (projective_coordinate_set x) (fiber_weight_profile A x - fiber_weight_profile C x) m μ =
        com_125.Cone.projective_family_weight (projective_coordinate_set x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold com_125.Cone.projective_family_weight
    congr 2
    exact Finset.sum_congr rfl fun v wed_100 => by rw [hsub x hx m μ v wed_100]
  have h_loc_20954 : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((fiber_weight_profile A x - fiber_weight_profile C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (fiber_weight_profile B x v m) := by
      intro B hB
      unfold fiber_weight_profile
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have h_loc_20882 : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((rea_101 p).restrict (ima_100 p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((measurable_finite_residue_bound _ _ m (h_loc_20954 x m)).coe_nnreal_real.pow_const 2).sub
        ((measurable_projective_family_weight _ _ m (h_loc_20954 x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem h_measurable_32] with μ hμ
      have hμ0 : 0 < μ := by linarith [(h_loc_18809 μ hμ).1]
      have h_loc_2581 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [h_loc_13165]
      rw [hgs x hx m μ, hgi x hx m μ, projective_weight_push (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (common_zero_bound_nonneg _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (collision_weight_le_sum_sq _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, h_loc_2581, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((rea_101 p).restrict (ima_100 p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (h_loc_20882 m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have rational_function_derivation_identity : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          com_125.Cone.projective_pair_sum p n (projective_coordinate_set fun j => cls j (τ j)) (fiber_weight_profile A fun j => cls j (τ j))
            (fiber_weight_profile C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂rea_101 p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in ima_100 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂rea_101 p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in ima_100 p, F m (fun j => cls j (τ j)) μ ∂rea_101 p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h_loc_15537]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have h_loc_18941 : (rea_101 p).real (ima_100 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq real_line_measure_univ_1
  rw [rational_function_derivation_identity]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in ima_100 p, K ∂rea_101 p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem h_measurable_32] with μ hμ
      obtain ⟨h1, h2⟩ := h_loc_18809 μ hμ
      refine le_of_eq_of_le ?_ (class_weight_concentration_bound cls π hπ h_lt_505 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) mul_map_div_of_fixed)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [h_loc_13165]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((rea_101 p).real (ima_100 p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end com_125.polynomial_map_family_condition
