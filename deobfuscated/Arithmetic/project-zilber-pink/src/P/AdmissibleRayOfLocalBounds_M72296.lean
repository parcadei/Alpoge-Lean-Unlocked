module

public import P.EventuallyTransferToAlgClosedFields_M36592

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueIntegration_1
open PrimeLocalAnalysis Finset

variable {n : ℕ}

theorem second_derivative_add (a b : Fin n → ℝ≥0) (m : ℕ) : norm_kronecker_eq_mul (fun j => a j + b j) m = norm_kronecker_eq_mul a m + norm_kronecker_eq_mul b m := by
  unfold norm_kronecker_eq_mul; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem weighted_norm_smul_2 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : norm_kronecker_eq_mul (fun j => t * a j) m = t * norm_kronecker_eq_mul a m := by
  unfold norm_kronecker_eq_mul; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem coordinate_sum_commutes_finset_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    norm_kronecker_eq_mul (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, norm_kronecker_eq_mul (a i) m := by
  unfold norm_kronecker_eq_mul; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem kronecker_bound_add_single (a : Fin n → ℝ≥0) (j : Fin n) : norm_kronecker_eq_mul a j = a j + norm_kronecker_eq_mul a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have wed_100 : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, wed_100]
  unfold norm_kronecker_eq_mul; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem coordinate_zero_of_ge_length (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : norm_kronecker_eq_mul a m = 0 := by
  unfold norm_kronecker_eq_mul; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def admissible_ray_of_local_bounds (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem ray_sum_eq_eval {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (admissible_ray_of_local_bounds n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [admissible_ray_of_local_bounds, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [admissible_ray_of_local_bounds]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [admissible_ray_of_local_bounds, this]

theorem ray_coordinate_eq_indicator {m : ℕ} (hm : m ≤ n) (i : ℕ) : norm_kronecker_eq_mul (admissible_ray_of_local_bounds n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [norm_kronecker_eq_mul, admissible_ray_of_local_bounds]
  | succ k =>
    rw [norm_kronecker_eq_mul, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [admissible_ray_of_local_bounds]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [admissible_ray_of_local_bounds, this]

theorem exists_linear_coefficient_projections {a a' : Fin n → ℝ≥0} (h : weight_vector_condition a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * admissible_ray_of_local_bounds n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * admissible_ray_of_local_bounds n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (norm_kronecker_eq_mul a j - norm_kronecker_eq_mul a' j) * admissible_ray_of_local_bounds n (j + 1) i = norm_kronecker_eq_mul a i - norm_kronecker_eq_mul a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [admissible_ray_of_local_bounds]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [admissible_ray_of_local_bounds, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (norm_kronecker_eq_mul a j - norm_kronecker_eq_mul a' j) * admissible_ray_of_local_bounds n j i = norm_kronecker_eq_mul a (i + 1) - norm_kronecker_eq_mul a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [admissible_ray_of_local_bounds]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [admissible_ray_of_local_bounds, this]
    · rw [coordinate_zero_of_ge_length a (by omega), coordinate_zero_of_ge_length a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [admissible_ray_of_local_bounds, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => norm_kronecker_eq_mul a' j - norm_kronecker_eq_mul a (j + 1), fun j => norm_kronecker_eq_mul a j - norm_kronecker_eq_mul a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (norm_kronecker_eq_mul a' (i : ℕ) - norm_kronecker_eq_mul a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, kronecker_bound_add_single a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, kronecker_bound_add_single a' i, add_tsub_cancel_right]

theorem paired_integral_sub {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * admissible_ray_of_local_bounds n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * admissible_ray_of_local_bounds n j i) (κ : ℝ) : paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((admissible_ray_of_local_bounds n (j + 1) i : ℝ) - admissible_ray_of_local_bounds n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := ray_sum_eq_eval (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := ray_sum_eq_eval (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((admissible_ray_of_local_bounds n (j + 1) i : ℝ) - admissible_ray_of_local_bounds n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [paired_integrals_eq_diagonal, paired_integrals_eq_diagonal, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((admissible_ray_of_local_bounds n (j + 1) i : ℝ) - admissible_ray_of_local_bounds n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then admissible_ray_of_local_bounds n m q.2.2 else 0
def exists_scaled_comparison_maps (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem comparison_maps_swap (l : Λ) (j : Fin n) : (fun q => exists_scaled_comparison_maps α γ l j (Equiv.swap α γ q.1, q.2)) = exists_scaled_comparison_maps γ α l j := by
  funext ⟨δ, q⟩
  simp only [exists_scaled_comparison_maps, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem ray_map_left_apply (eva_108 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    exists_scaled_comparison_maps α γ l j (α, l', i) = if l' = l then admissible_ray_of_local_bounds n (j + 1) i else 0 := by
  simp [exists_scaled_comparison_maps, gen, eva_108]

theorem ray_map_right_apply (eva_108 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    exists_scaled_comparison_maps α γ l j (γ, l', i) = if l' = l then admissible_ray_of_local_bounds n j i else 0 := by
  simp [exists_scaled_comparison_maps, gen, eva_108.symm]

theorem comparison_map_eq_zero_off_support {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : exists_scaled_comparison_maps α γ l j (δ, l', i) = 0 := by
  simp [exists_scaled_comparison_maps, gen, h, h']

def field_tower_derivation_property_of_uniformity (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (norm_kronecker_eq_mul (fun j => w (α, l, j)) m : ℝ) - norm_kronecker_eq_mul (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem torsion_criterion_add_invariant (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field_tower_derivation_property_of_uniformity α γ (w + w') l m = field_tower_derivation_property_of_uniformity α γ w l m + field_tower_derivation_property_of_uniformity α γ w' l m := by
  unfold field_tower_derivation_property_of_uniformity; simp only [Pi.add_apply, second_derivative_add, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem criterion_smul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field_tower_derivation_property_of_uniformity α γ (t • w) l m = t * field_tower_derivation_property_of_uniformity α γ w l m := by
  unfold field_tower_derivation_property_of_uniformity; simp only [Pi.smul_apply, smul_eq_mul, weighted_norm_smul_2, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem criterion_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field_tower_derivation_property_of_uniformity α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, field_tower_derivation_property_of_uniformity α γ (w i) l m := by
  unfold field_tower_derivation_property_of_uniformity; simp only [Finset.sum_apply, coordinate_sum_commutes_finset_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem comparison_iff_coordinate_le {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ field_tower_derivation_property_of_uniformity α γ w l m ↔ norm_kronecker_eq_mul (fun j => w (γ, l, j)) m ≤ norm_kronecker_eq_mul (fun j => w (α, l, j)) m := by
  rw [field_tower_derivation_property_of_uniformity, sub_nonneg, NNReal.coe_le_coe]

theorem comparison_map_delta (eva_108 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    field_tower_derivation_property_of_uniformity α γ (exists_scaled_comparison_maps α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [field_tower_derivation_property_of_uniformity, ray_map_left_apply eva_108, ray_map_right_apply eva_108, ite_true, true_and]
    rw [ray_coordinate_eq_indicator (m := j + 1) j.2, ray_coordinate_eq_indicator j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [field_tower_derivation_property_of_uniformity, ray_map_left_apply eva_108, ray_map_right_apply eva_108, hl, norm_kronecker_eq_mul]

variable [Fintype σ] {η : ℝ}

def gram_form_eq_quadratic_of_sum (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η

omit [DecidableEq σ] in
theorem gram_form_add_left (w w' u : σ × Λ × Fin n → ℝ≥0) : gram_form_eq_quadratic_of_sum η (w + w') u = gram_form_eq_quadratic_of_sum η w u + gram_form_eq_quadratic_of_sum η w' u := by
  unfold gram_form_eq_quadratic_of_sum; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem gram_form_smul_3 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : gram_form_eq_quadratic_of_sum η (t • w) u = t * gram_form_eq_quadratic_of_sum η w u := by
  unfold gram_form_eq_quadratic_of_sum; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem gram_form_symmetric_1 (w u : σ × Λ × Fin n → ℝ≥0) : gram_form_eq_quadratic_of_sum η w u = gram_form_eq_quadratic_of_sum η u w := by
  unfold gram_form_eq_quadratic_of_sum; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem gram_form_sum_left {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    gram_form_eq_quadratic_of_sum η (∑ i ∈ S, w i) u = ∑ i ∈ S, gram_form_eq_quadratic_of_sum η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [gram_form_eq_quadratic_of_sum]
  | cons i S hi ih => rw [sum_cons, sum_cons, gram_form_add_left, ih]

theorem gram_generator_expansion (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    gram_form_eq_quadratic_of_sum η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * det_scaled_evaluations_eq_smul η := by
  unfold gram_form_eq_quadratic_of_sum; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← ray_sum_eq_eval hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * det_scaled_evaluations_eq_smul η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem gram_form_comparison_swap (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps γ α l j) u = gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) u - field_tower_derivation_property_of_uniformity α γ u l j * det_scaled_evaluations_eq_smul η := by
  have step : ∀ δ, gram_form_eq_quadratic_of_sum η (gen δ l (j + 1)) u = gram_form_eq_quadratic_of_sum η (gen δ l j) u + norm_kronecker_eq_mul (fun i => u (δ, l, i)) j * det_scaled_evaluations_eq_smul η := by
    intro δ; rw [gram_generator_expansion δ l (m := j + 1) j.2, gram_generator_expansion δ l j.2.le, norm_kronecker_eq_mul, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [exists_scaled_comparison_maps, exists_scaled_comparison_maps, gram_form_add_left, gram_form_add_left, step, step, field_tower_derivation_property_of_uniformity]; ring

theorem gram_form_comparison_self (eva_108 : α ≠ γ) (l : Λ) (j : Fin n) :
    gram_form_eq_quadratic_of_sum η (exists_scaled_comparison_maps α γ l j) (exists_scaled_comparison_maps α γ l j) = (2 * j + 1) * det_scaled_evaluations_eq_smul η := by
  have up := ray_sum_eq_eval (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * det_scaled_evaluations_eq_smul η) (by simp)
  have down := ray_sum_eq_eval (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * det_scaled_evaluations_eq_smul η) (by simp)
  nth_rw 1 [exists_scaled_comparison_maps]; rw [gram_form_add_left, gram_generator_expansion α l (m := j + 1) j.2, gram_generator_expansion γ l j.2.le]
  simp only [ray_map_left_apply eva_108, ray_map_right_apply eva_108, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem gram_form_of_unit_bounds (h0 : 0 ≤ det_scaled_evaluations_eq_smul η) (h1 : det_scaled_evaluations_eq_smul η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    gram_form_eq_quadratic_of_sum η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have exists_int_of_linear_tests : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [exists_int_of_linear_tests]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have stable_subspace_of_commuting_span : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc gram_form_eq_quadratic_of_sum η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold gram_form_eq_quadratic_of_sum; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← exists_int_of_linear_tests]; ring

theorem sum_comparison_maps_le_two (l : Λ) (j : Fin n) : ∑ q, (exists_scaled_comparison_maps α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := ray_sum_eq_eval hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [exists_scaled_comparison_maps, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem exists_equalized_weight_vectors (eva_108 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, paired_integrals_eq_diagonal n κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), eventually_transfer_to_alg_closed_fields η Λ a =
      eventually_transfer_to_alg_closed_fields η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := exists_linear_coefficient_projections ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, paired_integral_sub hb hb',
    fun η Λ => ?_⟩
  have weight_sequence_bounds : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [eventually_transfer_to_alg_closed_fields, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [ray_map_left_apply eva_108, weight_sequence_bounds, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [ray_map_right_apply eva_108, weight_sequence_bounds, or_true, ite_true, hb', add_mul]
  simp [comparison_map_eq_zero_off_support hα hγ, hα, hγ]

end Ari_102.number_field_zeta_condition.ResidueIntegration_1
