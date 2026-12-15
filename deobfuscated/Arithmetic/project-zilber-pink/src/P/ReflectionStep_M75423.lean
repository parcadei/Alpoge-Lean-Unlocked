import Mathlib
import P.ExistsIntegralCommutatorExpansion_M21339
import P.ProjectiveGeneratorsTrdegBound_M13842
set_option autoImplicit false
namespace finite_scale_index.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem reflection_step {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : WeightReflectionOrbit A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : WeightReflectionOrbit A ϖ m' := e ▸ WeightReflectionOrbit.s m i h

theorem local_period_chart_single (A : Matrix ι ι ℤ) (i : ι) : LocalPeriodChart A (Pi.single i 1) :=
  ⟨i, 0, WeightReflectionOrbit.z, by simp⟩

theorem weight_reflection_orbit_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : WeightReflectionOrbit M ϖ m) : WeightReflectionOrbit X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact WeightReflectionOrbit.z
  | s m i h ih =>
    have wed_100 : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [wed_100]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact WeightReflectionOrbit.s _ _ ih

theorem local_period_chart_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : LocalPeriodChart M v) : LocalPeriodChart X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := weight_reflection_orbit_reindex e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem dot_product_comp_equiv (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem integer_weight_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : integer_weight_condition X μ) : integer_weight_condition M (μ ∘ e) := by
  intro v wed_100
  have h1 := h _ (local_period_chart_reindex e hX wed_100)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← dot_product_comp_equiv e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem ab_of_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (h_arg_4237 : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact integer_weight_reindex e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := weight_reflection_orbit_reindex e hX hm
    have h2 := weight_reflection_orbit_reindex e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (h_arg_4237 μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← dot_product_comp_equiv e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem integer_weight_type_g_eq_zero (μ : Fin 2 → ℤ) (h : integer_weight_condition G₂ μ) : μ = 0 := by
  have s0 := h _ (local_period_chart_single G₂ 0)
  have s1 := h _ (local_period_chart_single G₂ 1)
  have tendsto_inv_pow_at_top_zero := h ![2, 3] ⟨0, ![-1, -3], reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], reflection_step (WeightReflectionOrbit.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 tendsto_inv_pow_at_top_zero r1
  simp at s0 s1 tendsto_inv_pow_at_top_zero r1
  obtain ⟨z0, map_zeta_ratio_inv_action⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with exi_122 | exi_122 | exi_122 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with evr_100 | evr_100 | evr_100 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, map_zeta_ratio_inv_action]

theorem integer_weight_type_f_eq_zero (μ : Fin 4 → ℤ) (h : integer_weight_condition F₄ μ) : μ = 0 := by
  have s0 := h _ (local_period_chart_single F₄ 0)
  have s1 := h _ (local_period_chart_single F₄ 1)
  have s2 := h _ (local_period_chart_single F₄ 2)
  have mul_vec_eq_zero_of_det_ne_zero := h _ (local_period_chart_single F₄ 3)
  have tendsto_inv_pow_at_top_zero := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have add_le_mul_add_div := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], reflection_step (reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have mul_pow_add_sq_le := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have polynomial_comparison := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], reflection_step (reflection_step (WeightReflectionOrbit.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have diff_integral_of_matrix_bounds := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have differential_comparison := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], reflection_step (reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have valuation_data_of_base := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], reflection_step (WeightReflectionOrbit.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have h_loc_21239 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], reflection_step (WeightReflectionOrbit.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 mul_vec_eq_zero_of_det_ne_zero tendsto_inv_pow_at_top_zero r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison diff_integral_of_matrix_bounds differential_comparison valuation_data_of_base h_loc_21239
  simp at s0 s1 s2 mul_vec_eq_zero_of_det_ne_zero tendsto_inv_pow_at_top_zero r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison diff_integral_of_matrix_bounds differential_comparison valuation_data_of_base h_loc_21239
  obtain ⟨z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with exi_122 | exi_122 | exi_122 <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with evr_100 | evr_100 | evr_100 <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with blm_100 | blm_100 | blm_100 <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with def_100 | def_100 | def_100 <;>
    omega
  funext j
  fin_cases j <;> simp [z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le]

section root_coroot_compatibility_3
open CartanMatrix

theorem single_vec_mul_eq_row {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem local_period_chart_sub_single {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : LocalPeriodChart M v) (k : ι) : LocalPeriodChart M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, WeightReflectionOrbit.s m k hm, ?_⟩
  rw [sub_vecMul, single_vec_mul_eq_row, sub_sub]

def integer_vector_coefficient {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem integer_vector_coefficient_fin {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = integer_vector_coefficient v j.val := by
  simp [integer_vector_coefficient, j.isLt]

theorem sum_ite_eq_vector_coefficient {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = integer_vector_coefficient v p := by
  unfold integer_vector_coefficient
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem integer_vector_coefficient_sub_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    integer_vector_coefficient (v - Pi.single k c) p = integer_vector_coefficient v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold integer_vector_coefficient
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem integer_vector_coefficient_add_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    integer_vector_coefficient (v + Pi.single k c) p = integer_vector_coefficient v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold integer_vector_coefficient
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem interval_vector_apply {N : ℕ} (s : ℤ) (a b p : ℕ) :
    integer_vector_coefficient (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold integer_vector_coefficient; by_cases h : p < N <;> simp [h]

theorem vec_mul_cartan_apply_1 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * integer_vector_coefficient v k.val - (if 0 < k.val then integer_vector_coefficient v (k.val - 1) else 0)
      - integer_vector_coefficient v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then integer_vector_coefficient v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_ite_eq_vector_coefficient]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq_vector_coefficient, sum_ite_eq_vector_coefficient, e2]

def integer_sequence_condition (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem type_a_cartan_mul_vec {N : ℕ} {x : ℕ → ℤ} (h : integer_sequence_condition N x) (k : ℕ) (hk : k < N) :
    integer_sequence_condition N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, h_le_3292, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, h_le_3292, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases curve_point_vanishing_of_fiber_hypotheses : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, h_le_3292, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases integer_ring_criterion_of_saturation : k = a
  · exact ⟨a + 1, b, s, by omega, h_le_3292, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases curve_point_bound_of_auxiliary_bounds : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, h_le_3292, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem type_a_coeff_condition {N : ℕ} {v : Fin N → ℤ} (h : LocalPeriodChart (A N) v) : integer_sequence_condition N (integer_vector_coefficient v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold integer_vector_coefficient
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, single_vec_mul_eq_row]
    rw [e1, ← sub_sub]
    have := type_a_cartan_mul_vec ih k.val k.isLt
    convert this using 1; funext p; rw [integer_vector_coefficient_sub_single, vec_mul_cartan_apply_1]

def cartan_sequence_condition (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem type_a_reflection_apply {N : ℕ} {y : ℕ → ℤ} (h : cartan_sequence_condition N y) (k : ℕ) (hk : k < N) :
    cartan_sequence_condition N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem type_a_orbit_coefficients {N : ℕ} {m : Fin N → ℤ}
    (h : WeightReflectionOrbit (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : cartan_sequence_condition N (integer_vector_coefficient m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [integer_vector_coefficient]⟩
  | s m k hm ih =>
    have := type_a_reflection_apply ih k.val k.isLt
    convert this using 1; funext p
    simp only [integer_vector_coefficient_add_single, Pi.sub_apply, vec_mul_cartan_apply_1]

theorem type_a_interval_chart_succ {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    LocalPeriodChart (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := local_period_chart_single (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := local_period_chart_sub_single (type_a_interval_chart_succ (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, vec_mul_cartan_apply_1]
    simp only [interval_vector_apply, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem type_a_interval_chart {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    LocalPeriodChart (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact type_a_interval_chart_succ a d hb

theorem ab_type_a (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_arg_14705 : ∀ μ ∈ 𝓜, integer_weight_condition (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v wed_100
    obtain ⟨a, b, s, hab, h_le_3292, hs, hx⟩ := type_a_coeff_condition wed_100
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_vector_coefficient, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := type_a_orbit_coefficients hm
    obtain ⟨b', hb', hx'⟩ := type_a_orbit_coefficients hm'
    have hM := h_arg_14705 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (type_a_interval_chart b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (type_a_interval_chart b b' hgt hb'))

end root_coroot_compatibility_3

section aeval_congruence_differentiability_condition
open CartanMatrix

theorem integer_coefficient_eq_ite {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    integer_vector_coefficient (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold integer_vector_coefficient; split_ifs <;> rfl

theorem vec_mul_cartan_apply {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * integer_vector_coefficient v k.val - (if 0 < k.val then integer_vector_coefficient v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * integer_vector_coefficient v (k.val + 1) else integer_vector_coefficient v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then integer_vector_coefficient v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_ite_eq_vector_coefficient]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ite_eq_vector_coefficient, sum_ite_eq_vector_coefficient, e2]
  split_ifs <;> ring

theorem coefficient_neighbor_difference {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * integer_vector_coefficient v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * integer_vector_coefficient v (k.val - 1) else integer_vector_coefficient v (k.val - 1)) else 0)
      - integer_vector_coefficient v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * integer_vector_coefficient v (k.val - 1) else integer_vector_coefficient v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, sum_ite_eq_vector_coefficient]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq_vector_coefficient, sum_ite_eq_vector_coefficient, e2]

theorem vec_mul_sub_single {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : LocalPeriodChart X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    LocalPeriodChart X (fun j : Fin N => g j.val) := e ▸ local_period_chart_sub_single h k

def cartan_support_condition (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem type_b_cartan_mul_vec {N : ℕ} {y : ℕ → ℤ} (h : cartan_support_condition N y) (k : ℕ) (hk : k < N) :
    cartan_support_condition N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases val_151 : p + 1 < N
      · have h3 := hd (p + 1) val_151
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem type_b_coeff_condition {N : ℕ} {v : Fin N → ℤ} (h : LocalPeriodChart (B N) v) : cartan_support_condition N (integer_vector_coefficient v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold integer_vector_coefficient; rw [dif_neg (by omega)]
    · have e : ∀ q, integer_vector_coefficient (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold integer_vector_coefficient
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, single_vec_mul_eq_row]
    rw [e1, ← sub_sub]
    have := type_b_cartan_mul_vec ih k.val k.isLt
    convert this using 1; funext p; rw [integer_vector_coefficient_sub_single, coefficient_neighbor_difference]

def cartan_difference_condition (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem type_c_reflection_closed {N : ℕ} {y : ℕ → ℤ} (h : cartan_difference_condition N y) (k : ℕ) (hk : k < N) :
    cartan_difference_condition N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have frame_residual := hy k; have mixed_anticommutator_eq_scaled_delta := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases curve_point_vanishing_of_fiber_hypotheses : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have frame_residual := hy k; have mixed_anticommutator_eq_scaled_delta := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases curve_point_vanishing_of_fiber_hypotheses : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem type_c_orbit_coefficients {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : WeightReflectionOrbit (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : cartan_difference_condition N (integer_vector_coefficient m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [integer_vector_coefficient]⟩
  | s m k hm ih =>
    have := type_c_reflection_closed ih k.val k.isLt
    convert this using 1; funext p
    simp only [integer_vector_coefficient_add_single, Pi.sub_apply, vec_mul_cartan_apply]

theorem local_chart_of_coordinate_update {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : LocalPeriodChart X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    LocalPeriodChart X (fun j : Fin N => g j.val) := by
  have := local_period_chart_sub_single h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem local_period_chart_congr {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : LocalPeriodChart X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    LocalPeriodChart X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def integer_matrix_coefficient (i p : ℕ) : ℤ := if p = i then 1 else 0

def integer_matrix_entry (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem local_period_chart_row {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    LocalPeriodChart X (fun j : Fin N => integer_matrix_coefficient i j.val) := by
  convert local_period_chart_single X ⟨i, hi⟩ using 1; funext j; simp [integer_matrix_coefficient, Pi.single_apply, Fin.ext_iff]

theorem type_c_difference_chart {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    LocalPeriodChart (C N) (fun j : Fin N => integer_matrix_entry a (a + 1 + d) j.val)
  | 0, hN => local_period_chart_congr _ (local_period_chart_row (C N) a (by omega)) (fun p _ => by simp only [integer_matrix_coefficient, integer_matrix_entry]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := integer_matrix_entry a (a + 1 + d)) _ (type_c_difference_chart (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [vec_mul_cartan_apply]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, integer_matrix_entry]; omega)

theorem integer_entries_local_period_chart {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    LocalPeriodChart (C N) (fun j : Fin N => integer_matrix_entry a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact type_c_difference_chart a d (by omega)

def local_integer_factor (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem type_c_terminal_period_chart {N : ℕ} (hN : 2 ≤ N) : LocalPeriodChart (C N) (fun j : Fin N => local_integer_factor N (N - 2) (N - 1) j.val) :=
  local_chart_of_coordinate_update (N := N) (f := integer_matrix_coefficient (N - 2)) _ (local_period_chart_row (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [vec_mul_cartan_apply]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, local_integer_factor, integer_matrix_coefficient]; omega)

theorem type_c_terminal_chart {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    LocalPeriodChart (C N) (fun j : Fin N => local_integer_factor N (N - 2 - d) (N - 1) j.val)
  | 0, hN => local_period_chart_congr _ (type_c_terminal_period_chart (N := N) hN) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := local_integer_factor N (N - 2 - d) (N - 1)) _ (type_c_terminal_chart (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [vec_mul_cartan_apply]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, local_integer_factor]; omega)

theorem local_period_chart_of_gap {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    LocalPeriodChart (C N) (fun j : Fin N => local_integer_factor N a (N - 1 - d) j.val)
  | 0, hN => local_period_chart_congr _ (type_c_terminal_chart (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := local_integer_factor N a (N - 1 - d)) _ (local_period_chart_of_gap (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vec_mul_cartan_apply]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, local_integer_factor]; omega)

theorem type_c_diagonal_chart {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    LocalPeriodChart (C N) (fun j : Fin N => local_integer_factor N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => local_period_chart_congr _ (local_period_chart_row (C N) (N - 1) (by omega)) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := local_integer_factor N (N - 1 - d) (N - 1 - d)) _ (type_c_diagonal_chart (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vec_mul_cartan_apply]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, local_integer_factor]; omega)

theorem local_period_chart_of_indices {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    LocalPeriodChart (C N) (fun j : Fin N => local_integer_factor N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact local_period_chart_congr _ (local_period_chart_of_gap (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)
  · subst h
    exact local_period_chart_congr _ (type_c_diagonal_chart (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)
  · exact local_period_chart_congr _ (local_period_chart_of_gap (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [local_integer_factor, integer_matrix_coefficient]; omega)

theorem ab_type_c (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_arg_14705 : ∀ μ ∈ 𝓜, integer_weight_condition (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v wed_100
    obtain ⟨_, hd⟩ := type_b_coeff_condition wed_100
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_vector_coefficient, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := h_arg_14705 μ hμ
    have use : ∀ f : ℕ → ℤ, LocalPeriodChart (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → integer_vector_coefficient m p - integer_vector_coefficient m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hf _ j.isLt]
    have intermediate_field_ideal_bound : ∀ f : ℕ → ℤ, (∀ p, p < N → integer_vector_coefficient m p - integer_vector_coefficient m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hf _ j.isLt]
    rcases type_c_orbit_coefficients hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases type_c_orbit_coefficients hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (integer_entries_local_period_chart b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold integer_matrix_entry; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hx, hx']; simp)
      · exact use _ (integer_entries_local_period_chart a b h (by omega)) (Or.inr (intermediate_field_ideal_bound _ fun p _ => by rw [hx, hx']; unfold integer_matrix_entry; omega))
    · exact use _ (local_period_chart_of_indices b a hb ha) (Or.inr (intermediate_field_ideal_bound _ fun p _ => by rw [hx, hx']; unfold local_integer_factor; omega))
    · exact use _ (local_period_chart_of_indices a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold local_integer_factor; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (integer_entries_local_period_chart a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold integer_matrix_entry; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, integer_vector_coefficient_fin m, integer_vector_coefficient_fin m', hx, hx']; simp)
      · exact use _ (integer_entries_local_period_chart b a h (by omega)) (Or.inr (intermediate_field_ideal_bound _ fun p _ => by rw [hx, hx']; unfold integer_matrix_entry; omega))

end aeval_congruence_differentiability_condition

section h_arg_10
open CartanMatrix

theorem integer_coefficient_sub {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : integer_vector_coefficient (v - w) p = integer_vector_coefficient v p - integer_vector_coefficient w p := by
  unfold integer_vector_coefficient; split_ifs <;> simp

def cartan_boundary_condition (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant : ℤ, a < N ∧ b < N ∧ (uniform_bound_self_adjoint_integral_matrix = 1 ∨ uniform_bound_self_adjoint_integral_matrix = -1) ∧
  (exists_subst_hom_preserving_constant = 1 ∨ exists_subst_hom_preserving_constant = -1) ∧ (a ≠ b ∨ uniform_bound_self_adjoint_integral_matrix = exists_subst_hom_preserving_constant) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then uniform_bound_self_adjoint_integral_matrix else 0) + (if b ≤ p then exists_subst_hom_preserving_constant else 0) else if p + 1 = N then (uniform_bound_self_adjoint_integral_matrix + exists_subst_hom_preserving_constant) / 2 else 0

theorem type_c_cartan_mul_vec {N : ℕ} {y : ℕ → ℤ} (h : cartan_boundary_condition N y) (k : ℕ) (hk : k < N) :
    cartan_boundary_condition N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, uniform_bound_self_adjoint_integral_matrix, exists_subst_hom_preserving_constant, ha, hb, hsa, qua_113, hab, hy⟩ := h
  have frame_residual := hy k; have mixed_anticommutator_eq_scaled_delta := hy (k - 1); have y2 := hy (k + 1)
  have ope_100 : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have polynomial_family_relation_of_det_bound : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases val_151 : k + 1 < N
  · obtain ⟨a', ha'⟩ := ope_100 a
    obtain ⟨b', hb'⟩ := ope_100 b
    refine ⟨a', b', uniform_bound_self_adjoint_integral_matrix, exists_subst_hom_preserving_constant, by omega, by omega, hsa, qua_113, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', h_le_7684⟩ := polynomial_family_relation_of_det_bound a uniform_bound_self_adjoint_integral_matrix
    obtain ⟨local_sub_lt, h_loc_6774⟩ := polynomial_family_relation_of_det_bound b exists_subst_hom_preserving_constant
    refine ⟨a, b, sa', local_sub_lt, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem type_c_coeff_condition {N : ℕ} {v : Fin N → ℤ} (h : LocalPeriodChart (C N) v) : cartan_boundary_condition N (integer_vector_coefficient v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, integer_vector_coefficient (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold integer_vector_coefficient
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, single_vec_mul_eq_row]
    rw [e1, ← sub_sub]
    have := type_c_cartan_mul_vec ih k.val k.isLt
    convert this using 1; funext p; rw [integer_vector_coefficient_sub_single, vec_mul_cartan_apply]

def cartan_coordinate_condition (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem type_b_reflection_closed {N : ℕ} {y : ℕ → ℤ} (h : cartan_coordinate_condition N y) (k : ℕ) (hk : k < N) :
    cartan_coordinate_condition N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases val_151 : p + 1 < N
      · have h3 := hd (p + 1) val_151
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem type_b_orbit_coefficients {N : ℕ} {m : Fin N → ℤ}
    (h : WeightReflectionOrbit (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : cartan_coordinate_condition N (integer_vector_coefficient m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [integer_vector_coefficient], fun p _ => by simp [integer_vector_coefficient]⟩
  | s m k hm ih =>
    have := type_b_reflection_closed ih k.val k.isLt
    convert this using 1; funext p
    simp only [integer_vector_coefficient_add_single, Pi.sub_apply, coefficient_neighbor_difference]

def integer_matrix_entry_2 (N a b p : ℕ) : ℤ := integer_matrix_entry a N p + integer_matrix_entry b N p

theorem type_b_tail_chart {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry (N - 1 - d) N j.val)
  | 0, hN => local_period_chart_congr _ (local_period_chart_row (B N) (N - 1) (by omega)) (fun p _ => by simp only [integer_matrix_coefficient, integer_matrix_entry]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := integer_matrix_entry (N - 1 - d) N) _ (type_b_tail_chart (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [coefficient_neighbor_difference]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, integer_matrix_entry]; omega)

theorem type_b_period_chart {N : ℕ} (i : ℕ) (hi : i < N) : LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry i N j.val) :=
  local_period_chart_congr _ (type_b_tail_chart (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [integer_matrix_entry]; omega)

theorem type_b_difference_chart_succ {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry a (a + 1 + d) j.val)
  | 0, hN => local_period_chart_congr _ (local_period_chart_row (B N) a (by omega)) (fun p _ => by simp only [integer_matrix_coefficient, integer_matrix_entry]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := integer_matrix_entry a (a + 1 + d)) _ (type_b_difference_chart_succ (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [coefficient_neighbor_difference]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, integer_matrix_entry]; omega)

theorem type_b_difference_chart {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact type_b_difference_chart_succ a d (by omega)

theorem type_b_sum_chart {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry_2 N a (N - 1 - d) j.val)
  | 0, hN => local_chart_of_coordinate_update (N := N) (f := integer_matrix_entry a (N - 1)) _ (type_b_difference_chart (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [coefficient_neighbor_difference]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, integer_matrix_entry, integer_matrix_entry_2]; omega)
  | d + 1, hN => local_chart_of_coordinate_update (N := N) (f := integer_matrix_entry_2 N a (N - 1 - d)) _ (type_b_sum_chart (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [coefficient_neighbor_difference]; simp only [integer_coefficient_eq_ite]; simp only [Fin.val_mk, integer_matrix_entry, integer_matrix_entry_2]; omega)

theorem local_period_chart_type_b {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : LocalPeriodChart (B N) (fun j : Fin N => integer_matrix_entry_2 N a b j.val) :=
  local_period_chart_congr _ (type_b_sum_chart (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [integer_matrix_entry_2, integer_matrix_entry]; omega)

theorem ab_type_b (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (h_arg_14705 : ∀ μ ∈ 𝓜, integer_weight_condition (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v wed_100
    obtain ⟨a, b, uniform_bound_self_adjoint_integral_matrix, exists_subst_hom_preserving_constant, ha, hb, hsa, qua_113, hab, hy⟩ := type_c_coeff_condition wed_100
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = integer_vector_coefficient v (N - 1) := by
      rw [← sum_ite_eq_vector_coefficient]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := h_arg_14705 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => integer_matrix_entry i N j.val) ⬝ᵥ μ with h_loc_13165
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (type_b_period_chart i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => integer_matrix_entry i j q.val) ⬝ᵥ μ := by
        simp only [h_loc_13165]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, integer_matrix_entry]; omega
      rw [e]; exact hM _ (type_b_difference_chart i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => integer_matrix_entry_2 N i j q.val) ⬝ᵥ μ := by
        simp only [h_loc_13165]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (local_period_chart_type_b i j hij hj)
    have int_109 : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => integer_matrix_entry p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, integer_matrix_entry]; omega
      simp only [h_loc_13165]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => integer_matrix_entry j.val N q.val) - (fun q : Fin N => integer_matrix_entry (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, integer_matrix_entry, Pi.single_apply, Fin.ext_iff]; omega
      simp only [h_loc_13165]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := type_b_orbit_coefficients hm
    obtain ⟨_, hd'⟩ := type_b_orbit_coefficients hm'
    by_cases szp_100 : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, szp_100 j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [szp_100 _ h]; simp
        · rw [int_109 _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at szp_100
      obtain ⟨i0, mul_vec_mem_kernel, eva_108⟩ := szp_100
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 mul_vec_mem_kernel; rw [abs_le] at this; omega
      have h_mem_592 : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h mul_vec_mem_kernel; have h2 := hP j i0 h mul_vec_mem_kernel; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have h_loc_15202 : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact h_mem_592 p hp h
        · rw [int_109 p (by omega), if_neg (by omega)]
      have h_le_3748 : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, h_loc_15202 j.val, h_loc_15202 (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (integer_vector_coefficient (m - m') i0 - (if 0 < i0 then integer_vector_coefficient (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * integer_vector_coefficient (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← sum_ite_eq_vector_coefficient, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then integer_vector_coefficient (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← sum_ite_eq_vector_coefficient, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 mul_vec_mem_kernel
      have a2 := hd' i0 mul_vec_mem_kernel
      rw [h_le_3748, key, integer_coefficient_sub, integer_coefficient_sub]
      rcases hε with h | h <;> rw [h] <;> omega

end h_arg_10

section level_growth_condition
open CartanMatrix

theorem integer_weight_reflection {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : integer_weight_condition M μ) (k : ι) : integer_weight_condition M (μ - μ k • fun j => M j k) := by
  intro v wed_100
  have h1 := h _ (local_period_chart_sub_single wed_100 k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem type_e_eight_weight_eq_zero (μ : Fin 8 → ℤ) (h : integer_weight_condition E₈ μ) : μ = 0 := by
  have exists_subst_hom_preserving_constant : ∀ μ : Fin 8 → ℤ, integer_weight_condition E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (local_period_chart_single E₈ i)
  have hθ : LocalPeriodChart E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (reflection_step (WeightReflectionOrbit.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, integer_weight_condition E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := exists_subst_hom_preserving_constant μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have matrix_submodule_bound_combined := this 3
    have integral_base_of_positive_level := this 4; have valuation_of_lie_reduction_1 := this 5; have polynomial_criterion_of_valuation_reduction := this 6; have prime_condition_of_torsion_uniformization := this 7
    rw [abs_le] at t0 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, integer_weight_condition E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, integer_weight_condition E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ eva_108
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp eva_108
      have r := hμ _ hθ
      have := exists_subst_hom_preserving_constant μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have matrix_submodule_bound_combined := this 3
      have integral_base_of_positive_level := this 4; have valuation_of_lie_reduction_1 := this 5; have polynomial_criterion_of_valuation_reduction := this 6; have prime_condition_of_torsion_uniformization := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have analytic_complexity_bound := hdom 4; have valuation_bound_of_zero_free_polydisc := hdom 5; have derivation_six_eq_zero := hdom 6; have h_loc_23559 := hdom 7
      rw [abs_le] at t0 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have val_151 := exists_subst_hom_preserving_constant μ hμ k
      rw [abs_le] at val_151
      refine ⟨μ - μ k • fun j => E₈ j k, integer_weight_reflection hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, integer_weight_condition E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ eva_108 hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ eva_108
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ eva_108 hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ eva_108
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra eva_108
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h eva_108 (Int.self_le_toNat _)

end level_growth_condition

section cross_ratios_in_subfield
open CartanMatrix

theorem classical_matrix_criterion (hD : dynkin_type_classification)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, integer_weight_condition (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, integer_weight_condition (C N) μ) → Ab (C N) 𝓜) : integral_commutator_matrix_condition := by
  intro r M 𝓜 hM h_arg_14705 ⟨mu_ne_zero, hμ0, eva_108⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) eva_108
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, integer_weight_condition M μ → integer_weight_condition X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact integer_weight_reindex (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have norm_bound_operator_action : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, integer_weight_condition X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact ab_of_reindex e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (h_arg_14705 μ hμ)))
    have inner_monomial_action : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, integer_weight_condition X μ → μ = 0) → False := by
      intro s X e he hX
      apply eva_108
      have h0 := hX _ (push X e (pull X e he) mu_ne_zero (h_arg_14705 mu_ne_zero hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | abv_100 | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (norm_bound_operator_action _ e he (ab_type_a _ (by omega)))
    · exact Or.inl (norm_bound_operator_action _ e he (hB _ (by omega)))
    · exact Or.inl (norm_bound_operator_action _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl abv_100)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (inner_monomial_action _ e he type_e_eight_weight_eq_zero).elim
    · exact (inner_monomial_action _ e he integer_weight_type_f_eq_zero).elim
    · exact (inner_monomial_action _ e he integer_weight_type_g_eq_zero).elim

theorem matrix_criterion_of_type_d (hD : dynkin_type_classification) : integral_commutator_matrix_condition := classical_matrix_criterion hD ab_type_b ab_type_c

theorem intermediate_field_matrix_condition_holds_3 : integral_commutator_matrix_condition := matrix_criterion_of_type_d finite_scale_index.LT.intermediate_field_matrix_condition_holds_1

end cross_ratios_in_subfield

end finite_scale_index.Lie
