module
public import P.ExistsIntegralSpecialLinearLift_M96763

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem two_mul_le_exp_sub_exp_neg {z : ℝ} (hz : 0 ≤ z) : 2 * z ≤ exp z - exp (-z) := by
  have h := Real.self_le_sinh_iff.mpr hz
  rw [Real.sinh_eq] at h
  linarith

private theorem matrix_family_sum_bound {v : ℝ} (wed_100 : 0 < v) (M : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, exp (-(v * (a * d))) ≤ exp (-(v * a / 2)) / v := by
  set s := exp (-(v * a / 2)) with hs
  have h_lt_942 : (0 : ℝ) < a := by exact_mod_cast ha
  have hva : 0 < v * a := mul_pos wed_100 h_lt_942
  have hs0 : 0 < s := exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have det_eq_weight_two_minor : s ^ 2 < 1 := by nlinarith
  have h_loc_5629 : ∀ d : ℕ, exp (-(v * (a * d))) = (s ^ 2) ^ d := by
    intro d
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [h_loc_5629]
  have h_loc_24468 : ∑ d ∈ Finset.Icc 1 M, (s ^ 2) ^ d ≤ (s ^ 2) ^ 1 / (1 - s ^ 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact geom_sum_Ico_le_of_lt_one (by positivity) det_eq_weight_two_minor
  have hE : exp (v * a / 2) * s = 1 := by rw [hs, ← Real.exp_add]; simp
  have h_loc_21203 := two_mul_le_exp_sub_exp_neg (z := v * a / 2) (by linarith)
  rw [← hs] at h_loc_21203
  have hlo_102 : (a : ℝ) * s ^ 2 * v ≤ s * (1 - s ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_21203 (sq_nonneg s)
    have h2 : (exp (v * a / 2) - s) * s ^ 2 = s * (1 - s ^ 2) := by
      linear_combination s * hE
    nlinarith
  calc (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, (s ^ 2) ^ d ≤ a * ((s ^ 2) ^ 1 / (1 - s ^ 2)) :=
        mul_le_mul_of_nonneg_left h_loc_24468 h_lt_942.le
    _ ≤ s / v := by
        rw [pow_one, ← mul_div_assoc, div_le_div_iff₀ (by linarith) wed_100]
        exact hlo_102

private theorem weighted_double_exp_sum_le {v : ℝ} (wed_100 : 0 < v) (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (a : ℝ) * exp (-(v * (a * d))) ≤ 2 / v ^ 2 := by
  set r := exp (-(v / 2)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_loc_5629 : ∀ a : ℕ, exp (-(v * a / 2)) / v = r ^ a / v := by
    intro a
    rw [hr, ← Real.exp_nat_mul]
    congr 2
    ring
  have hE : exp (v / 2) * r = 1 := by rw [hr, ← Real.exp_add]; simp
  have coefficient_linear_map_3 := Real.add_one_le_exp (v / 2)
  have hrv : r * v ≤ 2 * (1 - r) := by nlinarith
  calc ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (a : ℝ) * exp (-(v * (a * d)))
        = ∑ a ∈ Finset.Icc 1 M, (a : ℝ) * ∑ d ∈ Finset.Icc 1 M, exp (-(v * (a * d))) := by
          simp_rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, exp (-(v * a / 2)) / v :=
          Finset.sum_le_sum fun a ha => matrix_family_sum_bound wed_100 M (Finset.mem_Icc.mp ha).1
    _ = (∑ a ∈ Finset.Icc 1 M, r ^ a) / v := by
          simp_rw [h_loc_5629, Finset.sum_div]
    _ ≤ (r ^ 1 / (1 - r)) / v := by
          gcongr
          rw [← Finset.Ico_add_one_right_eq_Icc]
          exact geom_sum_Ico_le_of_lt_one hr0.le hr1
    _ ≤ 2 / v ^ 2 := by
          rw [pow_one, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
private theorem sum_over_divisible_le_sum_multiples {n : ℕ} (hn : 0 < n) (M : ℕ) {g : ℕ → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ Finset.Icc 1 M, (if n ∣ a then g a else 0) ≤ ∑ a ∈ Finset.Icc 1 M, g (n * a) := by
  rw [← Finset.sum_filter]
  calc ∑ a ∈ (Finset.Icc 1 M).filter (n ∣ ·), g a
        ≤ ∑ a ∈ (Finset.Icc 1 M).image (n * ·), g a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hg a
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_Icc] at hx
          obtain ⟨⟨hx1, h_loc_19113⟩, y, rfl⟩ := hx
          refine Finset.mem_image.mpr ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos y with h | h
            · simp [h] at hx1
            · exact h
          · exact le_trans (Nat.le_mul_of_pos_left y hn) h_loc_19113
    _ = ∑ a ∈ Finset.Icc 1 M, g (n * a) :=
          Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hn h

private theorem sum_multiples_le_double_sum {n : ℕ} (hn : 0 < n) (M : ℕ) {f : ℕ → ℕ → ℝ}
    (hf : ∀ a d, 0 ≤ f a d) :
    ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ a ∧ n ∣ d then f a d else 0) ≤
      ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, f (n * a) (n * d) := by
  calc ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ a ∧ n ∣ d then f a d else 0)
        = ∑ a ∈ Finset.Icc 1 M,
            (if n ∣ a then ∑ d ∈ Finset.Icc 1 M, (if n ∣ d then f a d else 0) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha <;> simp [ha]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, (if n ∣ d then f (n * a) d else 0) :=
          sum_over_divisible_le_sum_multiples hn M fun a => Finset.sum_nonneg fun d _ => by
            split_ifs <;> simp [hf]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, f (n * a) (n * d) :=
          Finset.sum_le_sum fun a _ => sum_over_divisible_le_sum_multiples hn M fun d => hf _ _

private theorem matrix_residue_weight_nonneg {p : ℕ} [Fact p.Prime] (ψ X : residue_ring_mod_nat p) (m : ℕ) :
    0 ≤ matrix_residue_weight ψ X m := by
  unfold matrix_residue_weight
  split_ifs <;> positivity

private theorem residue_weight_vanishing_criterion {p : ℕ} [Fact p.Prime] {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {ψ : residue_ring_mod_nat p}
    (h_mem_816 : ∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0)
    (hcong : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0)
    (noe_100 : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * matrix_residue_weight ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧
        (c ψ (-(m : ℤ)) X : ℝ) ≤ 2 * N₀ * matrix_residue_weight ψ X m)
    {m : ℕ} (hm : 0 < m) (X : residue_ring_mod_nat p) :
    0 ≤ c ψ (-(m : ℤ)) X ∧ (c ψ (-(m : ℤ)) X : ℝ) ≤ 2 * N₀ * matrix_residue_weight ψ X m := by
  have hw := matrix_residue_weight_nonneg ψ X m
  by_cases h1 : m ≤ m₀
  · by_cases h2 : (m : ZMod p) = X.det
    · obtain ⟨lo, hi⟩ := noe_100 m X hm h1 h2
      refine ⟨?_, hi⟩
      have : (0 : ℝ) ≤ c ψ (-(m : ℤ)) X := le_trans (by positivity) lo
      exact_mod_cast this
    · have h0 : c ψ (-(m : ℤ)) X = 0 := hcong _ X (by push_cast; exact fun h => h2 (neg_inj.mp h))
      rw [h0]
      exact ⟨le_rfl, by push_cast; positivity⟩
  · have h0 : c ψ (-(m : ℤ)) X = 0 := h_mem_816 _ X (by omega)
    rw [h0]
    exact ⟨le_rfl, by push_cast; positivity⟩

private theorem matrix_residue_weight_formula {p : ℕ} [Fact p.Prime] (t : ZMod p) (a d m : ℕ)
    (b : ZMod p) :
    matrix_residue_weight !![0, -t; 1, 0] (prime_residue_element (a : ℤ) b (d : ℤ)) m ≤
      if b = 0 then exp (-2 * π * m / √p) +
        (if p ∣ a ∧ p ∣ d then exp (-2 * π * m / (p * √p)) else 0) else 0 := by
  have h_loc_7251 : zmod_two_by_two_matrix_pairing (prime_residue_element (a : ℤ) b (d : ℤ)) !![0, -t; 1, 0] = -b := by
    simp [zmod_two_by_two_matrix_pairing, prime_residue_element, Matrix.adjugate_fin_two_of]
  have h_loc_17868 : (∃ k : ZMod p, prime_residue_element (a : ℤ) b (d : ℤ) = k • !![0, -t; 1, 0]) →
      b = 0 ∧ p ∣ a ∧ p ∣ d := by
    rintro ⟨k, hk⟩
    have hlo_156 := congrFun (congrFun hk 1) 0
    simp only [prime_residue_element, Int.cast_natCast, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, Matrix.smul_apply, smul_eq_mul, mul_one] at hlo_156
    subst hlo_156
    have h_loc_19828 := congrFun (congrFun hk 0) 0
    have hei_103 := congrFun (congrFun hk 0) 1
    have h_loc_5274 := congrFun (congrFun hk 1) 1
    simp only [prime_residue_element, Int.cast_natCast, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, mul_zero, cons_val_one, mul_neg, zero_mul,
      neg_zero] at h_loc_19828 hei_103 h_loc_5274
    exact ⟨hei_103, (ZMod.natCast_eq_zero_iff a p).mp h_loc_19828, (ZMod.natCast_eq_zero_iff d p).mp h_loc_5274⟩
  unfold matrix_residue_weight
  rw [h_loc_7251]
  by_cases hb : b = 0
  · subst hb
    simp only [neg_zero, ite_true]
    gcongr
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h_loc_17868 h1).2 h2
    · positivity
    · exact le_rfl
  · have hnl : ¬ ∃ k : ZMod p, prime_residue_element (a : ℤ) b (d : ℤ) = k • !![0, -t; 1, 0] :=
      fun h => hb (h_loc_17868 h).1
    split_ifs with h1 <;>
      first
      | exact absurd h1 (neg_ne_zero.mpr hb)
      | simp

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

theorem modular_expansion_condition_1.residue_pair_coefficient_bound (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) (hψ : ψ.det = t) (k : Fin 2) : residue_pair_coefficient k c ψ m₀ N₀ ≤ 4 * p * N₀ := by
  have h_loc_20390 : (!![0, -t; 1, 0] : residue_ring_mod_nat p).det = t := by simp [Matrix.det_fin_two_of]
  rw [H.residue_pair_coefficient_congr hF hp ht hψ h_loc_20390 k 0]
  obtain ⟨-, -, H'⟩ := H
  obtain ⟨-, -, -, h_mem_816, hcong, -, noe_100, -⟩ := H' _ h_loc_20390
  have hcb : ∀ {m : ℕ}, 0 < m → ∀ X, _ := fun hm X => residue_weight_vanishing_criterion (N₀ := N₀) h_mem_816 hcong noe_100 hm X
  have h_loc_9611 : prime_residue_index (!![0, -t; 1, 0] : residue_ring_mod_nat p) = 1 := by simp [prime_residue_index]
  have he : 0 ≤ residue_integer_value c !![0, -t; 1, 0] m₀ := by
    unfold residue_integer_value
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk => ?_)
    have val_151 := (Finset.mem_Icc.mp hk).1
    have hpos : 0 < (p * k) ^ 2 := pow_pos (Nat.mul_pos (by omega) val_151) 2
    have h0 := (hcb hpos 0).1
    push_cast at h0 ⊢
    exact h0
  have hα : (24 * residue_component_value 0 c !![0, -t; 1, 0] m₀ : ℝ) ≤ 3 * p * N₀ + N₀ := by
    have hp' : (1000 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hsq : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp0
    have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
    have lie_103 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    have h_loc_5629 : ∀ a ∈ Finset.Icc 1 m₀, ∀ d ∈ Finset.Icc 1 m₀,
        ∑ b : ZMod p, (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (prime_residue_element a b d) : ℝ) ≤
          2 * N₀ * ((a : ℝ) * exp (-2 * π * (a * d : ℕ) / √p) +
            if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-2 * π * (a * d : ℕ) / (p * √p)) else 0) := by
      intro a ha d hd
      have hm : 0 < a * d := Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1
      calc ∑ b : ZMod p, (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (prime_residue_element a b d) : ℝ)
          ≤ ∑ b : ZMod p, (a : ℝ) * (2 * N₀ * (if b = 0 then exp (-2 * π * (a * d : ℕ) / √p) +
              (if p ∣ a ∧ p ∣ d then exp (-2 * π * (a * d : ℕ) / (p * √p)) else 0) else 0)) := by
            gcongr with b
            have h := (hcb hm (prime_residue_element a b d)).2
            push_cast at h
            exact h.trans (mul_le_mul_of_nonneg_left (matrix_residue_weight_formula t a d (a * d) b)
              (by positivity))
        _ = _ := by
            rw [Finset.sum_eq_single (0 : ZMod p) (fun b _ hb => by simp [hb]) (by simp)]
            simp only [ite_true]
            split_ifs <;> ring
    set S₁ : ℝ := ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
      (a : ℝ) * exp (-2 * π * (a * d : ℕ) / √p) with hS₁
    set S₂ : ℝ := ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
      (if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-2 * π * (a * d : ℕ) / (p * √p)) else 0) with hS₂
    have hsum : (residue_component_value 0 c !![0, -t; 1, 0] m₀ : ℝ) ≤ 2 * N₀ * (S₁ + S₂) := by
      have h : (residue_component_value 0 c !![0, -t; 1, 0] m₀ : ℝ) = ∑ a ∈ Finset.Icc 1 m₀,
          ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
            (a : ℝ) * (c !![0, -t; 1, 0] (-((a : ℤ) * d)) (prime_residue_element a b d) : ℝ) := by
        simp [residue_component_value, residue_character_sum]
      rw [h]
      calc _ ≤ ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
            2 * N₀ * ((a : ℝ) * exp (-2 * π * (a * d : ℕ) / √p) +
              if p ∣ a ∧ p ∣ d then (a : ℝ) * exp (-2 * π * (a * d : ℕ) / (p * √p)) else 0) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun d hd => h_loc_5629 a ha d hd
        _ = 2 * N₀ * (S₁ + S₂) := by
            simp only [hS₁, hS₂, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have h_le_7246 : S₁ ≤ p / (2 * π ^ 2) := by
      have h := weighted_double_exp_sum_le (v := 2 * π / √p) (by positivity) m₀
      have heq : 2 / (2 * π / √p) ^ 2 = (p : ℝ) / (2 * π ^ 2) := by
        rw [div_pow, hss]
        field_simp
      rw [heq] at h
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      congr 2
      push_cast
      ring
    have h_le_2227 : S₂ ≤ 1 / (2 * π ^ 2) := by
      have h1 := sum_multiples_le_double_sum (n := p) (by omega) m₀
        (f := fun a d => (a : ℝ) * exp (-2 * π * (a * d : ℕ) / (p * √p)))
        (fun a d => by positivity)
      have h2 := weighted_double_exp_sum_le (v := 2 * π * p / √p) (by positivity) m₀
      have heq : (p : ℝ) * (2 / (2 * π * p / √p) ^ 2) = 1 / (2 * π ^ 2) := by
        rw [div_pow, hss]
        field_simp
      calc S₂ ≤ _ := h1
        _ = (p : ℝ) * ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀,
            (a : ℝ) * exp (-(2 * π * p / √p * (a * d))) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          have hx : -2 * π * ((p * a * (p * d) : ℕ) : ℝ) / (p * √p) =
              -(2 * π * p / √p * (a * d)) := by
            push_cast
            field_simp
          simp only [hx]
          push_cast
          ring
        _ ≤ p * (2 / (2 * π * p / √p) ^ 2) := mul_le_mul_of_nonneg_left h2 hp0.le
        _ = 1 / (2 * π ^ 2) := heq
    have hπ : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hfin : 48 * ((p : ℝ) / (2 * π ^ 2) + 1 / (2 * π ^ 2)) ≤ 3 * p + 1 := by
      rw [← add_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hπ (by positivity : (0 : ℝ) < 3 * p + 1)]
    calc (24 * residue_component_value 0 c !![0, -t; 1, 0] m₀ : ℝ) ≤ 24 * (2 * N₀ * (S₁ + S₂)) := by
          linarith
      _ ≤ 24 * (2 * N₀ * ((p : ℝ) / (2 * π ^ 2) + 1 / (2 * π ^ 2))) := by gcongr
      _ = N₀ * (48 * ((p : ℝ) / (2 * π ^ 2) + 1 / (2 * π ^ 2))) := by ring
      _ ≤ N₀ * (3 * p + 1) := by gcongr
      _ = 3 * p * N₀ + N₀ := by ring
  have hα' : 24 * residue_component_value 0 c !![0, -t; 1, 0] m₀ ≤ 3 * p * N₀ + N₀ := by
    exact_mod_cast hα
  have hpe : 0 ≤ (p : ℤ) * residue_integer_value c !![0, -t; 1, 0] m₀ := mul_nonneg (by positivity) he
  simp only [residue_pair_coefficient, h_loc_9611]
  push_cast
  nlinarith

end Corollaries_1
