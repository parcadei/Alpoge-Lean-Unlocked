module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M64375

@[expose] public section

open Finset

namespace Ari_102

namespace GrowthScale
variable {O : GrowthScale} {p q : ℝ → ℕ → Prop}

def StableLiftFamily (O : GrowthScale) (p : ℝ → ℕ → Prop) : Prop :=
  ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → p C n

theorem StableLiftFamily.mono (h : O.StableLiftFamily p) (hpq : ∀ C, 1 ≤ C → ∀ n, p C n → q C n) : O.StableLiftFamily q := by
  obtain ⟨n₀, hn₀, h⟩ := h
  exact ⟨n₀, hn₀, fun C hC n hn => hpq C hC n (h C hC n hn)⟩

theorem StableLiftFamily.eve_100 (h : O.StableLiftFamily p) (h' : O.StableLiftFamily q) : O.StableLiftFamily fun C n => p C n ∧ q C n := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  obtain ⟨k, hk, hfg⟩ := O.max f hf g hg
  exact ⟨k, hk, fun C hC n hn =>
    ⟨h C hC n ((hfg C hC).1.trans hn), h' C hC n ((hfg C hC).2.trans hn)⟩⟩

theorem eventual_lower_bound_stable (O : GrowthScale) (n₁ : ℝ) : O.StableLiftFamily fun _ n => n₁ ≤ n :=
  ⟨fun _ => n₁, O.const n₁, fun _ _ _ hn => hn⟩

theorem StableLiftFamily.eval_weighted_homogeneous_scale (h : O.StableLiftFamily p) {K : ℝ} (hK : 1 ≤ K) :
    O.StableLiftFamily fun C n => K * C ≤ n ∧ ∀ l : ℕ, n ≤ K * l → p (K * C) l := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hfg⟩ := O.max f hf _ (O.const 0)
  obtain ⟨k, hk, hgk⟩ := O.lin g hg K hK
  refine ⟨k, hk, fun C hC n hn => ?_⟩
  have hKC : 1 ≤ K * C := by nlinarith
  obtain ⟨h1, h2⟩ := hfg (K * C) hKC
  have h3 := hgk C hC
  have hg0 : 0 ≤ K * g (K * C) := mul_nonneg (by linarith) h2
  refine ⟨by linarith, fun l hl => h _ hKC l (h1.trans ?_)⟩
  exact le_of_mul_le_mul_left (by linarith) (by linarith : (0 : ℝ) < K)

theorem StableLiftFamily.stable_lift_rescale (h : O.StableLiftFamily p) {K : ℝ} (hK : 1 ≤ K) :
    O.StableLiftFamily fun C n => K * C ≤ n ∧ p (K * C) n :=
  (h.eval_weighted_homogeneous_scale hK).mono fun _ _ n hn => ⟨hn.1, hn.2 n (le_mul_of_one_le_left n.cast_nonneg hK)⟩

end GrowthScale

namespace LogarithmicSum

theorem exp_neg_add_exp_neg_le {a a' b : ℝ} (h : b + 1 ≤ a) (h' : b + 1 ≤ a') :
    Real.exp (-a) + Real.exp (-a') ≤ Real.exp (-b) := by
  have h1 : Real.exp (-a) ≤ Real.exp (-b - 1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a') ≤ Real.exp (-b - 1) := Real.exp_le_exp.2 (by linarith)
  have he : Real.exp (-b) = Real.exp (-b - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (-b - 1)]

theorem valuation_le_of_comap_le_pow (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

theorem auxiliary_product_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (x * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (valuation_le_of_comap_le_pow x) n

theorem linear_le_exp_of_threshold {r η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 2 * r / η ^ 2 ≤ n) :
    r * n ≤ Real.exp (η * n) := by
  have h1 : 2 * r ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 hn
  nlinarith [Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg),
    mul_nonneg hη.le n.cast_nonneg, mul_nonneg (sub_nonneg.2 h1) n.cast_nonneg]

theorem exists_indep_uniform_split {η C : ℝ} (hη : 0 < η) (hC : 1 ≤ C) {n : ℕ} (h_le_1542 : C ≤ n)
    (hn : (9 + 4 / η ^ 2) / η ≤ n) :
    ∃ a : ℕ, (a : ℝ) ≤ Real.exp (2 * (η * n)) ∧
      Real.exp (η * n) * Real.exp (Real.exp (η * n)) ^ 2 / 2 ^ a ≤ Real.exp (-(C * n + 1)) := by
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_loc_10874 : 0 ≤ η * n := mul_nonneg hη.le form_nonneg_of_mem
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (η * n) := ⟨_, rfl⟩
  rw [← hE]
  have number_field_polynomial_4 : 1 ≤ E := hE ▸ Real.one_le_exp h_loc_10874
  have hle : η * n ≤ E := hE ▸ valuation_le_of_comap_le_pow _
  have h_loc_102 : 9 + 4 / η ^ 2 ≤ E := by linarith [(div_le_iff₀ hη).1 hn]
  have h_le_1542 : 2 * C * n ≤ 4 / η ^ 2 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hE ▸ Real.quadratic_le_exp_of_nonneg h_loc_10874,
      mul_le_mul_of_nonneg_right h_le_1542 (by positivity : (0 : ℝ) ≤ n * η ^ 2)]
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + C * n + η * n + 2 * E := ⟨_, rfl⟩
  refine ⟨⌈2 * b⌉₊, ?_, ?_⟩
  · have ha := Nat.ceil_lt_add_one (by nlinarith : 0 ≤ 2 * b)
    rw [show 2 * (η * n) = η * n + η * n by ring, Real.exp_add, ← hE]
    nlinarith
  · have h2 : Real.exp (1 / 2) ≤ 2 :=
      (Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])).trans_eq (Real.exp_log two_pos)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp b ≤ 2 ^ ⌈2 * b⌉₊ := by
      calc Real.exp b ≤ Real.exp (⌈2 * b⌉₊ * (1 / 2)) :=
            Real.exp_le_exp.2 (by linarith [Nat.le_ceil (2 * b)])
        _ ≤ 2 ^ ⌈2 * b⌉₊ := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 _
    have : E * Real.exp E ^ 2 = Real.exp (-(C * n + 1)) * Real.exp b := by
      rw [hb, hE, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [div_le_iff₀ (by positivity), this]
    gcongr

end LogarithmicSum

end Ari_102
