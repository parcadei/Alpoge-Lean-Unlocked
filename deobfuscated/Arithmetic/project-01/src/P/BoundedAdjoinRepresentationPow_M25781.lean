import P.ScaledWittCoeffMemEvaluationSubmodule_M01594
import P.WittEvaluationSubmoduleLaws_M67324

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V

section h_arg_8620
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem witt_init_coeff_1 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private def witt_shift (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem eq_init_add_iterate_verschiebung (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (witt_shift n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_init_coeff_1]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, witt_shift, WittVector.coeff_mk]
  · intro k
    rw [witt_init_coeff_1]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_add_coeff_eq_init (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [witt_init_coeff_1, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem witt_add_coeff_of_vanishing_1 (x y : WittVector p R) (l : ℕ) (hy : ∀ i ≤ l, y.coeff i = 0) :
    (x + y).coeff l = x.coeff l := by
  rw [witt_add_coeff_eq_init]
  have h0 : WittVector.init (l + 1) y = 0 := by
    ext i
    rw [witt_init_coeff_1, WittVector.zero_coeff]
    split_ifs with h
    · exact hy i (by omega)
    · rfl
  rw [h0, add_zero]
  simp only [witt_init_coeff_1, Nat.lt_succ_self, ↓reduceIte]

variable [CharP R p]

private theorem teichmuller_mul_coeff (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := eq_init_add_iterate_verschiebung g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [witt_init_coeff_1]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * witt_shift 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (witt_shift 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, witt_shift,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

private theorem mul_pow_mem_verschiebung_range (D : WittVector p R) (hD : D.coeff 0 = 0)
    (k : ℕ) (y : WittVector p R) : ∃ z, y * D ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨e, he⟩ : ∃ e, D = WittVector.verschiebung^[1] e :=
    ⟨D.shift 1, WittVector.eq_iterate_verschiebung fun i hi => by
      rw [Nat.lt_one_iff.1 hi]; exact hD⟩
  induction k with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] e, ?_⟩
    rw [pow_succ, ← mul_assoc, hz, he, WittVector.iterate_verschiebung_mul]

end h_arg_8620

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type}
  [CommRing S] [Algebra K S] (x : η → WittVector p S)

omit [CharP K p] in
private theorem bounded_adjoin_zero (c : ℝ) : SeparatingFormFamily.bounded_adjoin_representation p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem bounded_adjoin_representation_pow {c : ℕ} {y : WittVector p S} (hy : SeparatingFormFamily.bounded_adjoin_representation p K n x c y) (k : ℕ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x (k * c : ℕ) (y ^ k) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K n η S x
  induction k with
  | zero =>
    have h := hint 1
    simp only [Int.cast_one] at h
    simpa using h
  | succ k ih =>
    have h := hmul _ _ _ _ ih hy
    rw [pow_succ]
    convert h using 2
    ring_nf

private theorem bounded_adjoin_teichmuller_const (l : η) (hn : 0 < n) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x (1 : ℕ) (WittVector.teichmuller p ((x l).coeff 0)) := by
  obtain ⟨-, -, -, hgen, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K n η S x
  intro i hi
  rcases i with _ | i
  · rw [WittVector.teichmuller_coeff_zero]
    simpa using hgen l 0 hn
  · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    exact Submodule.zero_mem _

end Span

theorem prime_field_condition_holds_1 : scaled_witt_coeff_mem_evaluation_submodule := by
  intro p _ m σ K S η _ _ _ _ w o o' a wed_100 hab j hj
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨-, -, -, hgen, -, log_height_add_le_of_finrank_le, hmul, -⟩ := SeparatingFormFamily.witt_evaluation_submodule_laws p K (m + 1) η S w
  have hu : ((w o).coeff 0)⁻¹ * (w o).coeff 0 = 1 := inv_mul_cancel₀ wed_100
  set v0 := (w o).coeff 0 with height_cons_one_le_sum
  set t := WittVector.teichmuller p (v0 ^ σ) with ht
  set τ := WittVector.teichmuller p (v0⁻¹ ^ σ) with hτ
  have h_loc_18777 : τ * t = 1 := by rw [ht, hτ, ← map_mul, ← mul_pow, hu, one_pow, map_one]
  set D := t - w o ^ σ with hD
  have hD0 : D.coeff 0 = 0 := by
    rw [hD, ← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, ht, WittVector.teichmuller_coeff_zero, sub_self]
  have hrec : a = τ * w o' + a * (τ * D) := by
    have h1 : a * t = w o' + a * D := by rw [← hab, hD]; ring_nf
    calc a = a * (τ * t) := by rw [h_loc_18777, mul_one]
      _ = τ * (a * t) := by ring_nf
      _ = τ * w o' + a * (τ * D) := by rw [h1]; ring_nf
  have hsum : ∀ r, a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      calc a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := ih
        _ = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k +
            (τ * w o' + a * (τ * D)) * (τ * D) ^ r := by rw [← hrec]
        _ = _ := by ring_nf
  have h_loc_5629 : ∀ k ∈ Finset.range (j + 1),
      t ^ (j + 1) * (τ ^ (k + 1) * w o' * D ^ k) = t ^ (j - k) * w o' * D ^ k := by
    intro k hk
    have hk' : j + 1 = (j - k) + (k + 1) := by have := Finset.mem_range.1 hk; omega
    rw [hk', pow_add]
    calc t ^ (j - k) * t ^ (k + 1) * (τ ^ (k + 1) * w o' * D ^ k)
        = t ^ (j - k) * (τ * t) ^ (k + 1) * w o' * D ^ k := by ring_nf
      _ = _ := by rw [h_loc_18777, one_pow, mul_one]
  have hsplit : t ^ (j + 1) * a = ∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k +
      t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1) := by
    conv_lhs => rw [hsum (j + 1)]
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl h_loc_5629]
    ring_nf
  have hlhs : (t ^ (j + 1) * a).coeff j = v0 ^ (σ * (j + 1) * p ^ j) * a.coeff j := by
    rw [ht, ← map_pow, teichmuller_mul_coeff, ← pow_mul, ← pow_mul, mul_assoc]
  obtain ⟨z, hz⟩ := mul_pow_mem_verschiebung_range D hD0 (j + 1) (t ^ (j + 1) * a * τ ^ (j + 1))
  have hei_109 : ∀ i ≤ j, (t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1)).coeff i = 0 := by
    intro i hi
    rw [hz]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)
  rw [← hlhs, hsplit, witt_add_coeff_of_vanishing_1 _ _ _ hei_109]
  have hn : 0 < m + 1 := Nat.succ_pos m
  have h_mem_1658 : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((1 : ℕ) : ℝ) (w o) := by simpa using hgen o
  have h_le_3715 : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((1 : ℕ) : ℝ) (w o') := by simpa using hgen o'
  have htS : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((σ * 1 : ℕ) : ℝ) t := by
    rw [ht, map_pow]
    exact bounded_adjoin_representation_pow w (bounded_adjoin_teichmuller_const w o hn) σ
  have h_mem_2232 : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((σ * 1 : ℕ) : ℝ) D := by
    have h2 := bounded_adjoin_representation_pow w h_mem_1658 σ
    rw [hD, sub_eq_add_neg]
    exact (log_height_add_le_of_finrank_le _ _ _ htS (log_height_add_le_of_finrank_le _ _ _ h2 h2).2).1
  have hS : SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((1 + σ * j : ℕ) : ℝ)
      (∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k) := by
    refine Finset.sum_induction _ (fun y => SeparatingFormFamily.bounded_adjoin_representation p K (m + 1) w ((1 + σ * j : ℕ) : ℝ) y)
      (fun y z hy hz => (log_height_add_le_of_finrank_le _ _ _ hy hz).1) (bounded_adjoin_zero w _) fun k hk => ?_
    have h := hmul _ _ _ _ (hmul _ _ _ _ (bounded_adjoin_representation_pow w htS (j - k)) h_le_3715) (bounded_adjoin_representation_pow w h_mem_2232 k)
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e : (j - k) * (σ * 1) + 1 + k * (σ * 1) = 1 + σ * j := by
      rw [mul_one, add_comm _ 1, add_assoc, ← add_mul, Nat.sub_add_cancel hk', mul_comm]
    rw [← e]
    exact h
  have h := hS j (by omega)
  convert h using 2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
  ring_nf

end w_arith.FixedDegree_1
