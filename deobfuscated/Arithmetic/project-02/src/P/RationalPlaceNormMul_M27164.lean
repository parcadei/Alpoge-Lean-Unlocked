module
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.mv_polynomial_reduction_condition_1
open Matrix w_arith.V.weighted_order_bound
open Fintype (card)

def local_prime_weight_2 (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem local_prime_weight_ne_zero (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : local_prime_weight_2 n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [local_prime_weight_2, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [local_prime_weight_2, Option.elim]
    split_ifs <;> simp [this]

private def prime_finset_up_to (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem mem_bounded_primes_iff {n : ℕ} {q : Nat.Primes} : q ∈ prime_finset_up_to n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def bounded_prime_indices (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((prime_finset_up_to n).map Function.Embedding.some)

private theorem mem_bounded_places_of_weight_ne_one {n M : ℕ} {w : Option Nat.Primes} (h : local_prime_weight_2 n M w ≠ 1) :
    w ∈ bounded_prime_indices n := by
  rcases w with _ | q
  · simp [bounded_prime_indices]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [local_prime_weight_2, hq])
    simp [bounded_prime_indices, mem_bounded_primes_iff, hq]

theorem finite_support_local_prime_weight_sub_one (n M : ℕ) : (Function.support fun w => local_prime_weight_2 n M w - 1).Finite := by
  refine (bounded_prime_indices n).finite_toSet.subset fun w hw => mem_bounded_places_of_weight_ne_one (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem rational_place_norm_one (w : Option Nat.Primes) : rational_place_norm w 1 = 1 := by
  rcases w with _ | q <;> simp [rational_place_norm]

private theorem padic_norm_prime_pow (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem card_prime_set_le_succ (n : ℕ) : (prime_finset_up_to n).card ≤ n + 1 :=
  calc (prime_finset_up_to n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem log_local_prime_weight_lower_bound {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (rational_place_norm (some q) (local_prime_weight_2 n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have tangent_size_one_of_height_axioms : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have com_102 : Real.log (rational_place_norm (some q) (local_prime_weight_2 n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [rational_place_norm, local_prime_weight_2, Option.elim, hq, ↓reduceIte, padic_norm_prime_pow]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have ten_101 : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) ten_101
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [com_102]
  push_cast
  linarith

theorem finsum_log_prime_weight_lower_bound (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (rational_place_norm w (local_prime_weight_2 n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have h_le_912 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (rational_place_norm w (local_prime_weight_2 n M w))) ⊆ ↑(bounded_prime_indices n) := by
    intro w hw
    refine mem_bounded_places_of_weight_ne_one (M := M) fun h => hw ?_
    simp [h, rational_place_norm_one]
  rw [finsum_eq_sum_of_support_subset _ hsub, bounded_prime_indices, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (rational_place_norm none (local_prime_weight_2 n M none)) = -(2 * Real.log M) := by
    simp only [rational_place_norm, local_prime_weight_2, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((prime_finset_up_to n).card : ℝ) * (-T) ≤
      ∑ q ∈ prime_finset_up_to n, Real.log (rational_place_norm (Function.Embedding.some q) (local_prime_weight_2 n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => log_local_prime_weight_lower_bound hM (mem_bounded_primes_iff.1 hq)
  have hcard : ((prime_finset_up_to n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_prime_set_le_succ n) (by positivity)
  rw [hnone]
  nlinarith

private theorem rational_place_norm_mul (w : Option Nat.Primes) (s t : ℚ) : rational_place_norm w (s * t) = rational_place_norm w s * rational_place_norm w t := by
  rcases w with _ | q
  · simp [rational_place_norm, abs_mul]
  · simp [rational_place_norm, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem rational_place_norm_prime : rational_place_norm (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [rational_place_norm, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem place_norm_le_one_of_nonneg_order {t : ℚ} (h : 0 ≤ padicValRat q t) : rational_place_norm (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [rational_place_norm, ht]
  simp only [rational_place_norm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem rational_place_norm_eq_pow {t : ℚ} (ht : t ≠ 0) : rational_place_norm (some q) t = rational_place_norm (some q) (q : ℕ) ^ padicValRat q t := by
  rw [rational_place_norm_prime]
  simp only [rational_place_norm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem padic_val_nonneg_of_norm_mul_lt_one {t : ℚ} (h : rational_place_norm (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have tan_101 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [rational_place_norm_eq_pow q (mul_ne_zero tan_101 ht), rational_place_norm_prime, padicValRat.mul tan_101 ht, padicValRat.self q.2.one_lt] at h
  have tangent_size_one_of_height_axioms : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ tangent_size_one_of_height_axioms).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem one_le_place_norm_mul_nat {j : ℕ} (hj : j ≠ 0) : 1 ≤ rational_place_norm (some q) j * (j : ℝ) := by
  have tan_101 : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [rational_place_norm, Option.elim]
  exact_mod_cast key

end Prime

theorem derivation_condition_of_surjective_map (hP : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (hB : graded_expansion_absolute_value_independence) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.ResidueBasisLifts n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : filtered_witt_bound w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.exists_complementary_rank_minor u f)) :
    ∃ y' : κ → ℚ, filtered_witt_bound w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.exists_complementary_rank_minor v ξ + (local_prime_weight_2 n M w • y) ᵥ* 𝒢.exists_complementary_rank_minor u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, h_le_260⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (is_surjective_mod_prime.exists_alg_closed_valuation_extension none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ rational_place_norm none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [rational_place_norm, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (h_le_260 none 1 _).2 fun l => ?_⟩
      have hs : local_prime_weight_2 n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [local_prime_weight_2]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, rational_place_norm_mul]
      have com_102 : rational_place_norm none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [rational_place_norm]
      rw [com_102, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have tan_101 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases module_condition_of_extension : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (is_surjective_mod_prime.exists_alg_closed_valuation_extension (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, rational_place_norm (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.exists_complementary_rank_minor u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, rational_place_norm_mul, rational_place_norm_prime, inv_mul_le_iff₀ tan_101,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using one_le_place_norm_mul_nat q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (h_le_260 (some q) 1 _).2 fun l => ?_⟩
      have hs : local_prime_weight_2 n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [local_prime_weight_2, module_condition_of_extension, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, rational_place_norm_mul]
      have com_102 : rational_place_norm (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [rational_place_norm, padic_norm_prime_pow]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [com_102, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : local_prime_weight_2 n M (some q) = 1 := by simp [local_prime_weight_2, module_condition_of_extension]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (is_surjective_mod_prime.exists_alg_closed_valuation_extension (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : rational_place_norm (some q) (q : ℕ) < 1 := by
      rw [rational_place_norm_prime]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (place_norm_le_one_of_nonneg_order q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), rational_place_norm_eq_pow q (hf l), place_norm_le_one_of_nonneg_order q (hc l)⟩
    exact ⟨C', c, hc0, fun l => padic_val_nonneg_of_norm_mul_lt_one q ((hC' l).2 _ (rational_place_norm_eq_pow q (hξ l)))⟩

end w_arith.V.number_field_polynomial_2.mv_polynomial_reduction_condition_1
