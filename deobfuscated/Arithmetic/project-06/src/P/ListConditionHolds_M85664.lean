import P.PrimeComputability_M57821

namespace w_arith.E.PrimeListAlgorithms
open Ari_102

theorem integer_weight_nonneg (x : ℤ) : 0 ≤ w_arith.derivation_finset_prod x := by
  unfold w_arith.derivation_finset_prod
  exact Real.log_nonneg (le_max_left _ _)

theorem prime_computability : computable_prime_condition := by
  intro T Q J q y e h_le_1248 blo_104 hV r hr f hf
  have h := (hV.height_data_reindex r hr).1 f hf
  have ht := (h_le_1248.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := integer_weight_nonneg (y r.z f.ϖ)
  refine ⟨div_nonneg h0 blo_104.le, ?_⟩
  rw [div_le_one blo_104]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ blo_104.le
    linarith
  linarith [h.2.2]

theorem prime_computability_holds : prime_computability_1 := by
  intro q J hq blo_104 hle
  by_contra eva_108
  have h0 : J = 0 := le_antisymm (not_lt.mp eva_108) blo_104
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem list_condition_holds : list_computability_1 := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end w_arith.E.PrimeListAlgorithms
