module
public import P.CardDvdProgressionLe_M70803

@[expose] public section

namespace Corollaries_1

private lemma progression_term_pos {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma progression_term_le_combinatorial_bound {n d k i : ℕ} (hi : i < k) : n + i * d ≤ combinatorial_bound n d k := by
  unfold combinatorial_bound
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma progression_factorization_eq_sum {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : combinatorial_bound n d k < p ^ b) :
    (combinatorial_count_bound n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold combinatorial_count_bound
  rw [Nat.factorization_prod (fun i _ => (progression_term_pos d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (progression_term_pos d hn i)
      ((progression_term_le_combinatorial_bound (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem progression_factorization_le {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (combinatorial_count_bound n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (combinatorial_bound n d k) := by
  set L := Nat.log p (combinatorial_bound n d k)
  rw [progression_factorization_eq_sum hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have h_loc_18314 : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    card_dvd_progression_le n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum h_loc_18314
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem factorization_eq_progression_count {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : combinatorial_bound n d k < p ^ 2) :
    (combinatorial_count_bound n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [progression_factorization_eq_sum hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end Corollaries_1
