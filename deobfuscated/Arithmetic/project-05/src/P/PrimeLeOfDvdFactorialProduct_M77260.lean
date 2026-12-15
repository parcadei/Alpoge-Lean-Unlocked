module
public import P.SuccessorWitness_M33931

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem prime_le_of_dvd_factorial_product {l : List ℕ} {b p : ℕ} (hl : ∀ a ∈ l, a ≤ b) (hp : p.Prime)
    (h : p ∣ (l.map Nat.factorial).prod) : p ≤ b := by
  obtain ⟨x, hx, hdx⟩ := (Nat.Prime.prime hp).dvd_prod_iff.1 h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ((Nat.Prime.dvd_factorial hp).1 hdx).trans (hl a ha)

private theorem exists_max_of_ne_nil {l : List ℕ} (h : l ≠ []) : ∃ M ∈ l, ∀ a ∈ l, a ≤ M := by
  have eva_108 : l.toFinset.Nonempty := by simpa [List.toFinset_nonempty_iff] using h
  exact ⟨l.toFinset.max' eva_108, List.mem_toFinset.1 (Finset.max'_mem _ eva_108),
    fun a ha => Finset.le_max' _ a (List.mem_toFinset.2 ha)⟩
theorem exists_bounded_natural_list {n : ℕ} {l : List ℕ} (hn : 2 ≤ n) (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (height_bound_prod : (l.map Nat.factorial).prod = n.factorial) :
    ∃ m b : ℕ, ∃ l' : List ℕ, 2 ≤ m ∧ 2 * m < n ∧ 2 ≤ b ∧ b + m ≤ n ∧ b ∈ l' ∧
      (∀ a ∈ l', 2 ≤ a ∧ a ≤ b) ∧ (l'.map Nat.factorial).prod = n.descFactorial m := by
  have hlo_200 : l ≠ [] := by
    rintro rfl
    have h1 : 1 < n.factorial := Nat.one_lt_factorial.2 (by omega)
    simp at height_bound_prod
    omega
  obtain ⟨M, hM, h_loc_1444⟩ := exists_max_of_ne_nil hlo_200
  obtain ⟨hM2, h_loc_12930⟩ := hl M hM
  obtain ⟨p, hp, hMp, h_arg_8445⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hlt : n < 2 * M := by
    by_contra hle
    have hpn : p ∣ n.factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
    rw [← height_bound_prod] at hpn
    have := prime_le_of_dvd_factorial_product h_loc_1444 hp hpn
    omega
  have hsplit : M.factorial * ((l.erase M).map Nat.factorial).prod = n.factorial :=
    (List.prod_map_erase Nat.factorial hM).trans height_bound_prod
  have hdesc : M.factorial * n.descFactorial (n - M) = n.factorial := by
    have := Nat.factorial_mul_descFactorial (n := n) (k := n - M) (by omega)
    rwa [show n - (n - M) = M by omega] at this
  have h_mem_588 : ((l.erase M).map Nat.factorial).prod = n.descFactorial (n - M) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos M) (hsplit.trans hdesc.symm)
  have h_ne_89 : l.erase M ≠ [] := by
    intro h0
    rw [h0] at hsplit
    simp only [List.map_nil, List.prod_nil, mul_one] at hsplit
    have := (Nat.factorial_lt (by omega : 0 < M)).2 (by omega : M < n)
    omega
  obtain ⟨b, hb, hbmax⟩ := exists_max_of_ne_nil h_ne_89
  have hsub : ∀ a ∈ l.erase M, a ∈ l := fun a ha => List.mem_of_mem_erase ha
  have h_le_6898 : b ≤ M := h_loc_1444 b (hsub b hb)
  refine ⟨n - M, b, l.erase M, by omega, by omega, (hl b (hsub b hb)).1, by omega, hb,
    fun a ha => ⟨(hl a (hsub a ha)).1, hbmax a ha⟩, h_mem_588⟩

end Corollaries_1
