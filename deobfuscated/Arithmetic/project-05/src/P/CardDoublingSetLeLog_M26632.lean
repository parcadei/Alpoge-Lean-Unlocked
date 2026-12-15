module
public import P.NaturalBound_M34985

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace natural_growth_of_number_condition

theorem card_doubling_set_le_log (X : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ X)
    (weight_difference_bound : ∀ x ∈ s, ∀ y ∈ s, x < y → 2 * x ≤ y) : s.card ≤ Nat.log 2 X + 1 := by
  induction X using Nat.strong_induction_on generalizing s with
  | _ X ih =>
  rcases s.eq_empty_or_nonempty with rfl | eva_108
  · simp
  have hm : s.max' eva_108 ∈ s := s.max'_mem eva_108
  have hsub : ∀ x ∈ s.erase (s.max' eva_108), 1 ≤ x ∧ x ≤ X / 2 := by
    intro x hx
    obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
    have hlt : x < s.max' eva_108 := lt_of_le_of_ne (s.le_max' x hxs) hxm
    have h2 := weight_difference_bound x hxs _ hm hlt
    have h_loc_7353 := (hs _ hm).2
    exact ⟨(hs x hxs).1, by omega⟩
  have hcard : s.card = (s.erase (s.max' eva_108)).card + 1 := (Finset.card_erase_add_one hm).symm
  rcases Nat.lt_or_ge X 2 with hX | hX
  · have house_zero_2 : (s.erase (s.max' eva_108)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hsub x hx
      omega
    omega
  · have ih' := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s.erase (s.max' eva_108)) hsub
      (fun x hx y hy hxy =>
        weight_difference_bound x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have exh_100 : Nat.log 2 (X / 2) = Nat.log 2 X - 1 := Nat.log_div_base 2 X
    have hpos : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hX)
    omega

end natural_growth_of_number_condition

theorem natural_counting_condition : natural_growth_of_number_condition := by
  classical
  intro weight_difference_bound b d X hb hd
  have h_loc_4613 : {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1} =
      ↑((Finset.Icc 1 X).filter (fun a => ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1)) := by
    ext a
    simp [and_assoc]
  rw [h_loc_4613, Set.ncard_coe_finset]
  apply natural_growth_of_number_condition.card_doubling_set_le_log
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    obtain ⟨⟨hx1, -⟩, c, hc⟩ := hx
    obtain ⟨-, c', hc'⟩ := hy
    exact weight_difference_bound x b c d y c' hx1 hb hd hc hc' hxy

end w_arith.FiniteIndexFilters
