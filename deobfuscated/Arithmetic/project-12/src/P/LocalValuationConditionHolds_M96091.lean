import P.NumberFieldCoordinateConditions_M85346

noncomputable section

namespace w_arith.BaseValGeom

open Classical w_arith.PolyValuations Polynomial IntermediateField Module

namespace local_valuation_condition_holds_9

theorem empty_or_norm_prod_lt_one {p : ℕ} [Fact p.Prime] (m : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ m, ‖x‖ < 1) : m = 0 ∨ ‖m.prod‖ < 1 := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    right
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) with hs | hs
    · simpa [hs] using ha
    · calc ‖a‖ * ‖s.prod‖ ≤ ‖a‖ * 1 :=
            mul_le_mul_of_nonneg_left hs.le (norm_nonneg a)
        _ < 1 := by simpa using ha

theorem norm_three_pow_six {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) : ‖(729 : PadicAlgCl p)‖ = 1 := by
  have h : (729 : PadicAlgCl p) = (((729 : ℕ) : ℚ_[p]) : PadicAlgCl p) := by
    rw [map_natCast]; norm_num
  rw [h, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes (Fact.out) Nat.prime_three).2 hp
  have abv_100 := Nat.Coprime.pow_right 6 h3
  norm_num at abv_100
  exact abv_100

end local_valuation_condition_holds_9

theorem local_valuation_condition_holds_9 : exists_bounded_padic_cubic_parameter := by
  intro p _ j hp
  set Q : (PadicAlgCl p)[X] := (X + C 27) * (X + C 3) ^ 3 - C j * X with hQ
  have exists_weighted_homogeneous_monic_relation : Q.natDegree = 4 := by rw [hQ]; compute_degree!
  have h_monic_17 : Q.Monic := by rw [hQ]; monicity!
  have h_loc_18939 : Q.Splits := IsAlgClosed.splits Q
  have h0 := h_loc_18939.coeff_zero_eq_prod_roots_of_monic h_monic_17
  have hc : Q.coeff 0 = 729 := by
    rw [coeff_zero_eq_eval_zero, hQ]; simp; norm_num
  have hn : ‖Q.roots.prod‖ = 1 := by
    have := congrArg norm h0
    rw [hc, local_valuation_condition_holds_9.norm_three_pow_six hp, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul] at this
    exact this.symm
  obtain ⟨γ, h_loc_16019, hγ⟩ : ∃ γ ∈ Q.roots, 1 ≤ ‖γ‖ := by
    by_contra hcon
    push Not at hcon
    rcases local_valuation_condition_holds_9.empty_or_norm_prod_lt_one Q.roots hcon with h | h
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by
        rw [degree_eq_natDegree h_monic_17.ne_zero, exists_weighted_homogeneous_monic_relation]; decide)
      have hm := (mem_roots h_monic_17.ne_zero).2 hx
      rw [h] at hm
      simp at hm
    · linarith
  have heq : (γ + 27) * (γ + 3) ^ 3 - j * γ = 0 := by
    have := (mem_roots h_monic_17.ne_zero).1 h_loc_16019
    simpa [hQ] using this
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (γ + 27) (by norm_num : 0 < 3)
  refine ⟨α, ?_, ?_⟩
  · have h3 : ‖α ^ 3 - 27‖ = ‖γ‖ := by rw [hα, add_sub_cancel_right]
    by_cases hα1 : 1 < ‖α‖
    · exact Or.inr hα1
    · push Not at hα1
      refine Or.inl ⟨hα1, le_antisymm ?_ (h3 ▸ hγ)⟩
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1
      · rw [norm_neg]; simpa using IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
  · rw [hα]; linear_combination (-1 : PadicAlgCl p) * heq

end w_arith.BaseValGeom
