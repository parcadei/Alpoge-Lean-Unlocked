import P.PpCompPerm_M96107

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem dyadic_valuation_eq {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem Com_101.exists_admissible_scale_index {u : Fin 4 → F} (s : Com_101 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem four_max_cases {u : Fin 4 → F} (s : Com_101 D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < n746359 w u) :
    (w (u 0) = n746359 w u ∧ w (u 1) = n746359 w u) ∨
      (w (u 0) < n746359 w u ∧ w (u 1) < n746359 w u ∧ w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u) := by
  obtain ⟨n, hn⟩ := exists_tuple_max_index w u
  have le := fun i => (valuation_max_four_eq.1 hn i).trans_eq hn
  by_cases a : w (u 0) = n746359 w u
  · exact .inl ⟨a, (dyadic_valuation_eq (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = n746359 w u
  · exact absurd ((dyadic_valuation_eq (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.exists_admissible_scale_index, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (dyadic_valuation_eq (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(dyadic_valuation_eq (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def algebraic_valuation_subring (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem algebraic_valuation_subring.exists_adjoin_coeffs_of_valuation_cover {v : Fin 4 → F} (s : Com_101 D v) {w : Valuation F Γ} (h : algebraic_valuation_subring w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = n746359 w v := by
  have e : w (v 2) = w (v 3) := dyadic_valuation_eq (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.exists_admissible_scale_index, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, valuation_max_four_eq.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem dyadic_local_estimate [IsAlgClosed K] [CharZero K] (hA : field_valuation_bound_1) (hB : valued_derivation_transfer_zero_to_one) (hC : maximal_pair_and_strict_ratio_comparison) (hD : valued_derivation_condition) (hL : Loc)
    {v : Fin 4 → F} (s : Com_101 D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : WeightedFiberEstimate 2 w δ)
    (fr : QuadraticValuationEstimates w δ q) (r : ∀ k, valued_derivation_condition_1 D w δ q v k ↔ k = 0 ∨ k = 1) :
    (algebraic_valuation_subring w v → (w (bounded_aeval_of_common_denominator D v 0 1 3) * w (bounded_aeval_of_common_denominator D v 1 3 3)) ^ 7 = arithmetic_compatibility_of_three_comparisons D w δ v ∧ w (bounded_aeval_of_common_denominator D v 0 3 3) = w (bounded_aeval_of_common_denominator D v 1 3 3)) ∧
    (¬ algebraic_valuation_subring w v → w (v 0) = n746359 w v ∧ w (v 1) = n746359 w v ∧
      (w (v 2) = n746359 w v → w (v 3) = n746359 w v → w (exists_integral_adjoint_separator D (v 0 / v 1)) < w (exists_integral_adjoint_separator D (v 0 / v 3)))) := by
  have auxiliary_polynomial_substitution_1 := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have polynomial_bound_by_sixth_power := (o.exists_adjoin_coeffs_of_valuation_cover s).2
    have a := hA hL K F D v s w δ q h2 ap fr (polynomial_bound_by_sixth_power ▸ o.1) (polynomial_bound_by_sixth_power ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.exists_perm_iff_constant_on_classes (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [valuation_quadruple_perm, ← polynomial_bound_by_sixth_power]; exact o.2)
      (by rw [valuation_quadruple_perm, ← polynomial_bound_by_sixth_power]; exact o.1) ((valued_derivation_permutation_iff _ (auxiliary_polynomial_substitution_1.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [pp_comp_perm_1, pp_comp_perm_1, auxiliary_polynomial_substitution_1.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [pair_value_symmetric w s.ne 1 0] at b
    simp only [valuation_approximation_eq polynomial_bound_by_sixth_power] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => auxiliary_polynomial_substitution_1.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < f670928 D w v → (w (v a) = n746359 w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = n746359 w v ∨ w (v c) = n746359 w v ∧ w (v d) = n746359 w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : o153732 D w (v ∘ τ) < f670928 D w (v ∘ τ) := by rwa [valuation_invariant_perm, o153732, pp_comp_perm_1, pp_comp_perm_1]
    have p := four_max_cases (s.exists_perm_iff_constant_on_classes τ) (hD K F D _ (s.exists_perm_iff_constant_on_classes τ) w z').1
    rw [valuation_quadruple_perm] at p
    exact ⟨fun n c => (r _).1 ((valued_derivation_permutation_iff τ (auxiliary_polynomial_substitution_1.2.1 τ) 1).1 (hB hL K F D _ (s.exists_perm_iff_constant_on_classes τ) w δ q h2 ap fr z'
      (by rwa [valuation_quadruple_perm]) ((valued_derivation_permutation_iff τ (auxiliary_polynomial_substitution_1.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : exists_transformed_value_lt_threshold D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [mul_eq_map_inv_of_inv_eq, o153732, pp_comp_perm_1, pp_comp_perm_1] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases four_max_cases s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106 | mul_106⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (shifted_commutator_sandwich_eq_zero mul_106 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 mul_106.1 (.inr rfl)) (by decide)
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106 | mul_106⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (shifted_commutator_sandwich_eq_zero mul_106 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, pair_value_symmetric w s.ne 1 2]; exact z)).1 mul_106.2 (.inr rfl))
        (by decide)

theorem DirectionalValuationData.eq_of_valuation_sub_lt_one (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact eq_of_coordinates_eq (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.sum_compl_eq_zero_1])

theorem valuation_eq_one_and_power_bound [CharZero K] (S : DirectionalValuationData 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.wei_121 η < 1) : S.wei_121 η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.wei_121 η = 1 := le_antisymm (by simpa using DirectionalValuationData.weight_gap_mono S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have cont_diff_at_smul_fderiv_apply : ∀ g, S.wei_121 g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact DirectionalValuationData.dir_102 S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (cont_diff_at_smul_fderiv_apply _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using DirectionalValuationData.dir_102 S d (g := 2) (h := η) (e0 ▸ (directional_valuation_two_lt_one S).1))
  have bracket_quadratic_form_le : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((directional_valuation_two_lt_one S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, bracket_quadratic_form_le, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using cont_diff_at_smul_fderiv_apply _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.wei_121 (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (cont_diff_at_smul_fderiv_apply _ k) t using 2
    rw [eq]; ring
  · have shifted_commutator_sandwich_eq_zero : 1 ≤ S.w d (algebraMap K F (1 - c)) := DirectionalValuationData.eq_of_valuation_sub_lt_one S d _ ▸ not_lt.1 k
    refine (s1.le.trans shifted_commutator_sandwich_eq_zero).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ shifted_commutator_sandwich_eq_zero
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end w_arith.LevelSeven_1
