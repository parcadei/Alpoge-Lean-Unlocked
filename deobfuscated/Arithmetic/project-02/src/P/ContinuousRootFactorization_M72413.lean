import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomialEvaluation

open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Complex

private lemma exists_root_eq_of_prod_eq {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma ordered_root_re_mono {d : ℕ} (R : OrderedRootData d) (b : Isn_100 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma filter_lt_append_filter_eq {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, filter_lt_append_filter_eq L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma prod_filter_le_eq_mul {d : ℕ} (p : Fin d) :
    card_le_of_derivative_lower_bound (Finset.univ.filter (· ≤ p)) = card_le_of_derivative_lower_bound (Finset.univ.filter (· < p)) * gen p := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, filter_lt_append_filter_eq _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem continuous_root_factorization (hC : IndexedCoordinateData) {d : ℕ} (R : OrderedRootData d) (x : ℝ → Isn_100 d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.DirectionalValuationData d)) (hx : Continuous x)
    (int_109 : ∀ θ, monic_of_monic_specializations (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : DifferentiablePointGerm R.K x g) : g = 1 := by
  have combine_arithmetic_bounds : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    exists_root_eq_of_prod_eq ((R.prod (x θ)).symm.trans (int_109 θ)) p
  have h_loc_6021 : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have h_lt_505 : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using combine_arithmetic_bounds 0
  have h_inj_106 : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have h_loc_6628 := Finite.injective_iff_surjective.1 h_inj_106
  have h_loc_15676 : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := combine_arithmetic_bounds θ q
    have h1 := (h_loc_6021 θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (card_le_of_derivative_lower_bound (Finset.univ.filter (· ≤ p))) =
      card_le_of_derivative_lower_bound (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with h_arg_8972
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have eva_108 : τ p ≠ τ p' := h_inj_106.ne (ne_of_lt hpp')
      have hle := ordered_root_re_mono R (x 0) hpp'.le
      have mem_subfield_of_algebraic_sequence := h_loc_6021 0 (τ p)
      have triple_sub_one_mul_eq_zero := h_loc_6021 0 (τ p')
      rw [← hτ] at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
      have h_lt_1198 : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ eva_108 with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have h_loc_4251 : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := combine_arithmetic_bounds θ q
        rw [hk] at hq
        have val_151 := h_loc_6021 θ k
        obtain ⟨q', rfl⟩ := h_loc_6628 k
        have h_ne_175 : τ q' ≠ τ p := by
          intro h; rw [h] at val_151 hq; linarith
        have h_ne_141 : τ q' ≠ τ p' := by
          intro h; rw [h] at val_151 hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ h_ne_175 with h | h
          · exfalso; linarith [h_lt_505 (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ h_ne_141 with h | h
          · exact h
          · exfalso; linarith [h_lt_505 (τ p')]
        have u1 := h_loc_6021 0 (τ q')
        rw [← hτ] at u1
        have tangent_size_one_of_height_axioms : p < q' := by
          by_contra hh; have := ordered_root_re_mono R (x 0) (not_lt.1 hh); linarith
        have rat_norm_inv_two_le_one : q' < p' := by
          by_contra hh; have := ordered_root_re_mono R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
        simp only [p'] at rat_norm_inv_two_le_one
        omega
      have h_loc_4613 : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := ordered_root_re_mono R (x 0) h3
          linarith
        · intro hq
          have := ordered_root_re_mono R (x 0) hq
          linarith
      have h := (hC d R x a g hx h_loc_4251 hg).2
      rw [h_loc_4613] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := h_loc_15676
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (card_le_of_derivative_lower_bound (Finset.univ.filter (· < p))) = card_le_of_derivative_lower_bound (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : card_le_of_derivative_lower_bound (∅ : Finset (Fin d)) = 1 := by simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [prod_filter_le_eq_mul, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.DirectionalValuationData d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ContinuousPolynomialEvaluation
