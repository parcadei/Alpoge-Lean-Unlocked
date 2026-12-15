module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : Alg_102 e y x) : Alg_102 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hee hb, hz⟩

private theorem bounded_variable_5 {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have ten_101 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have hlo_168 := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem interfield_integral_comparison : integral_dependence_condition := by
  classical
  intro G G' hL h_le_2504 lattice_period_condition_holds g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, Bounded_1 g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact effective_form_bound_mono hg (bounded_variable_5 l)
    · by_cases hi : i ∈ T
      · simpa [hi] using effective_form_bound_mono hg (bounded_variable_5 i)
      · simpa [hi] using hρ i hi
  have key := h_le_2504 ι F T ρ x (X l) (G g) hx (lattice_period_condition_holds g ι _ hcard hb)
  rw [aeval_X] at key
  exact alg_111 ((le_iterate_of_prime_power_window_3 hL.1 g).trans (hL.2 g)) key

end w_arith.V.EffectiveForm_1.Pol_100
