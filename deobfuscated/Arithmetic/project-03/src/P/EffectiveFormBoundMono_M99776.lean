module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1
open MvPolynomial

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem degree_coeff_bound_variable {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded_1 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

namespace Pol_100

private theorem le_lift_of_le_iterate {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem interfield_integral_comparison : integral_dependence_condition := by
  classical
  intro G G' hG h_le_2504 lattice_period_condition_holds g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      Bounded_1 g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact degree_coeff_bound_variable hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact degree_coeff_bound_variable hg i
      · exact hρ i hi
  have h := h_le_2504 ι F T ρ x (X l) (G g) hx (lattice_period_condition_holds g ι _ hcard hf)
  rw [aeval_X] at h
  exact alg_111 (le_lift_of_le_iterate hG g) h

end Pol_100
end w_arith.V.EffectiveForm_1
