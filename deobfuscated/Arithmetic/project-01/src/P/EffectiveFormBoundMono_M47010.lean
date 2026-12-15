import P.RecursiveBoundWithFourfoldIterate_M63639

namespace w_arith.FixedDegree_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1

namespace log_bound_mono_2

theorem effective_form_bound_mono {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end log_bound_mono_2

theorem log_bound_monotone : log_bound_mono_2 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => log_bound_mono_2.effective_form_bound_mono hg (h.2.1 i),
    fun i => log_bound_mono_2.effective_form_bound_mono hg (h.2.2 i)⟩

end w_arith.FixedDegree_1
