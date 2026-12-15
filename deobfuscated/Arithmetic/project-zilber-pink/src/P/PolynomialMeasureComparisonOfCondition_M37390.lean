module
public import P.EliminationLocus_M95747

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem polynomial_measure_comparison_of_conditions : polynomial_measure_condition_3 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, lie_103, h_le_3333⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E h_loc_3361 h_loc_4299 using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N h_loc_3361 lie_103 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => h_loc_4299 i x hx.1, h_le_3333 x hx.1 hgx⟩ hx.2

private lemma continuous_chart_pair_evaluation {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => chart_pair_evaluation F (s z) (y z) := by
  have : (fun z => chart_pair_evaluation F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [chart_pair_evaluation, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma is_closed_polynomial_locus (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (elimination_locus coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : elimination_locus coord E N =
      (⋂ i, {x | chart_pair_evaluation (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [elimination_locus]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuous_chart_pair_evaluation (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem polynomial_measure_of_closed_locus :
    polynomial_measure_condition_37 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (is_closed_polynomial_locus coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end w_arith.AbelianHeights_1
