module

public import P.FrequentlySmallPrimeWeightIncrement_M47327
public import P.IntegrableOnExpMulMono_M24095
public import P.RiemannZetaAddOneNeZero_M99974

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem three_entry_vector_pos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

theorem window_kernel_laplace_identity {L : NNReal} (hL : LipschitzOnWith L window_kernel (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (prime_weight_function t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := laplace_weighted_transform (a := ![12, -24, 12]) three_entry_vector_pos hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [prime_weight_function]
  rw [h1]
  simp
  ring

theorem analytic_at_const_div_sub {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end com_125
