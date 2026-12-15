import P.TwoLeDegreeExponentialBound_M50822
import P.LinearIndependenceHolds_M32013

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_small_nonzero_linear_combination (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F) :
    ∃ m₀ u₁ finite_index_system_data : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + finite_index_system_data * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * degree_exponential_bound F ^ 2 ∧ w (finite_index_system_data : F) ≤ degree_exponential_bound F * w (x : F) := by
  classical
  have hμ : 0 < degree_exponential_bound F := lt_of_lt_of_le two_pos two_le_degree_exponential_bound
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have h_finite_46 : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := ideal_estimate_linear_independence F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * degree_exponential_bound F)
    h_finite_46 (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, h_loc_8932⟩ := linear_independence_holds F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, h_loc_8932 w⟩⟩
  have := (hb w).2
  have e : (3 * degree_exponential_bound F * (3 * degree_exponential_bound F)) = 9 * degree_exponential_bound F ^ 2 := by ring
  rw [e] at this
  exact this

end w_arith.AllDegreesForm_1
