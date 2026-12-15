import P.TranslatedThresholdFamily_M97857
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val NumberField
open scoped Classical NNReal

theorem exists_odd_auxiliary_parameters (hN : uniform_linear_form_valuation_bound_by_genus) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, polynomial_degree_bound_6 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨S, M, P, h3, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  refine ⟨S, M, P, h3, h4.trans ?_⟩
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem reconstruction_hypothesis_holds : reconstruction_hypothesis := by
  intro hN hL hS hF g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := exists_odd_auxiliary_parameters hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have filtered_interpolant := fun (m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (filtered_interpolant m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_loc_8429
  obtain ⟨L, X, s, b, e, hX, h_loc_22687⟩ := hSt F K C h_loc_8429
  have h_cont_47 : InvariantPairApproximation X s 1 ((N + 1) ^ 2) := (eventual_invariant_pair_approximation hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).1 h_loc_8429 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).2 f hf
  refine ⟨X, s, b, e, V, h_loc_22687, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T int_109 => (hV.2 E T int_109).2.ge⟩, ?_⟩
  intro m hm r n' p u hu ε hε
  have key := Classical.choose_spec (filtered_interpolant m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV h_loc_22687.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

end w_arith.ValuedFieldExtensions_5.Data_1
