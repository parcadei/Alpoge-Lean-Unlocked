module
public import P.MvPolynomialReductionCondition_M00728
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent)
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hgh : g ≤ h) : Bounded_1 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : Alg_102 g y x) (hgh : g ≤ h) : Alg_102 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hb hgh, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    Alg_102 h y 0 := by
  refine ⟨X none, X_ne_zero _, effective_form_bound_mono ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev reconstruction_field (X : AnalyticLocalSection) (hX : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem algebraic_size_derivation_bound {G : ℕ → ℕ} (hD : Pol_100.integral_extension_condition_1 G) (X : AnalyticLocalSection) {g h : ℕ}
    (hX : X.Pol_100 g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, Alg_102 g X.y (D (X.T i))) {x : X.K} (hx : Alg_102 h X.y x) :
    Alg_102 (G h) X.y (D x) := by
  have hS : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (reconstruction_field X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show Alg_102 h X.y (D (X.y (.inl k)))
    simp only [AnalyticLocalSection.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact zero_alg_of_size _ (hpos.trans (hcard.trans hgh))
  | inr i => exact alg_111 (hT i) hgh

private theorem iterated_derivation_succ_2 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    exists_eventual_affine_exponent u x = u 0 (exists_eventual_affine_exponent (fun j => u j.succ) x) := by
  simp only [exists_eventual_affine_exponent, List.ofFn_succ, List.prod_cons]
  rfl

private theorem iterated_derivation_zero_6 {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : exists_eventual_affine_exponent u x = x := by
  simp [exists_eventual_affine_exponent]

private theorem projector_complexity_bound {G : ℕ → ℕ} (hG : Num_100 G) (hD : Pol_100.integral_extension_condition_1 G) (X : AnalyticLocalSection) {g : ℕ}
    (hX : X.Pol_100 g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, Alg_102 g X.y (u a (X.T i))) →
        Alg_102 g X.y x → Alg_102 (G^[n] g) X.y (exists_eventual_affine_exponent u x)
  | 0, u, x, _, hx => by
    rw [iterated_derivation_zero_6]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [iterated_derivation_succ_2, Function.iterate_succ_apply']
    exact algebraic_size_derivation_bound hD X hX (hG.le_iterate_of_growth n g) (u 0) (hu 0).1 (hu 0).2
      (projector_complexity_bound hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem polynomial_relation_holds_7 : multivariate_degree_of_theta_locus := by
  intro G G' blo_104 hL X g m u x hX hm hu hx
  have hD : Pol_100.integral_extension_condition_1 G := hL.2.2.2.2.2.2.2.1
  refine alg_111 (projector_complexity_bound blo_104.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ jump_1 G g := blo_104.1.iterate_le_jump_2 (hm.trans (blo_104.1.le_iterate_of_growth 99 g))
    _ ≤ G' g := blo_104.2 g

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
