module

public import P.Value_M88451

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

open MvPolynomial w_arith.V.EffectiveForm_1

def integral_polynomial_condition_3 : Prop := ∀ (E : FinitelyIndexedField) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (X : L),
  Transcendental E.K X →
    AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim X fun i => algebraMap E.K L (E.y i)) ∧
    ∀ [Nonempty E.τ] (g : ℕ) (ι : Type) (w : ι → E.K) (i₀ : ι) (r : ℕ) (t : Fin r → L),
      (∀ l, Alg_102 g E.y (w l)) → w i₀ ≠ 0 → AlgebraicIndependent ℚ t →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) (X * algebraMap E.K L (w i₀)) →
      (∀ i, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t))
        (X * algebraMap E.K L (w i₀) * algebraMap E.K L (E.y i))) →
      2 ≤ r ∧ IsAlgebraic (gen t) X ∧ ∀ l, IsAlgebraic (gen t) (X * algebraMap E.K L (w l))

def bounded_monic_relation_after_scaling : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (X : L),
  Transcendental K X → ∀ (m g : ℕ) (a : Fin m → K) (c : K) (P : MvPolynomial (Fin m ⊕ Unit) ℤ),
    AlgebraicIndependent ℚ (fun j => X * algebraMap K L (a j)) → Bounded_1 g P →
    aeval (Sum.elim (fun j => X * algebraMap K L (a j)) fun _ => X * algebraMap K L c) P = 0 →
    aeval (Sum.elim (fun j => X * algebraMap K L (a j)) fun _ => X * algebraMap K L c) (pderiv (Sum.inr ()) P) ≠ 0 →
    ∃ (e : ℕ) (h : MvPolynomial (Fin m) ℤ) (W : Polynomial (MvPolynomial (Fin m) ℤ)), e ≤ g ∧ h.IsHomogeneous e ∧
      Bounded_1 g h ∧ aeval (fun j => X * algebraMap K L (a j)) h ≠ 0 ∧ W.Monic ∧ height_polynomial_bound ((g + 1) ^ 2) W ∧
      W.eval₂ (aeval fun j => X * algebraMap K L (a j)).toRingHom
        (aeval (fun j => X * algebraMap K L (a j)) h * (X * algebraMap K L c)) = 0

def integral_polynomial_relation : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (X : L), Transcendental K X →
  ∀ (m wt : ℕ) (a : Fin m → K) (b : K) (F : Polynomial (MvPolynomial (Fin m) ℤ)), F.Monic →
    (∀ P : Polynomial (MvPolynomial (Fin m) ℤ),
      P.eval₂ (aeval fun j => X * algebraMap K L (a j)).toRingHom (X ^ wt * algebraMap K L b) = 0 ↔ F ∣ P) →
    ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)

def integral_polynomial_bound_1 : Prop := ∀ G, Num_100 G → w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G → ∀ (E : FinitelyIndexedField) (g r : ℕ) (t : Fin r → E.K) (x : E.K),
  E.Inv_100 g t → AlgebraicIndependent ℚ t → Alg_102 g E.y x →
  IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) x →
  ∀ M : Polynomial (MvPolynomial (Fin r) ℤ), M.Monic →
    (∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval t).toRingHom x = 0 ↔ M ∣ q) →
    height_polynomial_bound (G^[40] g) M

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth
