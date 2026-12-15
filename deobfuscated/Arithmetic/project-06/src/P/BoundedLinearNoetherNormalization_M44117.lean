module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

def polynomial_integral_condition_1 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def integral_polynomial_condition_62 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def integral_extension_condition_22 : Prop := polynomial_integral_condition_1 → integral_polynomial_condition_62

variable (G : ℕ → ℕ)

def integral_polynomial_relation_8 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.Inv_100 g c → E.Inv_100 g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ Alg_102 (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def bounded_integral_presentation : Prop :=
  ∀ G G', Lift G G' → integral_subfield_condition_1 G → integral_field_extension_condition_3 G → integral_polynomial_condition_62 → integral_polynomial_relation_8 G'

def bounded_linear_noether_normalization : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : FinitelyIndexedField,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.Inv_100 b c → E.Inv_100 b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ Alg_102 (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.Inv_100 g c → E.Inv_100 g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.Inv_100 (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def integral_polynomial_condition_48 : Prop :=
  polynomial_integral_condition_1 → integral_extension_condition_22 → bounded_integral_presentation → bounded_linear_noether_normalization → integral_extension_transfer_at_theta_locus

end w_arith.V.EffectiveForm_1.Pol_100
