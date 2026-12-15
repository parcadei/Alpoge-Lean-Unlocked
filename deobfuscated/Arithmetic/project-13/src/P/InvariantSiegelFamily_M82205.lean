import P.Bounded_M83604

section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open MvPolynomial

structure FinitelyIndexedField : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] FinitelyIndexedField.field FinitelyIndexedField.charZero FinitelyIndexedField.fintype

def FinitelyIndexedField.Inv_100 (E : FinitelyIndexedField) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, Alg_102 g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace Pol_100
variable (G : ℕ → ℕ)

def integral_subfield_condition_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (a b : E.K), Alg_102 g E.y a → Alg_102 g E.y b →
  Alg_102 (G g) E.y (a + b) ∧ Alg_102 (G g) E.y (a * b) ∧ Alg_102 (G g) E.y (-a) ∧
      Alg_102 (G g) E.y a⁻¹ ∧
    (∀ i, Alg_102 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) E.y (m : E.K)

def is_adapted_family : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, Alg_102 g E.y (w l)) → Quo_100 g w x →
      Alg_102 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, Alg_102 g E.y (M i j)) →
    Alg_102 (G g) E.y M.det

def pol_104 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.Inv_100 g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional_1 (G g) z

def integral_field_extension_condition_3 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.Inv_100 g c → E.Inv_100 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      Bounded_1 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def linear_system_solution_quot_size_bound : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ Alg_102 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      Alg_102 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ Alg_102 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.Inv_100 g w →
  Alg_102 g E.y x → x ∈ gen w → Quo_100 (G g) w x

def Span : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.Inv_100 g c → E.Inv_100 g z → Alg_102 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ Alg_102 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def Isn_100 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (x : E.K), Alg_102 g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  Bounded_1 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def integral_extension_condition_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.Inv_100 g (fun i => D (E.y i)) →
  Alg_102 g E.y x → Alg_102 (G g) E.y (D x)

def rational_matrix_height_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, Alg_102 g E.y (w l)) → Bounded_1 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      Bounded_1 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises_1 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def IsIntegralPlanePresentation : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded_1 g (ρ i)) →
      polynomial_coordinate_family_condition T ρ x →
    ∀ l, Alg_102 (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.Inv_100 g c → E.Inv_100 g z → Alg_102 g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, Alg_102 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def valuation_ring_coordinates : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.Inv_100 g c → E.Inv_100 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, Alg_102 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def EquivariantRadialContraction : Prop := integral_subfield_condition_1 G ∧ is_adapted_family G ∧ pol_104 G ∧ integral_field_extension_condition_3 G ∧ Quot G ∧ Span G ∧
    Isn_100 G ∧ integral_extension_condition_1 G ∧
  rational_matrix_height_condition G ∧ IsIntegralPlanePresentation G ∧ Integral G ∧ valuation_ring_coordinates G

end Pol_100
end w_arith.V.EffectiveForm_1
