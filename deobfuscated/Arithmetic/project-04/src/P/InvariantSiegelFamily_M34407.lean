module
public import P.Bounded_M51105

@[expose] public section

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
  Alg_102 (G g) E.y (a + b) ∧ Alg_102 (G g) E.y (a * b) ∧ Alg_102 (G g) E.y (-a) ∧ Alg_102 (G g) E.y a⁻¹ ∧
    (∀ i, Alg_102 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) E.y (m : E.K)

def is_adapted_family : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, Alg_102 g E.y (w l)) → Quo_100 g w x → Alg_102 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, Alg_102 g E.y (M i j)) →
    Alg_102 (G g) E.y M.det

def Count_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.Inv_100 g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional_1 (G g) z

def pol_104 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.Inv_100 g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional_1 (G g) z

def integral_field_extension_condition_3 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.Inv_100 g c → E.Inv_100 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def subfield_integral_condition : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → height_polynomial_bound g W → W.eval q = 0 → Bounded_1 (G g) q

def quot_of_size_of_alg_of_size : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → Alg_102 g E.y x →
  Quo_100 (G g) E.y x

def linear_system_solution_quot_size_bound : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ Alg_102 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ Alg_102 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ Alg_102 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def bounded_intermediate_field_span_coefficients : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.Inv_100 g z → Alg_102 g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ Alg_102 (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.Inv_100 g w →
  Alg_102 g E.y x → x ∈ gen w → Quo_100 (G g) w x

def Span : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.Inv_100 g c → E.Inv_100 g z → Alg_102 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ Alg_102 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def Isn_100 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (x : E.K), Alg_102 g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded_1 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def integral_extension_condition_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.Inv_100 g (fun i => D (E.y i)) →
  Alg_102 g E.y x → Alg_102 (G g) E.y (D x)

def rational_matrix_height_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, Alg_102 g E.y (w l)) → Bounded_1 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded_1 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises_1 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def exceptional_of_bounded_polynomials : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded_1 g (f o)) → Exceptional_1 (G g) f

def polynomial_elimination_condition_51 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), polynomial_coordinate_family_condition T ρ x →
  Exceptional_1 g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    Alg_102 g (fun t : T => x t) (aeval x h)

def IsIntegralPlanePresentation : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded_1 g (ρ i)) → polynomial_coordinate_family_condition T ρ x →
    ∀ l, Alg_102 (G g) (fun t : T => x t) (x l)

def siegel_family_integral_extension_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.Inv_100 g c → E.Inv_100 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.Inv_100 (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def siegel_family_integral_extension_condition_1 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.Inv_100 g c → E.Inv_100 g z → Alg_102 g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, Alg_102 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def valuation_ring_coordinates : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.Inv_100 g c → E.Inv_100 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, Alg_102 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def EquivariantRadialContraction : Prop := integral_subfield_condition_1 G ∧ is_adapted_family G ∧ pol_104 G ∧ integral_field_extension_condition_3 G ∧ Quot G ∧ Span G ∧ Isn_100 G ∧ integral_extension_condition_1 G ∧
  rational_matrix_height_condition G ∧ IsIntegralPlanePresentation G ∧ Integral G ∧ valuation_ring_coordinates G

def integral_subfield_condition_of_lift : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G'
def intermediate_field_integrality_condition_1 : Prop := ∀ G G', theta_locus_at 1 G G' → integral_subfield_condition_1 G → is_adapted_family G'
def intermediate_field_integrality_27 : Prop := ∀ G G', Lift G G' → Count_1 G'
def integral_span_lift : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G → Count_1 G → pol_104 G'
def integral_extension_of_lift_jet_space : Prop := ∀ G G', Lift G G' → pol_104 G → integral_field_extension_condition_3 G'
def integral_generator_condition_1 : Prop := ∀ G G', Lift G G' → subfield_integral_condition G'
def intermediate_integrality_of_lift_subfield : Prop := ∀ G G', Lift G G' → subfield_integral_condition G → quot_of_size_of_alg_of_size G'
def polynomial_bound_of_adapted_lift : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G → is_adapted_family G → linear_system_solution_quot_size_bound G'
def intermediate_integrality_of_lift_and_bound : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G → linear_system_solution_quot_size_bound G → bounded_intermediate_field_span_coefficients G'
def quot_of_lift_and_integrality : Prop := ∀ G G', Lift G G' → is_adapted_family G → pol_104 G → quot_of_size_of_alg_of_size G → bounded_intermediate_field_span_coefficients G → Quot G'
def multivariate_polynomial_condition_11 : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G → is_adapted_family G → pol_104 G → linear_system_solution_quot_size_bound G → bounded_intermediate_field_span_coefficients G → Quot G → Span G'
def nonsingular_coordinates_of_lift : Prop := ∀ G G', Lift G G' → Isn_100 G'
def integral_extension_of_nonsingular_lift_data : Prop := ∀ G G', Lift G G' → integral_subfield_condition_1 G → is_adapted_family G → Isn_100 G → integral_extension_condition_1 G'
def rational_matrix_height_of_lift_adapted : Prop := ∀ G G', Lift G G' → is_adapted_family G → rational_matrix_height_condition G'
def intermediate_field_lifting_condition : Prop := ∀ G G', Lift G G' → Count_1 G → exceptional_of_bounded_polynomials G'
def integral_dependence_condition : Prop := ∀ G G', Lift G G' → polynomial_elimination_condition_51 → exceptional_of_bounded_polynomials G → IsIntegralPlanePresentation G'
def integral_extension_transfer_at_theta_locus : Prop := ∀ G G', theta_locus_at 1 G G' → integral_subfield_condition_1 G → integral_field_extension_condition_3 G → siegel_family_integral_extension_condition G'
def integral_extension_condition_60 : Prop := ∀ G G', Lift G G' → siegel_family_integral_extension_condition_1 → is_adapted_family G → integral_field_extension_condition_3 G → Span G →
  siegel_family_integral_extension_condition G → Integral G'
def valuation_ring_coordinates_of_lift : Prop := ∀ G G', Lift G G' → is_adapted_family G → integral_field_extension_condition_3 G → valuation_ring_coordinates G'

def integral_intermediate_field_condition_4 : Prop := integral_subfield_condition_of_lift → intermediate_field_integrality_condition_1 → intermediate_field_integrality_27 → integral_span_lift → integral_extension_of_lift_jet_space → integral_generator_condition_1 → intermediate_integrality_of_lift_subfield →
  polynomial_bound_of_adapted_lift → intermediate_integrality_of_lift_and_bound → quot_of_lift_and_integrality → multivariate_polynomial_condition_11 → nonsingular_coordinates_of_lift → integral_extension_of_nonsingular_lift_data → rational_matrix_height_of_lift_adapted → intermediate_field_lifting_condition → polynomial_elimination_condition_51 → integral_dependence_condition →
  integral_extension_transfer_at_theta_locus → siegel_family_integral_extension_condition_1 → integral_extension_condition_60 → valuation_ring_coordinates_of_lift → ∀ G G', theta_locus_at 3 G G' → EquivariantRadialContraction G'

end Pol_100
end w_arith.V.EffectiveForm_1
