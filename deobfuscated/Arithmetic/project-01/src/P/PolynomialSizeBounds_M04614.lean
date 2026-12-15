import P.Bounded_M99664
import P.ArithmeticAction_M83346
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le
open MvPolynomial DynamicalSetting_1
section differential_membership_iff
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def Pol_100 (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def total_degree_and_coeff_size_bound (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, Pol_100 σ (A.coeff m)
def Sized_1 (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, total_degree_and_coeff_size_bound σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def projective_endomorphism_condition_2 (σ : ℕ) (f : ProjectiveEndomorphismData k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, total_degree_and_coeff_size_bound σ (f.F i)
def iterate_coordinate_locus (f : ProjectiveEndomorphismData k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.cont_diff_at_complex_linear_apply^[b] x = c • f.cont_diff_at_complex_linear_apply^[a] x}
end differential_membership_iff
def Quantitative_1 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : ProjectiveEndomorphismData base_field N d) (Y : Set (Fin (N + 1) → base_field)), projective_endomorphism_condition_2 σ f → Sized_1 σ Y →
    let Z := exists_bounded_galois_extension (G σ) (Y ∩ iterate_coordinate_locus f (T σ))
    Sized_1 (G σ) Z ∧ Z ⊆ Y ∧ point_set_relation f.card_le_degree_pow Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def InvariantPairHypotheses : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : ProjectiveEndomorphismData base_field N d) (Y : Set (Fin (N + 1) → base_field)), projective_endomorphism_condition_2 σ f → projective_endomorphism_condition_2 σ g → Sized_1 σ Y →
    let Z := exists_bounded_galois_extension (G σ) (Y ∩ iterate_coordinate_locus f (T σ) ∩ iterate_coordinate_locus g (T σ))
    Z ⊆ Y ∧ point_set_relation (f.card_le_degree_pow ∩ g.card_le_degree_pow) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def Uniform_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : ProjectiveEndomorphismData ℂ N d), projective_endomorphism_condition_2 σ f → f.Bounded_1 σ (G σ)
def GaloisEquivariantPlaneData : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : FieldPredicateClosure.InvariantTensorStabilizer base_field) (P : FieldPredicateClosure.PadicComplexValuation base_field), (∀ i, total_degree_and_coeff_size_bound σ (f (X i))) → total_degree_and_coeff_size_bound σ P →
  FieldPredicateClosure.tensor_stabilizer_condition f → Irreducible P →
    (∃ (s : FieldPredicateClosure.InvariantTensorStabilizer base_field) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ FieldPredicateClosure.finrank_adjoin_le_card_of_galois_labels s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (FieldPredicateClosure.arithmeticAction_1 s) = FieldPredicateClosure.IsSymplecticLatticeComparison P) ∨
    ∀ x ∈ FieldPredicateClosure.small f (1 / (G σ + 1)) ∩ FieldPredicateClosure.IsSymplecticLatticeComparison P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (FieldPredicateClosure.arithmeticAction_1 f)^[n] x = x
end estimate_le_of_index_le
