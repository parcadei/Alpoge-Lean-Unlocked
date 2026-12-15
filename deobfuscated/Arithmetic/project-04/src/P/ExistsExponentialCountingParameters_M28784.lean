import P.PairedIntegralsEqDiagonal_M14733

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def l_series_condition : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def indexed_scalar (i : ι) (p : Fin Q.N) : R := if p ∈ Q.scaled_ball_mean_le_integral then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def coordinate_pow_mem_of_homogeneous_system (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def exists_exponential_counting_parameters (t : ι → Fin Q.N) : R := ∏ i, Q.indexed_scalar z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.indexed_scalar z i (t.2 i)
def reduction_of_canonical_height_hypotheses (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.coordinate_pow_mem_of_homogeneous_system S z i (t i)
def lie_word_functional_of_index_bounds (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.coordinate_pow_mem_of_homogeneous_system S z i (t.2 i)

end System

def polynomial_valuation_condition : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.EquivariantRadialContraction → Q.DifferentialGenericPoint x →
  Q.filtered_piece_le_homogeneous_image x = Set.range (fun i => (S i, z i)) → (∃ t, Q.exists_exponential_counting_parameters z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.lie_word_functional_of_index_bounds S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.lie_word_functional_of_index_bounds S z t) ≤ O.valuation (Q.reduction_of_canonical_height_hypotheses S z t')) ∧
      (∀ a, Q.rooted_direction_relation x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.exists_exponential_counting_parameters z t)) ∧
      (Q.Num_100 x O ↔ ∃ t', ∀ t, O.valuation (Q.reduction_of_canonical_height_hypotheses S z t) ≤ O.valuation (Q.lie_word_functional_of_index_bounds S z t'))

def valued_polynomial_condition_1 : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.EquivariantRadialContraction →
  Q.DifferentialGenericPoint x → (Q.filtered_piece_le_homogeneous_image x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.filtered_piece_le_homogeneous_image x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.DifferentialGenericPoint (ρ ∘ x') ∧ Q.filtered_piece_le_homogeneous_image (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def valuation_polynomial_condition_2 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def valued_multivariate_condition : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.DifferentialGenericPoint (ρ ∘ x) ↔ Q.DifferentialGenericPoint x) ∧ (∀ z ∈ Q.filtered_piece_le_homogeneous_image x, (z.1, ρ ∘ z.2) ∈ Q.filtered_piece_le_homogeneous_image (ρ ∘ x)) ∧
  (Q.finite_lattice_configuration x → Q.finite_lattice_configuration (ρ ∘ x) ∧ (Q.filtered_piece_le_homogeneous_image (ρ ∘ x)).encard = (Q.filtered_piece_le_homogeneous_image x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.rooted_direction_relation (ρ ∘ x) O (ρ a) ↔ Q.rooted_direction_relation x (O.comap ρ) a) ∧ (Q.Num_100 (ρ ∘ x) O ↔ Q.Num_100 x (O.comap ρ)))

def valuation_polynomial_condition_28 : Prop := Genus_1.ideal_sheaf_locus_condition → valued_polynomial_condition_1
def valuation_specialization_condition_9 : Prop := l_series_condition → polynomial_valuation_condition → valued_polynomial_condition_1 → valuation_polynomial_condition_2 → valued_multivariate_condition → Genus_1.sign_exponent_encoding_over_fg_subring

end w_arith.PolynomialLinearAlgebra_1.Cone
