import P.AnalyticLocalSection_M40789

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.dedekind_domain_field_condition_2

def bounded_relation_transfer (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded_1 g h → aeval y h = 0 → aeval w h = 0

abbrev polynomial_family_space (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def slice_intersection_dimension_bound {ι S : Type} {s s' r' : ℕ} (z : IndexedCoordinateData ι s s' r' S) : polynomial_family_space ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def universal_coordinate_data (ι : Type) (s s' r' : ℕ) : IndexedCoordinateData ι s s' r' (MvPolynomial (polynomial_family_space ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def monomial_count_bound_1 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def local_reconstruction_weight (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def polynomial_degree_bound (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def reconstruction_degree_sum_bound (N g W D l' : ℕ) : ℕ := 4 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + N * N + 4)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
