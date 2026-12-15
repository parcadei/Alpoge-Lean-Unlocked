module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

def polynomial_matrix_degree_bound_2 {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def sequence_index_condition (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → polynomial_matrix_degree_bound_2 A (β g)

def degreeBound_1 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => degreeBound_1 n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def polynomial_coefficient_hypothesis : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def polynomial_identity_condition_11 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def bounded_polynomial_matrix_row_reduction : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def sequence_index_succ_of_cubic_rescaling : Prop := ∀ n β, sequence_index_condition n β → sequence_index_condition (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def polynomial_matrix_bound_of_total_degree : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    polynomial_matrix_degree_bound_2 A (degreeBound_1 (card σ) g)

def projective_point_field_condition (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, Bounded_1 g (A m i)

abbrev map_int_coefficients (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev ideal_of_integer_polynomials (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => map_int_coefficients Λ (f j))

variable (G : ℕ → ℕ)

def degree_bound_le_of_le_genus : Prop := ∀ n g, n ≤ g → degreeBound_1 n g ≤ G g

def comm_ring_family_condition (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), projective_point_field_condition g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    projective_point_field_condition (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (map_int_coefficients Λ) *ᵥ x = 0 → ∃ z, B.map (map_int_coefficients Λ) *ᵥ z = x

def polynomial_reduction_condition_1 : Prop := comm_ring_family_condition G fun _ _ => True

def polynomial_relation_condition : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), projective_point_field_condition g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def polynomial_elimination_principle : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), projective_point_field_condition g A → (∀ m, Bounded_1 g (b m)) →
  (∃ x, A.map (map_int_coefficients ℚ) *ᵥ x = map_int_coefficients ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, Bounded_1 (G g) (x i)) ∧ A *ᵥ x = N • b

def affine_ratio_polynomial_system_condition : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, Bounded_1 g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def exists_derivation_adjustment_for_square_bounds : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def multivariate_polynomial_condition_6 : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), projective_point_field_condition g A → card κ ≤ g → (∀ j, Bounded_1 g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), projective_point_field_condition (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (map_int_coefficients Λ) *ᵥ x) i ∈ ideal_of_integer_polynomials Λ f) → ∃ z, B.map (map_int_coefficients Λ) *ᵥ z = x

def Regular_1 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, Bounded_1 g (f j)) → Bounded_1 g h →
  (∀ x, map_int_coefficients ℚ h * x ∈ ideal_of_integer_polynomials ℚ f → x ∈ ideal_of_integer_polynomials ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, map_int_coefficients Λ h * x ∈ ideal_of_integer_polynomials Λ f → x ∈ ideal_of_integer_polynomials Λ f

def bounded_regular_linear_combination_mod_ideal : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def polynomial_chart_condition_at_point {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def AffineRatioCover : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, Bounded_1 g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, polynomial_chart_condition_at_point (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), Bounded_1 (G g) h ∧ polynomial_chart_condition_at_point (Ideal.span (Set.range f)) T (f ∘ s) h x

def polynomial_jet_compatibility : Prop := polynomial_reduction_condition_1 G ∧ polynomial_relation_condition G ∧ polynomial_elimination_principle G ∧ affine_ratio_polynomial_system_condition G ∧ exists_derivation_adjustment_for_square_bounds G ∧ multivariate_polynomial_condition_6 G ∧
  Regular_1 G ∧ bounded_regular_linear_combination_mod_ideal G ∧ AffineRatioCover G

def block_polynomial_condition_1 : Prop := polynomial_coefficient_hypothesis → polynomial_identity_condition_11 → bounded_polynomial_matrix_row_reduction → sequence_index_succ_of_cubic_rescaling
def polynomial_elimination_property_5 : Prop := sequence_index_succ_of_cubic_rescaling → polynomial_matrix_bound_of_total_degree
def polynomial_support_condition_20 : Prop := ∀ G G', theta_locus_at 1 G G' → degree_bound_le_of_le_genus G'
def polynomial_family_condition_25 : Prop := polynomial_matrix_bound_of_total_degree → ∀ G G', Lift G G' → degree_bound_le_of_le_genus G → comm_ring_family_condition G' fun Λ _ => IsField Λ
def polynomial_evaluation_condition_56 : Prop := ∀ G G', Lift G G' → comm_ring_family_condition G (fun Λ _ => IsField Λ) → polynomial_relation_condition G'
def polynomial_relation_condition_44 : Prop := ∀ G G', Lift G G' → comm_ring_family_condition G (fun Λ _ => IsField Λ) → polynomial_relation_condition G → polynomial_reduction_condition_1 G'
def elimination_of_lifted_substitution : Prop := polynomial_matrix_bound_of_total_degree → ∀ G G', Lift G G' → degree_bound_le_of_le_genus G → polynomial_elimination_principle G'
def polynomial_specialization_condition_83 : Prop := ∀ G G', Lift G G' → polynomial_elimination_principle G → affine_ratio_polynomial_system_condition G'
def resultant_specialization_bound : Prop := polynomial_matrix_bound_of_total_degree → ∀ G G', Lift G G' → degree_bound_le_of_le_genus G → exists_derivation_adjustment_for_square_bounds G'
def multivariate_relation_condition_19 : Prop := ∀ G G', Lift G G' → polynomial_reduction_condition_1 G → multivariate_polynomial_condition_6 G'
def polynomial_relation_principle : Prop := ∀ G G', Lift G G' → multivariate_polynomial_condition_6 G → polynomial_elimination_principle G → Regular_1 G'
def polynomial_descent_condition_3 : Prop := polynomial_matrix_bound_of_total_degree → ∀ G G', Lift G G' → degree_bound_le_of_le_genus G → bounded_regular_linear_combination_mod_ideal G'
def affine_ratio_cover_of_prime_independence : Prop := ∀ G G', Lift G G' → multivariate_polynomial_condition_6 G → AffineRatioCover G'

end w_arith.number_field_absolute_value_condition_33
