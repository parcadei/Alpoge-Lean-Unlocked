module
public import P.TransferDerivationBounds_M47247

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure DerivationEmbeddingInvariance (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def DerivationEmbeddingInvariance.Regular_1 (A : DerivationEmbeddingInvariance K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def DerivationEmbeddingInvariance.relations_of_local_forms {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) : DerivationEmbeddingInvariance K n where
  T := T
  inf w := Matrix.of fun i j => L (h_loc_6440 w i) j
  fin v := Matrix.of fun i j => L (arithmetic_parameter_bound_3 v i) j

def linear_forms_height_bound {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def number_field_height_bound_2 (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def finite_place_weight (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def exists_kernel_vector_or_bounded_multiplier (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ finite_place_weight v ^ (-(a v i : ℤ))}

def weighted_theta_height (A : DerivationEmbeddingInvariance K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def adelic_theta_height (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (finite_place_weight v)

def exists_unimodular_of_eval_independent (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def adelic_basis_condition (A : DerivationEmbeddingInvariance K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ exists_kernel_vector_or_bounded_multiplier A a ∧ lam k = weighted_theta_height A b (x k) ∧
    ∀ z ∈ exists_kernel_vector_or_bounded_multiplier A a, z ∉ exists_unimodular_of_eval_independent x k.val → lam k ≤ weighted_theta_height A b z

def first_rows (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev integral_coordinate_index (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def subsets_equiv_fin_choose (n s : ℕ) : integral_coordinate_index n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def subset_index_embedding (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((subsets_equiv_fin_choose n s).symm I).1.orderEmbOfFin ((subsets_equiv_fin_choose n s).symm I).2

def compound_matrix {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (subset_index_embedding n s I) (subset_index_embedding n s J)).det

def plucker_coordinates {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (subset_index_embedding n s I a)).det

def transform_section_component (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def subspace_height (U : Submodule K (Fin n → K)) : ℝ := affineHeight_1 (plucker_coordinates (transform_section_component U))

def selected_row_minors {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  plucker_coordinates fun a => L (J a)

def exterior_coordinate_subspace {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {mem_domain_of_image_mem | ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ om = 0 → selected_row_minors L J ⬝ᵥ mem_domain_of_image_mem = 0}
  add_mem' := by
    intro p q hp hq J blo_104
    simp [dotProduct_add, hp J blo_104, hq J blo_104]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J blo_104
    simp [dotProduct_smul, hp J blo_104]

def linear_forms_subspace_condition {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ exterior_coordinate_subspace L (plucker_coordinates (transform_section_component T)) = Submodule.span K {plucker_coordinates (transform_section_component T)}

end w_arith.Roth_1.Subspace_1
