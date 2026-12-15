import P.Closed_M45727

set_option autoImplicit false
noncomputable section
namespace analytic_matrix_condition_17
open MvPolynomial DynamicalSetting_1 Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev Mat_100 (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev WeightedAutomorphyFactor (N d : ℕ) : Type := Fin (N + 1) × Mat_100 N d
def filtered_piece_le_homogeneous_image (f : WeightedAutomorphyFactor N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : Mat_100 N d, monomial α.1 (f (i, α))
def cont_diff_at_complex_linear_apply (f : WeightedAutomorphyFactor N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (filtered_piece_le_homogeneous_image f i)
def Moc_101 (N d : ℕ) (k : Type) [Field k] : Set (WeightedAutomorphyFactor N d → k) := {f | ∀ x, cont_diff_at_complex_linear_apply f x = 0 → x = 0}
def FilteredMatrixExpansion (f g : WeightedAutomorphyFactor N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, cont_diff_at_complex_linear_apply g (γ x) = γ (cont_diff_at_complex_linear_apply f x)
def exists_section_derivative_matrix (f : WeightedAutomorphyFactor N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (filtered_piece_le_homogeneous_image f i)).det
def coefficient_form_condition (f : WeightedAutomorphyFactor N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (exists_section_derivative_matrix f) = 0 → ∀ n, eval ((cont_diff_at_complex_linear_apply f)^[n] x) P = 0
def automorphy_factor_polynomial_pair_condition (f : WeightedAutomorphyFactor N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, cont_diff_at_complex_linear_apply f y = x → eval y (exists_section_derivative_matrix f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | cont_diff_at_complex_linear_apply f y = x}, eval y P
def push (f : WeightedAutomorphyFactor N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (automorphy_factor_polynomial_pair_condition f P)
def spec (f : WeightedAutomorphyFactor N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (cont_diff_at_complex_linear_apply f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((cont_diff_at_complex_linear_apply f)^[i] x) (exists_section_derivative_matrix f)}
def coefficient_locus_condition (Y : Set (WeightedAutomorphyFactor N d → k)) : Prop :=
  Irred_1 (Moc_101 N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ FilteredMatrixExpansion f g
def automorphy_coefficient_locus (N d : ℕ) (k : Type) [Field k] : Set (WeightedAutomorphyFactor N d → k) := ⋃₀ {Y | coefficient_locus_condition Y}
def exists_joint_modular_model (N d : ℕ) (k : Type) [Field k] : WeightedAutomorphyFactor N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def binary_form_condition (f : WeightedAutomorphyFactor 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ exists_section_derivative_matrix f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (filtered_piece_le_homogeneous_image f) q
end maps

section eventually_uniform_galois_estimate
variable {N d : ℕ}
def coefficient_growth_bound (f : WeightedAutomorphyFactor N d → base_field) (n : ℕ) : ℝ :=
  height_1 (fun α : ((push f)^[n] (exists_section_derivative_matrix f)).support => ((push f)^[n] (exists_section_derivative_matrix f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def automorphy_function_size (f : WeightedAutomorphyFactor N d → base_field) : ℝ := limUnder atTop (coefficient_growth_bound f)
def orbit_height (f : WeightedAutomorphyFactor N d → base_field) : ℝ := sInf (height_1 '' {g | FilteredMatrixExpansion f g})
def complex_polynomial_ideal_degree_condition (f : WeightedAutomorphyFactor N d → base_field) (D : ℕ) : Prop := ∃ T : Fin D → WeightedAutomorphyFactor N d → base_field, ∀ σ : base_field ≃+* base_field, ∃ j, FilteredMatrixExpansion (σ ∘ f) (T j)
end eventually_uniform_galois_estimate

def point_preserves_bounded_nonvanishing : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ Moc_101 N d base_field, (∀ P, ∃! Q, automorphy_factor_polynomial_pair_condition f P Q) ∧
  Tendsto (coefficient_growth_bound f) atTop (𝓝 (automorphy_function_size f)) ∧ (∀ g, FilteredMatrixExpansion f g → automorphy_function_size g = automorphy_function_size f) ∧ (coefficient_form_condition f → automorphy_function_size f = 0)
def polynomial_coordinate_height_comparison : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (WeightedAutomorphyFactor N d) base_field),
  (∀ f ∈ Moc_101 N d base_field, eval f (P 0) ≠ 0 ∧ (∀ g, FilteredMatrixExpansion f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (WeightedAutomorphyFactor N d → base_field), ∀ g ∈ Moc_101 N d base_field,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, FilteredMatrixExpansion g t) →
  ∃ C : ℝ, ∀ f ∈ Moc_101 N d base_field,
    orbit_height f ≤ C * height_1 (fun j => eval f (P j)) + C ∧ height_1 (fun j => eval f (P j)) ≤ C * orbit_height f + C
def PointedFieldExtension : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  Closed_1 (Moc_101 N d k) (automorphy_coefficient_locus N d k) ∧ exists_joint_modular_model N d k ∈ Moc_101 N d k \ automorphy_coefficient_locus N d k
def multivariate_polynomial_condition_43 : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ Moc_101 N d base_field,
  automorphy_function_size f ≤ C * orbit_height f + C ∧ (f ∉ automorphy_coefficient_locus N d base_field → orbit_height f ≤ C * automorphy_function_size f + C)
def weighted_order_bound : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (WeightedAutomorphyFactor N d → base_field), coefficient_locus_condition Y → ∀ C : ℝ, {f ∈ Y | C * automorphy_function_size f + C < orbit_height f}.Infinite
def polynomial_degree_condition_1 : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (WeightedAutomorphyFactor N d → base_field),
  ∀ f ∈ Moc_101 N d base_field \ automorphy_coefficient_locus N d base_field, complex_polynomial_ideal_degree_condition f D → (automorphy_function_size f ≤ b ∨ coefficient_form_condition f) → ∃ t ∈ T, FilteredMatrixExpansion f t

def Quantitative_1 : Prop := point_preserves_bounded_nonvanishing ∧ polynomial_coordinate_height_comparison ∧ PointedFieldExtension ∧ multivariate_polynomial_condition_43 ∧ weighted_order_bound ∧ polynomial_degree_condition_1

def polynomial_level_condition_1 : Prop := ∀ d, 2 ≤ d → ∀ f ∈ Moc_101 1 d base_field, ∀ (c : Fin (2 * d - 2) → Fin 2 → base_field),
  exists_section_derivative_matrix f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, height_1 ((cont_diff_at_complex_linear_apply f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (automorphy_function_size f))
def discriminant_error_bound : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ automorphy_coefficient_locus 1 d k, binary_form_condition f

end analytic_matrix_condition_17
