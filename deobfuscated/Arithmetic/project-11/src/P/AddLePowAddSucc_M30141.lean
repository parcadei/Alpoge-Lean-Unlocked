import P.DerivationEmbeddingInvariance_M77914
import P.IntegralMatrixFamilyHeight_M51821
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

def exists_adelic_basis_of_local_frames : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
    (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam

def exists_permutation_with_mul_vec_bounds : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def uniform_absolute_bound_condition (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), linear_forms_height_bound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b| ≤ C n R d * number_field_height_bound_2 K h₁

def place_height_bound_condition (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def uniform_height_estimate_1 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), linear_forms_height_bound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ exists_kernel_vector_or_bounded_multiplier (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * number_field_height_bound_2 K h₁) * min (lam i) (lam j)

def absolute_value_condition_8 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    compound_matrix s (M * N) = compound_matrix s M * compound_matrix s N ∧ compound_matrix s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, plucker_coordinates (fun b => M *ᵥ u b) = compound_matrix s M *ᵥ plucker_coordinates u

def archimedean_bound_hypothesis : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def absolute_value_bound_condition_7 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def absolute_value_extension_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ affineHeight_1 ξ = affineHeight_1 (plucker_coordinates (first_rows u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ blo_104 : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = plucker_coordinates (fun a : Fin (n - k) => u (J.orderEmbOfFin blo_104 a))

def absolute_value_bound_spec (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), linear_forms_height_bound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -adelic_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (number_field_height_bound_2 K h₁ + Real.log (finite_place_finset_weight T) + S₀) ≤ h →
      affineHeight_1 (plucker_coordinates (first_rows x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def kappa37_1 (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + h_arg_1109 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, complex_transform_condition (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def absolute_bound_of_complex_transform_spec : Prop :=
  ∀ (complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_arg_1109 : ℕ → ℕ → ℕ → ℕ), complex_transform_bound_condition complex_transform_condition → uniform_absolute_bound_condition C₃ →
    uniform_height_estimate_1 h_arg_1109 → absolute_value_condition_8 → archimedean_bound_hypothesis → absolute_value_bound_condition_7 →
        absolute_value_extension_condition_3 → absolute_value_bound_spec (kappa37_1 complex_transform_condition C₃ h_arg_1109)

def uniform_ternary_bound_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), linear_forms_height_bound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R)
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), adelic_basis_condition (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affineHeight_1 (plucker_coordinates (first_rows x k hk.le)) + C n R d * number_field_height_bound_2 K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      exterior_coordinate_subspace L (plucker_coordinates (first_rows x k hk.le)) = Submodule.span K {plucker_coordinates (first_rows x k hk.le)}

def linear_forms_subspace_bound : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    linear_forms_height_bound L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), linear_forms_subspace_condition L T →
      subspace_height T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def local_absolute_value_condition_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affineHeight_1 y ≤ subspace_height T

def uniform_height_bound_1 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      linear_forms_height_bound (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight_1 L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight_1 L)

def admissible_height_bound (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm_1 w (μ • x) ≤ Real.exp (affineHeight_1 x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finite_place_vector_value v (μ • x)

def kappa38_1 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + h_arg_10363 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def effective_subspace_bound_of_height_bounds : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), exists_adelic_basis_of_local_frames →
    uniform_absolute_bound_condition C₃ → uniform_ternary_bound_spec C₇ → linear_forms_subspace_bound → local_absolute_value_condition_1 →
        uniform_height_bound_1 Cₛ → admissible_height_bound h_arg_10363 →
    absolute_value_bound_spec G → effective_subspace_bound_2 (kappa38_1 G C₃ C₇ Cₛ h_arg_10363)

def galois_overfield_discriminant_bound (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def affine_height_map_embedding : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affineHeight_1 (fun i => ι (x i)) = affineHeight_1 x

def affine_height_map_automorphism : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affineHeight_1 (fun i => g (x i)) = affineHeight_1 x

def number_field_place_bound_1 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (integer_vector_height z) ≤ (Module.finrank ℚ M : ℝ) * affineHeight_1 y + Real.log (Module.finrank ℚ M)

def add_le_pow_add_succ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def absolute_value_condition_81 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), effective_subspace_bound_2 A → galois_overfield_discriminant_bound C → affine_height_map_embedding →
    affine_height_map_automorphism → number_field_place_bound_1 → effective_subspace_bound (add_le_pow_add_succ A C)

end ExplicitBounds_1.EffectiveSubspace_1
