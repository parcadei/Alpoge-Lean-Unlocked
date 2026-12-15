import P.WronskianValuationBounds_M38850
import P.ConePolynomialSystem_M63603

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition
open scoped Classical

abbrev exponent_vector_bound (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace exponent_vector_bound

variable {g J : ℕ} (κ : exponent_vector_bound g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def weighted_product_le_of_bounds : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem homogeneous_derivation_estimate : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem coordinate_degree_card_pos (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem nat_abs_le_level_bound (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem alpha_nonneg : 0 ≤ κ.α := by unfold α; positivity

theorem alpha_le_one : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem z_nonneg : 0 ≤ κ.z := by unfold z; positivity

end exponent_vector_bound

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def absolute_value_matrix_bound (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : exponent_vector_bound g J) (θ : ℝ), 0 ≤ θ ∧
  ValuationOperatorBounds v X b n₀ n₁ G q κ.ν u 0 θ ∧ WronskianValuationBounds v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (coordinate_pow_mem_of_homogeneous_system v b u 1 - κ.α * local_component_lifting v q) + coordinate_pow_mem_of_homogeneous_system v b u r - coordinate_pow_mem_of_homogeneous_system v b u 1) + 3 * κ.z * local_component_lifting v q ≤ y

structure Wro_100 (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ} (C : GaloisEquivariantPlaneData F K n)

def basis_approximation_condition (g n₀ n₁ N₀ J m : ℕ) (X : Frame base_field K) {s : ℕ} (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → base_field) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span base_field (.range f) = X.R m 0 → ∃ Z : Finset base_field, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E base_field] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue base_field ℝ → ℝ), (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) →
    Real.exp (l v) * frame_local_height v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : base_field) = 1 ∧ ∃ ν : Fin g,
    absolute_value_matrix_bound (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.lie_word_functional_of_graph_condition l ≤ m * (m - 1) / 2 * T.lie_word_functional_of_graph_condition y + finrank ℚ E * (A + ε * h)

def local_bound_on_absolute_values : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
    ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      projective_point_field_condition C g n₀ n₁ N₀ X b e A₀ ∧ ConePolynomialSystem X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p b u → ∀ ε > 0,
        basis_approximation_condition g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame base_field K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def spanning_family_with_cartier_bounds (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span base_field (.range (G w)) = X.R w 0 ∧ ∀ j, C.cartier_image_condition F (G w j)) ∧
  ∀ v : AbsoluteValue base_field ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → base_field) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, compatible_field_maps V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, compatible_field_maps V v → ∃ θ, θ ≠ 0 ∧ weighted_membership_condition X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.cartier_image_condition F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap base_field K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → weighted_membership_condition X V.nonunits 2 (G 2 j))

theorem finite_place_iff_exists_submodule : finite_place_condition_at_indices C X g l ν ↔ ∃ G, spanning_family_with_cartier_bounds C X g l ν G := Iff.rfl

def wronskian_product_bound_condition (m : ℕ → ℕ) : Prop := ∃ G, spanning_family_with_cartier_bounds C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue base_field ℝ), valued_extension_condition.UniformSectionFrameBounds v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    Wro_100 v X n₀ n₁ G (up q) ν m

def rational_functional_bound (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : exponent_vector_bound g J, wronskian_product_bound_condition C X g l κ.ν κ.m ∧ κ.weighted_product_le_of_bounds ≤ y

end

def number_field_absolute_value_bound_4 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
    (C : GaloisEquivariantPlaneData F K n), finrank ℚ F ≤ d → prime_matrix_condition_of_siegel_geometry base_field K = g → ∃ (Y : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ),
      MarkedNodePair C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConePolynomialSystem Y b g ((N₀ + 1) ^ 2) V ∧ number_field_descent fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → (∀ l, rational_functional_bound C Y g l J (R l)) →
          LinearIndependent base_field f → Submodule.span base_field (.range f) = Y.R m 0 → LocalBasisConditions C Y m f γ γ' →
            compact_chart_density_gluing γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2 + ε) * algebraic_dependence_over_tower F) / finrank ℚ F + ε * C.H) + A)

end w_arith.ValuedFieldExtensions_5
