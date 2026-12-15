import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F base_field] [Field E] [NumberField E] [Algebra E base_field] [Field K]
  [Algebra base_field K] {n N : ℕ} (C : GaloisEquivariantPlaneData F K n) (X : Frame base_field K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure LocalBasisConditions : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : base_field →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    embedding_order_condition C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue base_field ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    compatible_field_maps V v' → weighted_membership_condition X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def compact_chart_density_gluing : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def uniform_pair_approximation (v : AbsoluteValue base_field ℝ) (y : ℝ) : Prop := (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system v b u r ≤ y ∨
  v (N₀.factorial : base_field) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ ValuationOperatorBounds v X b n₀ n₁ (aeval_preserves_congruence e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + coordinate_pow_mem_of_homogeneous_system v b u r - coordinate_pow_mem_of_homogeneous_system v b u 1) + 3 * ν * local_component_lifting v (up q) ≤ y

def bounded_embedding_set (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def absolute_value_condition_3 : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame base_field K) (b : Fin s → base_field)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), projective_point_field_condition C g n₀ n₁ N₀ X b e A₀ → MarkedNodePair C X b N₀ ∧
    ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def number_field_norm_condition_6 : Prop := AbsoluteValueExtensionLaws → absolute_value_condition_3

def global_absolute_value_condition_5 : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) base_field) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : Place_1 base_field K), Q.finrank_le_sum_local_contributions 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) →
    v γ.det * frame_local_height v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * frame_local_height v X b m f Q ≤ A ^ r)
def arithmetic_height_condition_18 : Prop := Bou_101 → global_absolute_value_condition → global_absolute_value_condition_5

def absolute_value_extension_property : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => number_field_descent fun E _ _ _ =>
  number_field_descent fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  GeneratedFunctionAlgebra E ≤ GeneratedFunctionAlgebra E' → MarkedNodePair C Y b N₀ → (∀ j, f j ∈ X.R m 0) → LocalBasisConditions C X m f γ γ' → ∃ l : AbsoluteValue base_field ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 Y.x) →
      Real.exp (l v) * frame_local_height v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (compact_chart_density_gluing γ γ' / finrank ℚ E - A) ≤ T.lie_word_functional_of_graph_condition l
def number_field_absolute_value_laws : Prop := AbsoluteValueExtensionLaws → ArchimedeanFormConditions → global_absolute_value_condition_5 → absolute_value_extension_property

def absolute_height_condition_9 : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : FinitePlaceParameters F)
  (X : Frame base_field K) (s r g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), MarkedNodePair C X b N₀ → EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, finite_place_condition_at_indices C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    bounded_embedding_set g n₀ n₁ c q (A * (B + ht b + algebraic_dependence_over_tower F + 1)) ∧ ∀ (v : AbsoluteValue base_field ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → uniform_pair_approximation X g n₀ n₁ N₀ b u e c q v
        (t * (R l * sum_sq_norm_inner_matrix_mul_vec_eq l + (2 * g - 2) * (P.exists_integral_tuple_nonvanishing l - Real.log (l N₀.factorial))))
def absolute_height_condition_23 : Prop := AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → prime_power_window_absolute_value_bound → absolute_height_condition_9

def exists_bounded_complexity_absolute_data : Prop := number_field_descent fun F _ _ _ => number_field_descent fun E _ _ _ => ∀ (P : FinitePlaceParameters F) (T : Ext E) (D : rooted_direction_relation F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue base_field ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * sum_sq_norm_inner_matrix_mul_vec_eq (D.fin v) + χ * (P.exists_integral_tuple_nonvanishing (D.fin v) - Real.log (D.fin v n)))) ∧
    T.lie_word_functional_of_graph_condition y ≤ finrank ℚ E * ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + χ * algebraic_dependence_over_tower F) / finrank ℚ F + χ * Real.log n + a)
def absolute_value_extension_bound_7 : Prop := AbsoluteValueExtensionLaws → exists_bounded_complexity_absolute_data

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, uniform_galois_plane_property fun F K _ _ _ _ _ _ C =>
  number_field_descent fun E _ _ _ => ∀ (X Y : Frame base_field K) (n₀ n₁ s r : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → finrank ℚ F ≤ d →
  prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.cartier_image_condition F X.x → projective_point_field_condition C g n₀ n₁ N₀ Y b e A₀ →
  EquivariantHeightBounds F b u η → approximation_condition g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, finite_place_condition_at_indices C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span base_field (.range f) = X.R m 0 →
  LocalBasisConditions C X m f γ γ' → compact_chart_density_gluing γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2) * algebraic_dependence_over_tower F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + algebraic_dependence_over_tower F + 1))
def valuation_extension_condition_5 : Prop := AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → ArchimedeanFormConditions → absolute_value_condition_3 → absolute_value_extension_property → absolute_height_condition_9 → exists_bounded_complexity_absolute_data → Core

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
