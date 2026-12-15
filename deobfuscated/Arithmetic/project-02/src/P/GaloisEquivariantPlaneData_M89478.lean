import P.ExistsUniformTraceBound_M66492
import P.ExistsIntegralModelAtLevel_M90412
import P.Closed_M45727

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → base_field) : ℝ := height_1 fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E base_field] (a : E) : base_field := algebraMap E base_field a

def GeneratedFunctionAlgebra (E : Type) [Field E] [Algebra E base_field] (a : base_field) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E base_field] where
  inf : InfinitePlace E → AbsoluteValue base_field ℝ
  fin : FinitePlace E → AbsoluteValue base_field ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  exists_finite_homogeneous_equations : ∀ v (a : E), fin v (up a) = v a

def Ext.lie_word_functional_of_graph_condition {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E) (φ : AbsoluteValue base_field ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure GaloisEquivariantPlaneData (F K : Type) [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] (n : ℕ) where
  ρ : (base_field ≃ₐ[F] base_field) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) base_field
  map_aeval_eq_aeval_map_of_compatible : ∀ γ c, ρ γ (algebraMap base_field K c) = algebraMap base_field K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  energy_gap_le_perturbed_norm_sq : SmoothCurve_1.QuadraticAlgebraPresentation n z G
  rat : ∀ m, GeneratedFunctionAlgebra F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ} (C : GaloisEquivariantPlaneData F K n)

def GaloisEquivariantPlaneData.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def GaloisEquivariantPlaneData.cartier_image_condition (E : Type) [Field E] [Algebra E base_field] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def homogeneous_elimination_estimate (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def polynomial_direction_condition_1 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) : Prop :=
  n' + r = s ∧ LinearIndependent base_field u ∧ LinearIndependent base_field (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame base_field K) {s : ℕ} (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K)

def frame_local_height {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → Place_1 k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure projective_point_field_condition [NumberField F] (A₀ : ℝ) : Prop where
  branch : PolynomialIdentityWitness X b
  card : finrank_adjoin_le_card_of_galois_labels X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  der_100 : ∀ (γ : base_field ≃ₐ[F] base_field) i, ∃ j, γ (b i) = b j
  rat : C.cartier_image_condition F X.x ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  mab_100 : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue base_field ℝ,
    IsNonarchimedean v → v (N₀.factorial : base_field) = 1 → ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, SquareCornerBounds v X b w (e w) (-Real.log (v M))

def approximation_condition {r : ℕ} (u : Fin r → Fin s → base_field) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span base_field (.range f) = X.R m 0 → ∃ Z : Finset base_field, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E base_field] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue base_field ℝ → ℝ), (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) →
    Real.exp (l v) * frame_local_height v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : base_field) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ ValuationOperatorBounds (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + coordinate_pow_mem_of_homogeneous_system (T.fin v) b u r - coordinate_pow_mem_of_homogeneous_system (T.fin v) b u 1) + 3 * ν * local_component_lifting (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.lie_word_functional_of_graph_condition l ≤ m * (m - 1) / 2 * T.lie_word_functional_of_graph_condition y + finrank ℚ E * (A + ε * h)

end

def is_arithmetic_subgroup : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
    ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K), projective_point_field_condition C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p b u → ∀ ε > 0,
        approximation_condition g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame base_field K)

def compatible_field_maps (V : ValuationSubring K) (v : AbsoluteValue base_field ℝ) : Prop := ∀ a, algebraMap base_field K a ∈ V ↔ v a ≤ 1

def weighted_membership_condition (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def finite_place_condition_at_indices [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span base_field (.range (G w)) = X.R w 0 ∧ ∀ j, C.cartier_image_condition F (G w j)) ∧
  ∀ v : AbsoluteValue base_field ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → base_field) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, compatible_field_maps V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, compatible_field_maps V v → ∃ θ, θ ≠ 0 ∧ weighted_membership_condition X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.cartier_image_condition F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap base_field K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → weighted_membership_condition X V.nonunits 2 (G 2 j))

def embedding_order_condition (σ : base_field →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame base_field K) (d p : Polynomial base_field) (i : ℕ),
  C.cartier_image_condition F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen base_field Y.x) p =
    Algebra.trace base_field⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def dedekind_weight_condition_2 : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field E] [NumberField E] [Algebra E base_field] [Field K]
    [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n) (X : Frame base_field K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → finrank ℚ F ≤ d → prime_matrix_condition_of_siegel_geometry base_field K = g → C.cartier_image_condition F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, finite_place_condition_at_indices C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.cartier_image_condition E (s j)) → LinearIndependent base_field s →
    Submodule.span base_field (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : base_field →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → embedding_order_condition C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue base_field ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      compatible_field_maps V v' → weighted_membership_condition X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end w_arith.ValuedFieldExtensions_5
