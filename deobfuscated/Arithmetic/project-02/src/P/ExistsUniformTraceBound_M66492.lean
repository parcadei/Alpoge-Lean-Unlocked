import P.PointSubgroupData_M89319

noncomputable section

namespace w_arith.ValuedFieldExtensions_5

open Module IntermediateFieldIndependence_2 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def trdeg_of_independent_coordinate_polynomials (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def finrank_adjoin_le_card_of_galois_labels : ℕ := finrank k⟮X.x⟯ K

def exists_real_invertible_intertwiner : K := ∏ i, (X.x - algebraMap k K (b i))

structure PolynomialIdentityWitness : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  exists_integral_tuple_nonvanishing : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions (-1) X.x

def pow_dvd_of_mem_sup_span (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def integral_and_residue_independent (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (finrank_adjoin_le_card_of_galois_labels X), pow_dvd_of_mem_sup_span v (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def first_factor_relation_of_product (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, integral_and_residue_independent v X b w φ (b π.1) (v (b π.1 - b π.2))

def exi_114 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (trdeg_of_independent_coordinate_polynomials X (φ * exists_real_invertible_intertwiner X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def arithmetic_function_family_of_intertwining (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def coordinate_pow_mem_of_homogeneous_system (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => arithmetic_function_family_of_intertwining b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def SquareCornerBounds (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * first_factor_relation_of_product v X b w (∑ i, a i • e i) ∧ first_factor_relation_of_product v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def exists_simultaneous_valuation_witness (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def local_component_lifting (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def homogeneous_relations_of_aeval_kernel : Set K := {η | η ∈ exists_simultaneous_valuation_witness v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ exists_simultaneous_valuation_witness v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure ValuationOperatorBounds (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  mab_100 : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), SquareCornerBounds v X b w (G w) δ
  op : ∀ η ∈ homogeneous_relations_of_aeval_kernel v X n₀ n₁ G q ν, ∀ a, v (exi_114 X b (u a) η) ≤ Real.exp θ

end

def valued_frame_principle (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  uniform_frame_valuation_principle fun L Ω F _ _ _ _ _ _ X β => 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ (s : ℕ) (b : Fin s → Ω), PolynomialIdentityWitness X b → p L Ω F X β s b

def translated_coordinate_eq_neg_trace_term : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), PolynomialIdentityWitness X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = exi_114 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, CompatibleReductionLift d a → ∀ η ∈ X.R 2 0, translated_coordinate_estimate X a η = -exi_114 X b (fun i => d (b i)) η

def trace_bound_valuation_extension_condition : Prop := valued_frame_principle fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  first_factor_relation_of_product (fun a => β a) X b w φ = frame_valuation X w β φ

def valuation_extension_condition_90 : Prop := valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) →
    linear_form_valuation_bound L X β ξ ((2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r)

def uniform_linear_form_valuation_bound_by_genus : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  valued_frame_principle fun L Ω F _ _ _ _ _ X β s b => prime_matrix_condition_of_siegel_geometry Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = exi_114 X b (u a) η) → ValuationOperatorBounds (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      linear_form_valuation_bound L X β ξ ((2 * g - 2) * (θ + coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u r - coordinate_pow_mem_of_homogeneous_system (fun a => β a) b u 1) +
        3 * ν * local_component_lifting (fun a => β a) q + A * δ)

def Local_1 : Prop := translated_coordinate_eq_neg_trace_term ∧ trace_bound_valuation_extension_condition ∧ valuation_extension_condition_90 ∧ uniform_linear_form_valuation_bound_by_genus

end w_arith.ValuedFieldExtensions_5
