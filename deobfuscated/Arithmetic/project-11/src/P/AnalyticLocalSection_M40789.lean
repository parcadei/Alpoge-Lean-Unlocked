import P.PolynomialSizeBounds_M77030

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith MvPolynomial NumberField Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
    NumberFieldPolynomials_7.FiltrationBreakpoints
  w_arith.V.EffectiveForm_1
open Fintype (card)

section embedded_coordinate_family
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def row_100 (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end embedded_coordinate_family

def local_section_absolute_value_condition : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (row_100 M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def absolute_value_condition_11 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, row_100 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure IndexedCoordinateData (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def IndexedCoordinateData.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : IndexedCoordinateData ι s s' r' S) :
    IndexedCoordinateData ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def indexed_data_of_matrices {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : IndexedCoordinateData ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure AnalyticLocalSection (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace AnalyticLocalSection
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AnalyticLocalSection σ s s' r) {S : Type}
  [CommRing S]
  (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S)

def valuation_weight_bound (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def coordinate_pow_mem_of_homogeneous_system (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def filtered_piece_le_homogeneous_image : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def subset_coordinate_polynomial (i : Fin (s + r + 1)) : S := lead (κ.filtered_piece_le_homogeneous_image z) κ.τ i

def exists_valuation_adapted_coordinates : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def split_coordinate_poly (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def eval2_pderiv_sum_smul_map : PolynomialVariable (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.exists_valuation_adapted_coordinates z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then row_100 (κ.filtered_piece_le_homogeneous_image z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.subset_coordinate_polynomial z (j.natAdd s).succ, 1 - κ.split_coordinate_poly (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else row_100 (κ.filtered_piece_le_homogeneous_image z) κ.τ (j.natAdd s) l,
      κ.subset_coordinate_polynomial z (j.natAdd s).succ, κ.split_coordinate_poly (s + j) - κ.split_coordinate_poly (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.subset_coordinate_polynomial z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.subset_coordinate_polynomial z (j.natAdd s).castSucc,
      κ.split_coordinate_poly (s + j + 1) - κ.split_coordinate_poly (s + j), 0)

def local_exponent_sum_sub_correction (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.subset_coordinate_polynomial z (Fin.last _) ^ l', κ.subset_coordinate_polynomial z ⟨s, by omega⟩ ^ l',
    l' * (κ.split_coordinate_poly (s + r) - κ.split_coordinate_poly s) - κ.coordinate_pow_mem_of_homogeneous_system D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular_1 (W : ℕ) : Prop := κ.valuation_weight_bound W ∧ IsUnit (κ.exists_valuation_adapted_coordinates z) ∧ ∀ i, IsUnit (κ.subset_coordinate_polynomial z i)
end AnalyticLocalSection

def exists_factor_cyclic_quotient (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def polynomial_height_condition_37 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : PointedFieldExtension σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.EtaleSolution x V A →
  𝓛.RelatedMatrixImages x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  matrix_coordinate_bound x V (J / k) → let z := indexed_data_of_matrices ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (infinite_place_bounds_1 : InfinitePlace ℚ → AnalyticLocalSection σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → AnalyticLocalSection σ s 𝓛.s r), (∀ b, AbcStatement_1.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range infinite_place_bounds_1 ∪ Set.range κ₁, κ.Regular_1 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (exists_factor_cyclic_quotient u (infinite_place_bounds_1 w).real ((infinite_place_bounds_1 w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (exists_factor_cyclic_quotient u (κ₁ w).real ((κ₁ w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    J ≤ ExplicitBounds_1.place_selection_height (fun κ : AnalyticLocalSection σ s 𝓛.s r => exists_factor_cyclic_quotient u κ.real (κ.local_exponent_sum_sub_correction z D W l')) infinite_place_bounds_1 κ₁

structure IndexedClassPresentation (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : IndexedCoordinateData (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  exists_chart_for_parameter_fiber : ψ → AnalyticLocalSection σ s s' r
  classes : LaurentExponentData Φ (Bool × Bool) ψ (PolynomialVariable (σ ⊕ Fin r) r' r)

def is_etale_polynomial_presentation {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def IndexedClassPresentation.EncodingSizeBounds {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : PointedFieldExtension σ r)
    (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      eval_sum_vars c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, eval_sum_vars c z.x (𝓛.ρ i) = 0 ∧ (MultivariateArithmetic.exponential_integrability_inequality.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, eval_sum_vars c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else eval_sum_vars c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        eval_sum_vars c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.exists_chart_for_parameter_fiber f).Regular_1 z W ∧ is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (some (𝒩.classes.β f))
    ((𝒩.exists_chart_for_parameter_fiber f).local_exponent_sum_sub_correction z D W l') ∧ ∀ i, is_etale_polynomial_presentation v (𝒩.exists_chart_for_parameter_fiber f).real (𝒩.classes.z f i)
        ((𝒩.exists_chart_for_parameter_fiber f).eval2_pderiv_sum_smul_map z i)

def arithmetic_degree_of_encoding_bounds : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : PointedFieldExtension σ r)
  (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ 𝓛.s Φ Unit) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), vanishes_on_ideal I c →
      PolynomialDifferential_3.satisfies_presentation_1 𝓜 c T Θ v →
    𝒩.EncodingSizeBounds 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, vanishes_on_ideal I c →
      witt_evaluation_witness_condition 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def local_section_absolute_value_growth_condition (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : PointedFieldExtension σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Pol_100 g → card γ' ≤ g →
      (∀ k, AbcStatement_1.ht (c' k) ≤ Λ) →
  (∀ i, (MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.EtaleSolution x V A → 𝓛.RelatedMatrixImages x A
      ν Λ →
  (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) →
  (tuple_height_bound_1 (G g) (G g * (𝓛.height_1 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), theta_value_entry_nonvanishing (G g) 𝓜 I ∧
        𝒩.classes.Pol_100 (G g) ∧
    vanishes_on_ideal I c ∧ (∀ k, AbcStatement_1.ht (c k) ≤ G g * (𝓛.height_1 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), vanishes_on_ideal I c'' →
      PolynomialDifferential_3.satisfies_presentation_1 𝓜 c'' T Θ v' → 𝒩.EncodingSizeBounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    PolynomialDifferential_3.satisfies_presentation_1 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, AbcStatement_1.ht (v f) ≤ G g * (𝓛.height_1 + Λ + ∑ l, AbcStatement_1.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = indexed_data_of_matrices ε x V A ν ∧
    ∀ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W → κ ∈ Set.range 𝒩.exists_chart_for_parameter_fiber

def correspondence_of_bounded_coordinates : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  tuple_height_bound_1 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → IntegralPolynomialModel.tuple_height_bound_1 e m J t

def etale_solution_polynomial_height_condition : Prop := local_section_absolute_value_condition → absolute_value_condition_11 → polynomial_height_condition_37
def absolute_value_of_elimination_and_substitution : Prop :=
  PolynomialAlgebra_2.polynomial_model_condition_3 → absolute_value_condition_11 → fraction_generator_mv_polynomial_condition → polynomial_substitution_condition_2 → mv_polynomial_criterion_2 →
      arithmetic_degree_of_encoding_bounds
def siegel_generator_step_growth_transfer : Prop := bombieri_lang_height_conjecture_1 → siegel_generator_iteration_bounds → ∀ a G G', NumberFieldPolynomials_7.FiltrationBreakpoints.SiegelGeneratorStep a G G' →
    arithmetic_polynomial_condition_14 a G → local_section_absolute_value_growth_condition a G'
def etale_solution_uniform_height_condition : Prop := siegel_generator_iteration_bounds → polynomial_height_condition_37 → arithmetic_degree_of_encoding_bounds → ∀ a G G',
  NumberFieldPolynomials_7.FiltrationBreakpoints.SiegelGeneratorStep a G G' → local_section_absolute_value_growth_condition a G → number_field_polynomial_size_condition_2 a G → arithmetic_polynomial_bound_3 a G'
def trace_bound_reduction : Prop := siegel_generator_iteration_bounds → correspondence_of_bounded_coordinates → (∀ a, arithmetic_polynomial_bound_3 a (power_growth_bound a)^[9 ^ 8]) → arithmetic_polynomial_condition_107

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
