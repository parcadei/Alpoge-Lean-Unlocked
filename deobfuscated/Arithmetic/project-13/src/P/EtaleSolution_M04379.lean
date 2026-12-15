import P.AnalyticLocalSection_M53365
import P.BihomogeneousComplexityBounds_M40798
import P.ExistsConjugateCompanionOfTraceZero_M57360
import P.CutOutInWeight_M90938
import P.RelativeAt_M29007

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.local_taylor_congruence (DifferentialGenericPoint)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open AbcStatement_1 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def finite_place_vector_condition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def matrix_coordinate_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, finite_place_vector_condition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height_1 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PointedFieldExtension σ r) (c : 𝓛.γ → F)

def augmented_coordinate_pair_condition (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, eval_nested_mv_polynomial c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtaleSolution (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, eval_nested_mv_polynomial c x (𝓛.ρ i) = 0
  jacobian_ne_zero : aeval x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, augmented_coordinate_pair_condition 𝓛 c x (V i)
  exists_log_in_span : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  sequence_conditions : ∀ k, augmented_coordinate_pair_condition 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_nested_mv_polynomial c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def Med_100 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def RelatedMatrixImages {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, augmented_coordinate_pair_condition 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ lie_hom_of_commutator m ≤ Λ ∧ (∀ w : FinitePlace F, Med_100 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, Med_100 x A ν fun t => w t ≤ Real.exp Λ

def matrix_vector_height_condition (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) ∧
        RelatedMatrixImages 𝓛 c x A ν Λ

def indexed_data_of_matrices {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : IndexedCoordinateData ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def exists_factor_cyclic_quotient (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def polynomial_height_condition_37 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : PointedFieldExtension σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → EtaleSolution 𝓛 c x V A → RelatedMatrixImages 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (logarithmic_field_height F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      matrix_coordinate_bound x V (J / k) →
  let z := indexed_data_of_matrices ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinite_place_bounds_1 : InfinitePlace F → AnalyticLocalSection σ s 𝓛.s r)
      (κ₁ : FinitePlace F → AnalyticLocalSection σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinite_place_bounds_1 ∪ Set.range κ₁, κ.Regular_1 z W) ∧
    (∀ (w : InfinitePlace F) i, w (exists_factor_cyclic_quotient u (infinite_place_bounds_1 w).real ((infinite_place_bounds_1 w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (exists_factor_cyclic_quotient u (κ₁ w).real ((κ₁ w).eval2_pderiv_sum_smul_map z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ place_selection_height (fun κ : AnalyticLocalSection σ s 𝓛.s r => exists_factor_cyclic_quotient u κ.real (κ.local_exponent_sum_sub_correction z D W l')) infinite_place_bounds_1 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def local_section_absolute_value_growth_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : PointedFieldExtension σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.Pol_100 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      EtaleSolution 𝓛 c₀ x V A →
  RelatedMatrixImages 𝓛 c₀ x A ν Λ → (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) →
  (bounded_field_coordinates (G g) (G g * (height_1 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ProjectiveImageCriterion γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), theta_value_entry_nonvanishing (G g) 𝓜 I ∧
        𝒩.classes.Pol_100 (G g) ∧
    graded_configuration_bound I c ∧ (∀ k, ht (c k) ≤ G g * (height_1 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), graded_configuration_bound I c'' →
        DifferentialGenericPoint 𝓜 c'' T Θ v' →
      𝒩.EncodingSizeBounds 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    DifferentialGenericPoint 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (height_1 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = indexed_data_of_matrices ε x V A ν ∧
    ∀ κ : AnalyticLocalSection σ s 𝓛.s r, κ.Regular_1 (indexed_data_of_matrices ε x V A ν) W → κ ∈ Set.range 𝒩.exists_chart_for_parameter_fiber

def arithmetic_polynomial_bound_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Pol_100 g → EtaleSolution 𝓛 c x V A →
      matrix_vector_height_condition 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height_1 c + Λ + number_field_bound (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      matrix_coordinate_bound x V (J / k) →
    bounded_field_coordinates (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def arithmetic_polynomial_condition_107 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.Pol_100 (2 ^ 2 ^ L) →
  EtaleSolution 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ polynomial_degree_bound_3 K k L : ℕ) *
      (height_1 c + number_field_bound (2 ^ 2 ^ polynomial_degree_bound_3 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → matrix_coordinate_bound x V (J / k) →
      bounded_field_coordinates (2 ^ 2 ^ polynomial_degree_bound_3 K k L) (J / (Q + 1)) (x ∘ .inl)

def etale_solution_polynomial_height_condition : Prop := placewise_absolute_value_bound → intermediate_field_bound_8 → polynomial_height_condition_37
def siegel_generator_step_growth_transfer : Prop := bombieri_lang_height_conjecture_1 → siegel_generator_iteration_bounds → ∀ a G G', CoprimeSumHypotheses.SiegelGeneratorStep a G G' → arithmetic_polynomial_condition_14 a G →
    local_section_absolute_value_growth_condition a G'
def etale_solution_uniform_height_condition : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → polynomial_height_condition_37 → arithmetic_degree_of_encoding_bounds → ∀ a G G',
    CoprimeSumHypotheses.SiegelGeneratorStep a G G' →
  local_section_absolute_value_growth_condition a G → number_field_polynomial_size_condition_2 a G → arithmetic_polynomial_bound_3 a G'
def trace_bound_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → (∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8)) → arithmetic_polynomial_condition_107

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def projective_coefficient_polynomial (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def exists_large_parameter_threshold (x₀ : F) : ℝ := ht x₀ - logarithmicRadical_1 x₀ - log_discriminant F

variable {k} {d : ℕ}

def finsum_over_fiber_eq_base_add_ite (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((polynomial_of_tuple (projective_coefficient_polynomial k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (polynomial_of_tuple (projective_coefficient_polynomial k d x₀))))

def matrix_orbit_condition (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ tuple_to_list γ, PowerSeries.coeff 0 f = 0 → f = 0

def extended_substitution (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def rational_direction_condition {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def height_one_prime_extension_condition (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def bounded_directional_polynomial_tests : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_cutoff d ∧
  (∀ i, V.EffectiveForm_1.Bounded_1 (degree_cutoff d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → rational_direction_condition ξ (projective_coefficient_polynomial k d x₀) v →
    matrix_coordinate_bound (fun i : {i // MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (projective_coefficient_polynomial k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * exists_large_parameter_threshold x₀ - degree_cutoff d)

def witt_coordinate_rational_approximation : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ recursive_coefficients n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (witt_coordinate s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (witt_coordinate x - ρ * e) < 1

def archimedean_absolute_value_bound : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → matrix_orbit_condition (projective_coefficient_polynomial k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    polynomial_of_tuple (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (finsum_over_fiber_eq_base_add_ite x₀ u)

def place_norm_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  matrix_orbit_condition (projective_coefficient_polynomial k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f)) ≤ 1) →
    w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (finsum_over_fiber_eq_base_add_ite x₀ u) < 1

def fiber_sum_number_field_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det

def fiber_sum_absolute_value_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def ramification_log_norm_sum_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), height_one_prime_extension_condition P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * log_discriminant F

def log_min_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def finsum_over_fiber_local_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (local_log_height : FinitePlace F → ℝ),
      (∀ P ∉ s, local_log_height P = 0) ∧
    ∑ P ∈ s, local_log_height P ≤ finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), height_one_prime_extension_condition P w →
      (∀ t : k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
        w (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) ≤ 1) →
      P (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ Real.exp (local_log_height P) * min (P x₀) (P (1 - x₀))

def fiber_sum_absolute_value_comparison : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ∧
      ∀ b, V b l / x l = extended_substitution (projective_coefficient_polynomial k d x₀) (v b) f) →
  matrix_coordinate_bound x V (s * exists_large_parameter_threshold x₀ - degree_cutoff d)

def witt_approximation_of_absolute_value_bounds : Prop := absolute_value_polynomial_condition_1 → absolute_value_polynomial_bound_3 → coefficient_absolute_value_bound → witt_coordinate_rational_approximation
def arithmetic_absolute_value_bound : Prop := companion_polynomial_absolute_value_bound → absolute_value_polynomial_bound_3 → archimedean_absolute_value_bound
def place_norm_bound_of_auxiliary_conditions : Prop := companion_polynomial_absolute_value_bound → archimedean_absolute_value_bound → absolute_polynomial_bound_2 → absolute_evaluation_condition →
    witt_coordinate_rational_approximation → place_norm_bound
def fiber_absolute_height_condition : Prop := archimedean_absolute_value_bound → fiber_sum_number_field_height_bound
def absolute_value_field_condition : Prop := place_norm_bound → ramification_log_norm_sum_bound → finsum_over_fiber_local_height_bound
def fiber_sum_absolute_value_condition_1 : Prop := place_norm_bound → fiber_sum_number_field_height_bound → fiber_sum_absolute_value_condition → log_min_height_bound → finsum_over_fiber_local_height_bound → fiber_sum_absolute_value_comparison
def place_absolute_value_condition : Prop := companion_polynomial_absolute_value_bound → fiber_sum_absolute_value_comparison → bounded_directional_polynomial_tests

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht tower_1)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def coordinate_polynomial_relations : Prop := polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def coordinate_frame_condition (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def uniform_polynomial_condition : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  coordinate_polynomial_relations 𝓛 c a → ∃ v, coordinate_frame_condition 𝓛 c a v

def has_integral_solution : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  polynomial_coordinate_family_condition T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def effective_faltings_coset_bound_candidate : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a → bounded_field_coordinates g h (a ∘ 𝓛.e) →
      ∃ (h_loc_4366 : PointedFieldExtension (Fin d) 0) (c' : h_loc_4366.γ → k),
    h_loc_4366.Pol_100 ((g + 2) ^ (d + 3)) ∧ coordinate_polynomial_relations h_loc_4366 c' a ∧ h_loc_4366.s + 1 = 𝓛.s ∧ height_1 c' ≤
        height_1 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def uniform_estimate : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height_1 c

def field_bound_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a →
  coordinate_frame_condition 𝓛 c a v → (∀ i, Bounded_1 g (ξ i)) → bounded_field_coordinates (G g) (G g * height_1 c) (a ∘ 𝓛.e) ∨
      rational_direction_condition ξ a v

def bounded_polynomial_coordinates_and_derivatives : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.Pol_100 g →
  coordinate_polynomial_relations 𝓛 c a → coordinate_frame_condition 𝓛 c a v → (∀ i, Bounded_1 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_loc_4366 : PointedFieldExtension (Fin 𝓛.s) r) (c' : h_loc_4366.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_loc_4366.s = 𝓛.s ∧
        h_loc_4366.Pol_100 (2 * g + 1) ∧
    height_1 c' = height_1 c ∧ EtaleSolution h_loc_4366 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded_1 e P ∧ x l = aeval a P

def generator_and_evaluation_height_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (projective_coefficient_polynomial k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded_1 e P → ht (aeval (projective_coefficient_polynomial k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def s_integer_polynomial_condition : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → matrix_coordinate_bound (x ∘ f) (V.submatrix id f) g →
      matrix_coordinate_bound x V g'

def number_field_absolute_value_bound_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) →
  coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L : ℕ) * (height_1 c + number_field_bound (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) k) ≤ ht x₀ →
  bounded_field_coordinates (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) (ht x₀ / (Q + 1)) (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e)

def exists_s_integer_to_valuation_subring (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ adjusted_degree_complexity_bound d n L + 1) ^ d * exists_s_integer_to_valuation_subring d n s
                  (adjusted_degree_complexity_bound d n L + d + 3) + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L

def polynomial_degree_bound_two_params (d n : ℕ) : ℕ := 2 * exists_s_integer_to_valuation_subring d n d (d + n + 2)
def polynomial_size_bound_of_degree_and_dimension (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[d] (d + n + 2)

def effective_coset_condition_4 : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → effective_faltings_coset_bound_candidate
def factorial_growth_transfer : Prop := ∀ b G G', CoprimeSumHypotheses.SiegelGeneratorStep b G G' → Lang_1.specialized_root_height_bound G → valuation_extension_polynomial_estimate b G →
    uniform_estimate b G'
def arithmetic_polynomial_bound_24 : Prop := has_integral_solution → ∀ b G G', CoprimeSumHypotheses.SiegelGeneratorStep b G G' → quot_of_size_height_bound G →
    valuation_extension_polynomial_estimate b G →
  field_bound_condition b G'
def relative_abc_fixed_degree_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → uniform_polynomial_condition →
    (∀ d, field_bound_condition d (hom_congruence_of_trace_nondegenerate d 3)) → bounded_polynomial_coordinates_and_derivatives →
  generator_and_evaluation_height_bounds → s_integer_polynomial_condition → bounded_directional_polynomial_tests → arithmetic_polynomial_condition_107 → number_field_absolute_value_bound_2
def number_field_height_bound_condition : Prop := number_field_extension_condition_5 → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) →
    generator_and_evaluation_height_bounds → number_field_absolute_value_bound_2 →
  ∀ d n : ℕ, RelativeAt_1 d n (polynomial_degree_bound_two_params d n) (polynomial_size_bound_of_degree_and_dimension d n)
def tower_bounds_for_polynomial_degree_and_size : Prop := siegel_generator_iteration_bounds → ∀ d n : ℕ,
  polynomial_degree_bound_two_params d n ≤ tower_1 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  polynomial_size_bound_of_degree_and_dimension d n ≤ tower_1 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end w_arith.RelativeForm_1

end
