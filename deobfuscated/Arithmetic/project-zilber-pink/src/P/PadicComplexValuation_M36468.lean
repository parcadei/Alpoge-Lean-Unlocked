module

public import P.FiniteEvaluationBound_M75134
public import P.GenericPointDegreeComparison_M58773
public import P.ExistsFiniteEncoding_M22174

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure FiniteAdditiveEncoding where
  (T' l T H π b ThetaAdditionLaw ArithmeticProjectorData skew_adjoint_of_hermitian_contraction k₀ : ℕ)
  ε : modular_matrix_space T' × modular_matrix_space (l + 1) ≃+ modular_matrix_space T
  (complex_parameter_condition_1 iterated_ratio_closure EvenHeightInequalities : Type)
  [ist_101 : Fintype complex_parameter_condition_1] [ite_101 : Fintype iterated_ratio_closure] [ite_102 : Fintype EvenHeightInequalities]
  ψ : (modular_matrix_space T × Fin (H + 1) × Fin π → Fin b → F) → modular_matrix_space T × Fin (H + 1) × Fin π →
    modular_matrix_space T × (Fin (H + 1) × Fin π ⊕ Fin ThetaAdditionLaw)
  cn : Fin (H + 1) × Fin π ⊕ Fin ArithmeticProjectorData × Bool ⊕ Fin skew_adjoint_of_hermitian_contraction ↪ modular_matrix_space T
attribute [instance] FiniteAdditiveEncoding.ist_101 FiniteAdditiveEncoding.ite_101 FiniteAdditiveEncoding.ite_102

namespace FiniteAdditiveEncoding
variable (𝓛 : FiniteAdditiveEncoding)
abbrev integer_index := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev NormalizedWeightCoordinates := modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction)
abbrev fin_200 := modular_matrix_space 𝓛.T × Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1
abbrev PrimeAdicLiftingHypotheses := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev finite_family_3 := Fin 𝓛.ThetaAdditionLaw ⊕ Fin 𝓛.ArithmeticProjectorData ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction
abbrev complex_scalar_tuple_condition := 𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities ⊕ Fin 𝓛.π ⊕ Fin 𝓛.ThetaAdditionLaw ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction
abbrev has_scaled_derivative_denominators := 𝓛.complex_parameter_condition_1 × 𝓛.iterated_ratio_closure ⊕ 𝓛.complex_scalar_tuple_condition × (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses)
abbrev IterateGrowthBounds := 𝓛.has_scaled_derivative_denominators ⊕ 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × modular_matrix_space 𝓛.l
abbrev AuxiliaryHypotheses := Fin 𝓛.H × Fin 𝓛.π × modular_matrix_space 𝓛.l
abbrev Adj_101 := modular_matrix_space 𝓛.T → 𝓛.integer_index × modular_matrix_space 𝓛.l → F
abbrev finite_family_index_2 := modular_matrix_space 𝓛.T → Fin 𝓛.π × modular_matrix_space 𝓛.l → F
abbrev ConvexEquivariantParametrization := modular_matrix_space 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.finite_family_3 × modular_matrix_space (𝓛.l + 1) → F
abbrev PadicComplexValuation := modular_matrix_space (𝓛.l + 1) × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction)
abbrev differential_family_bound := 𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × modular_matrix_space (𝓛.l + 1)

def orbit_approximation_equiv_prod (c : Fin (𝓛.H + 1)) : 𝓛.Adj_101 ≃ 𝓛.finite_family_index_2 × (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def exists_bounded_projection_code (n : 𝓛.NormalizedWeightCoordinates) : 𝓛.PrimeAdicLiftingHypotheses → F := Sum.elim n.1 (𝓛.cn n.2)
def indexed_lattice_pair (x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) (o : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction)) : BoundedLatticePairs (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def mat_110 (s : F) (x : modular_matrix_space 𝓛.T → 𝓛.PadicComplexValuation → F) : 𝓛.Adj_101 := fun g p => 𝓛.indexed_lattice_pair x (g, .inl p.1) (Fin.cons s p.2)
def LaurentSeriesSpecialization : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, integral_field_realization_norm_of_coords (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → integral_field_realization_norm_of_coords (k o) = p.1
def finite_family_bound_1 (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (modular_matrix_space 𝓛.T → 𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × Kv → F) → DifferentialHeightData,
    @has_prescribed_valuation_exponents Val.aeval_zero_of_universal_vanishing _ _ (c * card 𝓛.integer_index * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : modular_matrix_space 𝓛.T × 𝓛.integer_index, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def modular_coordinate_value (x : 𝓛.IterateGrowthBounds → F) (sl : (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) (i : 𝓛.complex_scalar_tuple_condition) (j : modular_matrix_space (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def one_le_valuation_of_integral_ratios (Φ : (modular_matrix_space 𝓛.T → 𝓛.complex_parameter_condition_1 × 𝓛.differential_family_bound → F) → DifferentialHeightData) (x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) : DifferentialHeightData :=
  ∑ sl : modular_matrix_space 𝓛.T → (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F,
    algebraic_independent_of_adjoin_eq_top (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (indexed_differential_height_data (fun g (p : 𝓛.complex_scalar_tuple_condition × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ modular_matrix_space (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.modular_coordinate_value (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end FiniteAdditiveEncoding

def indexed_height_data {T : ℕ} {J differential_family_bound : Type} [Fintype J] (E : (differential_family_bound → F) → DifferentialHeightData) (x : modular_matrix_space T → J × differential_family_bound → F) : DifferentialHeightData :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure SplitIndexSystem (𝓛 : FiniteAdditiveEncoding) where
  separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F
  src : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option 𝓛.NormalizedWeightCoordinates

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} (p : SplitIndexSystem 𝓛)
def selected_weight_index (n : 𝓛.NormalizedWeightCoordinates) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def addition_formula_derivatives (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) : Fin 𝓛.b → F := valuation_nat_cast_eq_one_of_ne_zero 𝓛.b ((p.selected_weight_index (o.1, .inl o.2)).elim 0 Fin.val)
def AffineRelationSystem : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.selected_weight_index (g, .inl q) ≠ none) ∧ (∀ g a, p.selected_weight_index (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.selected_weight_index (g, .inr (.inl (r, false))) = none ↔ p.selected_weight_index (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | p.selected_weight_index (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.differential_family_bound → F) → DifferentialHeightData) (w : modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) → BoundedLatticePairs (𝓛.l + 1)) : DifferentialHeightData :=
  ∑ y : modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData → BoundedLatticePairs (𝓛.l + 1),
    algebraic_independent_of_adjoin_eq_top (∀ t, p.selected_weight_index (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.separating_coordinates_smul j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def eval_tagged_role (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) : 𝓛.complex_scalar_tuple_condition → Option 𝓛.NormalizedWeightCoordinates :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inr r) ∧ p.selected_weight_index (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.selected_weight_index (g, .inr u) = some c then some (g, .inr u) else none))
def derivation_relation_of_vanishing (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) : 𝓛.has_scaled_derivative_denominators → F :=
  Sum.elim (fun k => p.separating_coordinates_smul (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => algebraic_independent_of_adjoin_eq_top (p.eval_tagged_role c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.eval_tagged_role c g k.1).elim 0 𝓛.exists_bounded_projection_code)
def orbit_height_data (s : F) (γ : 𝓛.ConvexEquivariantParametrization) (x sg : 𝓛.Adj_101) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ g j, (∀ q, sg g (q, j) = exists_full_root_presentation (fun _ => 1) (𝓛.ψ p.addition_formula_derivatives) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = exists_full_root_presentation (fun _ => 1) (𝓛.ψ p.addition_formula_derivatives) (fun o => x o.1 (o.2, j)) (g, .inr r))
def differential_height_data_of_convex_param (γ : 𝓛.ConvexEquivariantParametrization) (w : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction → BoundedLatticePairs (𝓛.l + 1)) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ g j, (∀ r, p.selected_weight_index (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def commuting_span_involution_bound (c : Fin (𝓛.H + 1)) (z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) (g : modular_matrix_space 𝓛.T) : 𝓛.IterateGrowthBounds → F :=
  Sum.elim (p.derivation_relation_of_vanishing c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def modular_coefficient (g : modular_matrix_space 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
    (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.separating_coordinates_smul (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.exists_bounded_projection_code n))
    fun k => (p.selected_weight_index (g, k.1)).elim 0 fun c => k.2.elim 1 (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c)
end SplitIndexSystem

structure AdmissibleIndexSplitting (𝓛 : FiniteAdditiveEncoding) (x : ℕ) where
  good : (modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  exists_bounded_multiplicities : (modular_matrix_space 𝓛.T → Fin 𝓛.k₀ → F) → SplitIndexSystem 𝓛
  ok : ∀ κ, good κ → (exists_bounded_multiplicities κ).AffineRelationSystem
  fn : Mie_100 (x * 2 ^ 𝓛.T) fun (κ : modular_matrix_space 𝓛.T × Fin 𝓛.k₀ → F) (y : modular_matrix_space 𝓛.T × Option _) =>
    algebraic_independent_of_adjoin_eq_top (good fun g k => κ (g, k)) * y.2.elim 1 ((exists_bounded_multiplicities fun g k => κ (g, k)).modular_coefficient y.1)

def AdmissibleIndexSplitting.gram_form_eq_quadratic_of_sum {𝓛 : FiniteAdditiveEncoding} {x : ℕ} (P : AdmissibleIndexSplitting 𝓛 x) (w : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction → BoundedLatticePairs (𝓛.l + 1))
    (ind_102 : Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData)
    (xl real_coordinates : 𝓛.Adj_101) : DifferentialHeightData :=
  exists_branched_fibers_and_pullback 𝓛.orbit_approximation_equiv_prod (fun (γ : 𝓛.ConvexEquivariantParametrization) x s => algebraic_independent_of_adjoin_eq_top (P.good fun g k => γ g (.inl k)) *
      ((P.exists_bounded_multiplicities fun g k => γ g (.inl k)).differential_height_data_of_convex_param γ w * (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 0 γ x s))
    (fun γ x s => (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 1 γ x s)
    (fun c z => ind_102 c ((P.exists_bounded_multiplicities fun g k => z.1 g (.inl k)).commuting_span_involution_bound c z)) xl real_coordinates

end
end Ari_102.PolynomialEliminationData
