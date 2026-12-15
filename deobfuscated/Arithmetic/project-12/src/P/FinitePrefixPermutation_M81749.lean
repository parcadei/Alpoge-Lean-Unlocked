import P.NumberFieldCoordinateConditions_M36523

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def derivation_pair_entry (D : Derivation K F F) (b : Fin 4 → F) (com_109 : K) (i j : Fin 4) : F :=
  exi_101 D b j i / (b i * b j * algebraMap K F com_109)

def local_tuple_condition (D : Derivation K F F) (b : Fin 4 → F) (com_109 c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (derivation_pair_entry D b com_109 i j - algebraMap K F c) < 1

def quadratic_complex_condition {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def h_arg_14255.valuation_norm_condition_5 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => ExtValProp.valuation_monomial_lt_comparison D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → RegularDerivation D → IsCurveFunctionField K F → ExtValProp.Com_101 D a → ExtValProp.quartic_coordinate_condition K a →
  ExtValProp.exists_valuation_adapted_coordinates D a ⊆ B → Core C → (∀ x, LocalBasisConditions K (C.S x).wei_121) → ExtValProp.Bou_100 → ExtValProp.Choice → ExtValProp.pol_101 →
  (∀ x, ExtValProp.Flat (C.S x) (ExtValProp.pro_100 (algebraMap K F ζ) i a) X ∧
    ExtValProp.analytic_local_section_condition_1 (C.S x) (ExtValProp.pro_100 (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).wei_121 2 * L ^ 2 ≤ X) →
  uniform_number_field_property_2 K fun j => ExtValProp.pro_100 (algebraMap K F ζ) i a j / ExtValProp.pro_100 (algebraMap K F ζ) i a 3

def h_arg_14255.FinitePrefixPermutation : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def h_arg_14255.binary_form_condition_1 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (com_109 c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → quadratic_complex_condition C → (∀ x, LocalBasisConditions K (C.S x).wei_121) →
  (∀ δ i j, derivation_pair_entry D b com_109 i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  local_tuple_condition D b com_109 c ((C.S e.1).w e.2) → local_tuple_condition D b com_109 c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def h_arg_14255.polynomial_extension_condition_16 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (com_109 : K) (exists_rational_intertwiner_of_weight_vanishing extension_field : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → quadratic_complex_condition C → (∀ x, LocalBasisConditions K (C.S x).wei_121) →
  (∀ δ i j, la D a i j / algebraMap K F com_109 ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ ≤ 1) → (∀ i, ‖extension_field i‖ ≤ 1) → exists_rational_intertwiner_of_weight_vanishing 3 = 0 → extension_field 3 = 0 → exists_rational_intertwiner_of_weight_vanishing 0 = exists_rational_intertwiner_of_weight_vanishing 1 + exists_rational_intertwiner_of_weight_vanishing 2 → extension_field 0 = extension_field 1 + extension_field 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    n746359 ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing ((C.S e.1).w e.2) → derivation_quadruple_valuation_condition D a com_109 extension_field ((C.S e'.1).w e'.2) → ∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i - extension_field i‖ < 1

end w_arith.ValueGroupArithmetic
