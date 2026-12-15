import P.ExistsBoundedRadicalCertificate_M05566

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K
open Finset AckermannBounds_1 Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] {T : EvenAutomorphicFunctionConditions K}

class HasBoundedRelationComplexity {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) (s : Sc) {α : Type} [WeightedAutomorphyFactor K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining j
  h : expression_bound_condition T (s.arithmetic_function_family_of_intertwining j) S
class ProductCoordinateModel {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) (s : Sc) : Prop where
  h : power_series_evaluation_condition K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem automorphic_norm_condition.coordinate_row_pairing (h : automorphic_norm_condition T) {R : ℕ} (b : ContainsSpecialLinear_1 R) : ProductCoordinateModel T (coordinate_row_pairing b) := ⟨h⟩
theorem automorphic_norm_condition.product_coordinate_model_of_automorphic_norm (h : automorphic_norm_condition T) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R) : ProductCoordinateModel T (product_coordinate_model_of_automorphic_norm g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (eqv_mono e ((le_expanded_bound_of_level_le 8 _).trans (g.le R)))⟩
variable (T) in
class ZeroSeparation : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : ZeroSeparation period_point_functional := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : ZeroSeparation complex_series_value := ⟨fun _ _ => le_antisymm_iff⟩
instance : ZeroSeparation complex_automorphic_norm := ⟨fun _ _ => by simp [complex_automorphic_norm]⟩
theorem quotient_mem_of_not_exceptional (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : HasBoundedRelationComplexity T s S j] (l : j ≤ n := by first | decide | omega) : expression_bound_condition T (s.arithmetic_function_family_of_intertwining n) S :=
  expression_bound_condition_mono h.h (s.up l)
theorem exists_monic_division_degree_bound (s : Sc) (n : ℕ) {α : Type} [WeightedAutomorphyFactor ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : valuation_subring_family_condition (s.arithmetic_function_family_of_intertwining n) S := quotient_mem_of_not_exceptional s n l
namespace HasBoundedRelationComplexity
variable {S S' : T.W → α → Prop}
theorem up (h : HasBoundedRelationComplexity T s S i) (l : i ≤ j := by omega) : HasBoundedRelationComplexity T s S j := ⟨h.c.trans (s.up l), expression_bound_condition_mono h.h (s.up l)⟩
theorem reindex_bounded_family [ScaleDominates s (smooth_transition_chain_rule K α) i] {R : ℕ} (h : expression_bound_condition T R S) [ScaleDominates s R j] : HasBoundedRelationComplexity T s S (max i j) := ⟨o097893 s _ _, expression_bound_condition_mono h (o097893 s _ _)⟩
theorem symplectic_similitude_restriction (h : HasBoundedRelationComplexity T s S i) (e : ∀ w a, S' w a ↔ S w a) : HasBoundedRelationComplexity T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : HasBoundedRelationComplexity T s S i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (j : ℕ) [h' : MapComplexityBound K s f j] :
    HasBoundedRelationComplexity T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, expression_bound_condition_mono (expression_bound_comp h'.p.up.c h.up.c (exists_rescaled_parameter_bounds (s.definable_vector_combination _)) h'.p.up.h h.up.h) (s.optional_place_transition _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : HasBoundedRelationComplexity T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [MapComplexityBound K s f j] [MapComplexityBound K s g k] : HasBoundedRelationComplexity T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) h_integrable_30 {ι : Sort*} {S : T.W → α → ι → Prop} [ScaleDominates s (smooth_transition_chain_rule K α) i] [h : ∀ x, HasBoundedRelationComplexity T s (fun w a => S w a x) j] :
    HasBoundedRelationComplexity T s (fun w a => ∀ x, S w a x) (max i j) := ⟨o097893 s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) h_arg_6325 {ι : Sort*} {S : T.W → α → ι → Prop} [ScaleDominates s (smooth_transition_chain_rule K α) i] [h : ∀ x, HasBoundedRelationComplexity T s (fun w a => S w a x) j] :
    HasBoundedRelationComplexity T s (fun w a => Exists (S w a)) (max i j) := ⟨o097893 s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : ScaleDominates s (smooth_transition_chain_rule K α) i] : HasBoundedRelationComplexity T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : HasBoundedRelationComplexity T s S i] [h' : HasBoundedRelationComplexity T s S' j]
instance eve_100 : HasBoundedRelationComplexity T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance lattice_spanning_witness_of_partition : HasBoundedRelationComplexity T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance projective_point_condition_mono : HasBoundedRelationComplexity T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (is_symm_smul_single_zero e) u))⟩
instance iff : HasBoundedRelationComplexity T s (fun w a => S w a ↔ S' w a) (max i j) := (eve_100 (h := projective_point_condition_mono) (h' := projective_point_condition_mono)).up.symplectic_similitude_restriction fun _ _ => iff_def
omit h' in
instance (priority := 1100) prime_power_window_not : HasBoundedRelationComplexity T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (is_symm_smul_single_zero e) u)⟩
end
instance coefficient_property_of_finite_expansion {f : α → γ} {p : T.W → α → γ → Prop} [h : HasBoundedRelationComplexity T s (fun w a => p w a (f a)) i] : HasBoundedRelationComplexity T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : ProductCoordinateModel T s] {S : T.W → α → β → Prop} [h : HasBoundedRelationComplexity T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : HasBoundedRelationComplexity T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : smooth_transition_chain_rule K α + smooth_transition_chain_rule K β ≤ s.arithmetic_function_family_of_intertwining i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.definable_vector_combination i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.resolution_step_of_smooth i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : HasBoundedRelationComplexity T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (prime_power_window_not (h := ex (S := fun w a x => ¬S w a x) (h := prime_power_window_not))).symplectic_similitude_restriction fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] : HasBoundedRelationComplexity T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : ZeroSeparation T] {f g : α → β} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j] : HasBoundedRelationComplexity T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.c⟩
  (h_integrable_30 (h := fun x =>
    have : PadicComplexValuation K s (fun a => WeightedAutomorphyFactor.e (K := K) (f a) x - WeightedAutomorphyFactor.e (K := K) (g a) x) _ := .fg_adjoin_and_is_transcendence_basis (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    eve_100 (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.symplectic_similitude_restriction fun w _ =>
      (WeightedAutomorphyFactor.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [WeightedAutomorphyFactor ℝ α] {f g : α → ℝ} [h : PadicComplexValuation ℝ s f i] [PadicComplexValuation ℝ s g j]
instance le : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ≤ g a) (max i j) := rel (T := complex_series_value)
instance weight_lt_of_boundary_bound : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a < g a) (max j i) := (prime_power_window_not (h := le)).symplectic_similitude_restriction fun _ _ => lt_iff_not_ge
instance (priority := 1100) valuation_lifting_of_independent_triple : HasBoundedRelationComplexity complex_series_value s (fun _ a => |f a| ≤ g a) (max i j + 1) := eve_100.up.symplectic_similitude_restriction fun _ _ => abs_le
instance (priority := 1100) isi_100 {f : α → ℂ} [h : PadicComplexValuation ℝ s f i] : HasBoundedRelationComplexity complex_series_value s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.c⟩
  (inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.symplectic_similitude_restriction fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance deriv_eval_eq_sum_linear_coeff_mul_deriv [ProductCoordinateModel complex_series_value s] {σ : Type} [Fintype σ] [ScaleDominates s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : PadicComplexValuation ℝ s f i] :
    HasBoundedRelationComplexity complex_series_value s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.symplectic_similitude_restriction fun _ _ => posDef_iff_dotProduct_mulVec
omit h [PadicComplexValuation ℝ s g j]
theorem siegel_lattice_integrality [WeightedAutomorphyFactor ℂ α] [CompatibleRealComplexCoordinates α] {S : α → Prop} (h : HasBoundedRelationComplexity period_point_functional s (fun _ => S) i) [ScaleDominates s (smooth_transition_chain_rule ℝ α) j] : HasBoundedRelationComplexity complex_series_value s (fun _ => S) (max i j + 1) :=
  ⟨o097893 s _ _, expression_bound_condition_mono (pointed_differential_algebra_of_automorphy (s.definable_vector_combination _) h.up.c (o097893 s _ _) h.up.h) (s.optional_place_transition _ 48)⟩
end
variable {α : Type} [WeightedAutomorphyFactor ℂ α] {f g : α → ℂ}
theorem commuting_span_involution_bound {S : α → Prop} (h : HasBoundedRelationComplexity period_point_functional s (fun _ => S) i) : HasBoundedRelationComplexity complex_automorphic_norm s (fun _ => S) (i + 1) :=
  ⟨h.up.c, expression_bound_condition_mono (valuation_condition_of_automorphy (s.definable_vector_combination _) h.c h.h) (s.optional_place_transition _ 12)⟩
variable [h : PadicComplexValuation ℂ s f i]
section
variable [PadicComplexValuation ℂ s g j]
instance valuation_aeval_le_pow : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := complex_automorphic_norm)
instance comap_valuation_lt_one_iff : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (prime_power_window_not (h := valuation_aeval_le_pow)).symplectic_similitude_restriction fun _ _ => lt_iff_not_ge
instance valuation_eq_complexity : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (eve_100 (h := valuation_aeval_le_pow) (h' := valuation_aeval_le_pow)).up.symplectic_similitude_restriction fun _ _ => le_antisymm_iff
end
include h in
theorem tendsto_of_flat_valuation_transfer : PadicComplexValuation ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : ScaleDominates s (smooth_transition_chain_rule ℂ α) i := ⟨h.c⟩; .const
instance bounded_complexity_valuation_le_one : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := tendsto_of_flat_valuation_transfer (h := h); (valuation_aeval_le_pow (f := f) (g := fun _ => 1)).up.symplectic_similitude_restriction fun _ _ => by rw [map_one]
instance bounded_complexity_valuation_lt_one : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := tendsto_of_flat_valuation_transfer (h := h); (comap_valuation_lt_one_iff (f := f) (g := fun _ => 1)).up.symplectic_similitude_restriction fun _ _ => by rw [map_one]
instance bounded_complexity_valuation_eq_one : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := tendsto_of_flat_valuation_transfer (h := h); (valuation_eq_complexity (f := f) (g := fun _ => 1)).up.symplectic_similitude_restriction fun _ _ => by rw [map_one]
instance pow_mul_mem_of_span_mul_le : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => f a ∈ O.1) (i + 1) := bounded_complexity_valuation_le_one.symplectic_similitude_restriction fun O _ => (O.1.valuation_le_one_iff _).symm
end HasBoundedRelationComplexity
theorem bounded_doubled_coordinates (c : smooth_transition_chain_rule K (α × Unit) ≤ s.arithmetic_function_family_of_intertwining j) : MapComplexityBound K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (generated_degree_bound_id (exists_rescaled_parameter_bounds (s.definable_vector_combination j))) (·.elim)⟩
theorem determinant_equations_of_special_linear (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : MapComplexityBound K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    GeneratedDegreeBound K (s.arithmetic_function_family_of_intertwining n) f := (h.p.comp α _ _ (h' := bounded_doubled_coordinates h.p.c)).up.h
theorem unary_relation_complexity_bound (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : HasBoundedRelationComplexity T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : expression_bound_condition T (s.arithmetic_function_family_of_intertwining n) S := (h.comp α _ _ (h' := bounded_doubled_coordinates h.c)).up.h
theorem automorphic_relation_bound (s : Sc) (n : ℕ) {α : Type} [WeightedAutomorphyFactor ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [HasBoundedRelationComplexity complex_automorphic_norm s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : valuation_subring_family_condition (s.arithmetic_function_family_of_intertwining n) S := unary_relation_complexity_bound s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : ContainsSpecialLinear_1 R) (l : n ≤ R)
example (finite_closure_of_mul_sub_mul : finite_valuation_hypothesis) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    valuation_subring_family_condition (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨l⟩
  have : ∀ i j k, ScaleDominates (coordinate_row_pairing b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact exists_monic_division_degree_bound (coordinate_row_pairing b) 30
example (finite_closure_of_mul_sub_mul : complex_series_automorphic_norm_condition) (S : (Fin n → ℂ) → Prop) (h : bounded_automorphy_condition R S) : PointedDifferentialAlgebra (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing b
  have : ScaleDominates (coordinate_row_pairing b) n 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h).siegel_lattice_integrality.comp
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing b) 30
example [ScaleDominates s n 0] [ProductCoordinateModel complex_series_value s] (M : Matrix (Fin n) (Fin n) ℝ) [BoundedProjectionData ℝ s M 1] :
    PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := unary_relation_complexity_bound s 30
end

end PolynomialMethods.K
