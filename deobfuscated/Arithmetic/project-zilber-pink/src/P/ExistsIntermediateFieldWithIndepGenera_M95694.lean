import P.ExistsMonicDivisionDegreeBound_M25418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] [WeightedAutomorphyFactor K δ] [WeightedAutomorphyFactor K E] {T : EvenAutomorphicFunctionConditions K}

class Mie_100 {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) (s : Sc) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : HasBoundedRelationComplexity T s (fun _ (p : α × β) => p.2 = f p.1) j
class section_coordinate_condition {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) (s : Sc) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : Mie_100 T s f j
class DefinableFormula {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) (s : Sc) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : Mie_100 T s f j
theorem ScaleDominates.matrix_evaluations_eq_on_domain (c : smooth_transition_chain_rule K (α × β) ≤ s.arithmetic_function_family_of_intertwining i) : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem ScaleDominates.r (c : smooth_transition_chain_rule K (α × β) ≤ s.arithmetic_function_family_of_intertwining i) : ScaleDominates s (smooth_transition_chain_rule K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance section_coordinate_condition.reindex_bounded_family {f : α → β} [h : Mie_100 T s f i] : section_coordinate_condition T s f i := ⟨h⟩
instance (priority := 20) section_coordinate_condition.wei_100 [Fintype σ] {f : α → σ → β} [ScaleDominates s (smooth_transition_chain_rule K (α × (σ → β))) i] [h : ∀ x, section_coordinate_condition T s (fun a => f a x) j] :
    section_coordinate_condition T s f (max i j + 1) :=
  ⟨⟨(HasBoundedRelationComplexity.h_integrable_30 (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.symplectic_similitude_restriction fun _ _ => funext_iff⟩⟩
namespace Mie_100
variable {f : α → β}
theorem up (h : Mie_100 T s f i) (l : i ≤ j := by omega) : Mie_100 T s f j := ⟨h.g.up l⟩
theorem symplectic_similitude_restriction {g : α → β} (h : Mie_100 T s f i) (e : ∀ a, g a = f a) : Mie_100 T s g i := funext e ▸ h
instance (priority := 2000) exists_coordinate_slice_degree_lt_three [ZeroSeparation T] [h : MapComplexityBound K s f i] [ScaleDominates s (smooth_transition_chain_rule K β) j] : Mie_100 T s f (max i j + 4) :=
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨HasBoundedRelationComplexity.eq.up⟩
variable [ProductCoordinateModel T s]
theorem transfer_definable_iff_from_distinguished_model (h : Mie_100 T s f i) {S : T.W → α → β → Prop} (h' : HasBoundedRelationComplexity T s (fun w (p : α × β) => S w p.1 p.2) j) :
    HasBoundedRelationComplexity T s (fun w a => S w a (f a)) (max i j + 1) :=
  (HasBoundedRelationComplexity.ex (S := fun w a b => b = f a ∧ S w a b) (h := .eve_100 (h := h.g) (h' := h'))).symplectic_similitude_restriction fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : Mie_100 T s g i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (j : ℕ) [h' : section_coordinate_condition T s f j] :
    Mie_100 T s (fun a => g (f a)) (max i j + 4) :=
  have := ScaleDominates.matrix_evaluations_eq_on_domain h'.p.g.c; have := ScaleDominates.matrix_evaluations_eq_on_domain h.g.c; have := ScaleDominates.r h.g.c
  ⟨(transfer_definable_iff_from_distinguished_model (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [ProductCoordinateModel T s] in
theorem mk' {g : α → γ} (h : Mie_100 T s f i) (h' : Mie_100 T s g j) : Mie_100 T s (fun a => (f a, g a)) (max i j + 3) :=
  have := ScaleDominates.matrix_evaluations_eq_on_domain h.g.c; have := ScaleDominates.r h.g.c; have := ScaleDominates.r h'.g.c
  ⟨(HasBoundedRelationComplexity.eve_100 (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.symplectic_similitude_restriction fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : Mie_100 T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : section_coordinate_condition T s f j] [v : section_coordinate_condition T s f' k] : Mie_100 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) log_deriv_sum_eq_zero_of_prod_eq_one {g : β → γ → δ} {f' : α → γ} [h : DefinableFormula T s (fun p : β × γ => g p.1 p.2) i] [section_coordinate_condition T s f j] [section_coordinate_condition T s f' k] :
    Mie_100 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) bounded_doubled_coordinates {g : β → γ} [h : DefinableFormula T s g i] [section_coordinate_condition T s f j] : Mie_100 T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) uniform_points_of_dehomogenization_2 {ι : Type} {g : β → ι → γ} {c : ι} [h : DefinableFormula T s (fun b => g b c) i] [section_coordinate_condition T s f j] :
    Mie_100 T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) cont_diff_at_complex_linear_apply [Fintype σ] {f : α → σ → β} {x : σ} [h : DefinableFormula T s (fun b : σ → β => b x) i] [Mie_100 T s f j] :
    Mie_100 T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : DefinableFormula T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [Mie_100 T s f j] : Mie_100 T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end Mie_100
namespace HasBoundedRelationComplexity
variable [ProductCoordinateModel T s]
theorem eval_two_relation_of_algebraic_coefficients {S : T.W → β → Prop} (h : HasBoundedRelationComplexity T s S i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (j : ℕ) [h' : section_coordinate_condition T s f j] :
    HasBoundedRelationComplexity T s (fun w a => S w (f a)) (max i j + 2) :=
  have : ScaleDominates s (smooth_transition_chain_rule K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.transfer_definable_iff_from_distinguished_model (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem relation_complexity_comp {S : T.W → β → γ → Prop} (h : HasBoundedRelationComplexity T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : section_coordinate_condition T s f j] [v : section_coordinate_condition T s g k] : HasBoundedRelationComplexity T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.eval_two_relation_of_algebraic_coefficients α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) definable_formula_eq {f g : α → β} [h : section_coordinate_condition T s f i] [h' : section_coordinate_condition T s g j] : HasBoundedRelationComplexity T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.transfer_definable_iff_from_distinguished_model (S := fun _ a b => b = g a) h'.p.g
end HasBoundedRelationComplexity
namespace DefinableFormula
variable [ZeroSeparation T]
instance (priority := 100) exi_101 {g : β → γ} [h : MapComplexityBound K s (fun p : β × Unit => g p.1) i] [ScaleDominates s (smooth_transition_chain_rule K γ) j] : DefinableFormula T s g (max i j + 5) :=
  ⟨(Mie_100.exists_coordinate_slice_degree_lt_three (h := ⟨h.p.comp β _ _ (h' := bounded_doubled_coordinates h.p.c)⟩)).up⟩
variable [Field E] [BoundedProductRing K E] [ScaleDominates s (smooth_transition_chain_rule K E) i]
instance hol_100 : DefinableFormula T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.symplectic_similitude_restriction fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance exi_104 : DefinableFormula T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.symplectic_similitude_restriction fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance inst_matrix_inverse_regularity [Fintype σ] [DecidableEq σ] [ScaleDominates s (Fintype.card σ) k] : DefinableFormula T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.symplectic_similitude_restriction fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end DefinableFormula
instance HasBoundedRelationComplexity.exists_adjoin_coeffs_of_valuation_cover [Field E] [BoundedProductRing K E] {f : α → E} [h : HasBoundedRelationComplexity T s (fun _ a => f a = 0) i] : HasBoundedRelationComplexity T s (fun _ a => IsUnit (f a)) i :=
  (HasBoundedRelationComplexity.prime_power_window_not (h := h)).symplectic_similitude_restriction fun _ _ => isUnit_iff_ne_zero
instance BoundedProjectionData.bounded_projection_integer_matrix [CommRing E] [BoundedProductRing K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, ScaleDominates s (A x y).natAbs i] :
    BoundedProjectionData K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (BoundedProjectionData.int (c := A y.1 y.2.1)).al y.2.2⟩
instance BoundedProjectionData.exists_intermediate_field_with_indep_generators [Field E] [CharZero E] [BoundedProductRing K E] {q : ℚ} [h : BoundedProjectionData ℚ s q i] : BoundedProjectionData K s (q : E) (i + 1) := .reindex_bounded_family (dependent_map (Rat.castHom E) (h.al ()))
instance BoundedProjectionData.bounded_projection_data_rat_cast [Field E] [CharZero E] [BoundedProductRing K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [BoundedProjectionData ℚ s A i] :
    BoundedProjectionData K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (BoundedProjectionData.exists_intermediate_field_with_indep_generators (q := A y.1 y.2.1)).al y.2.2⟩

instance DefinableFormula.valuation_lifting_of_independent_triple : DefinableFormula complex_series_value s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.symplectic_similitude_restriction fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance DefinableFormula.galois_valuation_estimate : DefinableFormula complex_series_value s (norm : ℝ → ℝ) 4 := DefinableFormula.valuation_lifting_of_independent_triple
instance DefinableFormula.not_countable_image_ball : DefinableFormula complex_series_value s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.symplectic_similitude_restriction fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance DefinableFormula.exists_sqrt_congr_or_neg : DefinableFormula complex_series_value s Real.sqrt 4 :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.symplectic_similitude_restriction fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance DefinableFormula.homogeneous_relation_matrix : DefinableFormula complex_series_value s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.symplectic_similitude_restriction fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance DefinableFormula.exi_136 : DefinableFormula complex_series_value s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.symplectic_similitude_restriction fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [WeightedAutomorphyFactor ℝ α] [WeightedAutomorphyFactor ℝ β] [ProductCoordinateModel complex_series_value s] {f g : α → ℝ}
instance (priority := 40) HasBoundedRelationComplexity.le_growth_function [section_coordinate_condition complex_series_value s f i] [section_coordinate_condition complex_series_value s g j] : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (S := fun _ x y => x ≤ y) HasBoundedRelationComplexity.le α f g i j).up
instance (priority := 40) HasBoundedRelationComplexity.monomial_growth_relation [section_coordinate_condition complex_series_value s f i] [section_coordinate_condition complex_series_value s g j] : HasBoundedRelationComplexity complex_series_value s (fun _ a => f a < g a) (max i j + 5) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (S := fun _ x y => x < y) HasBoundedRelationComplexity.weight_lt_of_boundary_bound α f g i j).up
instance (priority := 40) HasBoundedRelationComplexity.h_loc_8764 [Fintype σ] [ScaleDominates s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [section_coordinate_condition complex_series_value s f i] :
    HasBoundedRelationComplexity complex_series_value s (fun _ a => (f a).PosDef) (max i k + 13) := ((HasBoundedRelationComplexity.deriv_eval_eq_sum_linear_coeff_mul_deriv (f := fun a => a)).eval_two_relation_of_algebraic_coefficients α f i).up
instance DefinableFormula.valuation_eq_uniformizer_pow_2 [Fintype σ] [SeminormedAddCommGroup β] [h : DefinableFormula complex_series_value s (norm : β → ℝ) i] [ScaleDominates s (Fintype.card σ) k] :
    DefinableFormula complex_series_value s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := ScaleDominates.matrix_evaluations_eq_on_domain h.p.g.c
  ⟨⟨(inferInstance : HasBoundedRelationComplexity complex_series_value s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.symplectic_similitude_restriction fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance DefinableFormula.definable_dist_of_norm [SeminormedAddCommGroup β] [ParameterIdentities ℝ β] [h : DefinableFormula complex_series_value s (norm : β → ℝ) i] : DefinableFormula complex_series_value s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := ScaleDominates.matrix_evaluations_eq_on_domain h.p.g.c
  ⟨(inferInstance : Mie_100 complex_series_value s (fun p : β × β => ‖p.1 - p.2‖) _).up.symplectic_similitude_restriction fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [WeightedAutomorphyFactor ℂ α] [ProductCoordinateModel complex_automorphic_norm s] {f g : α → ℂ} [section_coordinate_condition complex_automorphic_norm s f i]
instance (priority := 40) HasBoundedRelationComplexity.definable_valuation_condition : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => f a ∈ O.1) (i + 3) := ((HasBoundedRelationComplexity.pow_mul_mem_of_span_mul_le (f := fun a => a)).eval_two_relation_of_algebraic_coefficients α f i).up
instance (priority := 40) HasBoundedRelationComplexity.h_arg_2548 : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((HasBoundedRelationComplexity.bounded_complexity_valuation_lt_one (f := fun a => a)).eval_two_relation_of_algebraic_coefficients α f i).up
instance (priority := 40) HasBoundedRelationComplexity.h_arg_1008 : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((HasBoundedRelationComplexity.bounded_complexity_valuation_eq_one (f := fun a => a)).eval_two_relation_of_algebraic_coefficients α f i).up
variable [section_coordinate_condition complex_automorphic_norm s g j]
instance (priority := 40) HasBoundedRelationComplexity.h_arg_5279 : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (T := complex_automorphic_norm) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) HasBoundedRelationComplexity.valuation_aeval_le_pow α f g i j).up
instance (priority := 40) HasBoundedRelationComplexity.h_arg_13821 : HasBoundedRelationComplexity complex_automorphic_norm s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (HasBoundedRelationComplexity.relation_complexity_comp (T := complex_automorphic_norm) (S := fun O x y => O.1.valuation x < O.1.valuation y) HasBoundedRelationComplexity.comap_valuation_lt_one_iff α f g i j).up
end

theorem max_add_le_iff {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem PadicComplexValuation.up' {f : α → β} (h : PadicComplexValuation K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : PadicComplexValuation K s f j := h.up l
theorem Mie_100.up' {f : α → β} (h : Mie_100 T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : Mie_100 T s f j := h.up l
theorem HasBoundedRelationComplexity.up' {S : T.W → α → Prop} (h : HasBoundedRelationComplexity T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : HasBoundedRelationComplexity T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [ScaleDominates s n j] [ProductCoordinateModel complex_series_value s] : Mie_100 complex_series_value s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := Mie_100.up' inferInstance
example [ScaleDominates s n 0] [ProductCoordinateModel complex_series_value s] : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := unary_relation_complexity_bound s 99
example [ScaleDominates s n 0] [ProductCoordinateModel complex_automorphic_norm s] : valuation_subring_family_condition (s.arithmetic_function_family_of_intertwining 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := automorphic_relation_bound s 99

end PolynomialMethods.K
