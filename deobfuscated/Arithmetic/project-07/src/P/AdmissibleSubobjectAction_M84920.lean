module

public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section

lemma root_presentation_apply {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    exists_full_root_presentation (fun _ => 1) ν v p = v j := by
  subst h
  simp only [exists_full_root_presentation, true_and, hν.eq_iff]
  exact sum_indicator_eq_mul j v
lemma fiber_value_zero_of_not_in_range {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    exists_full_root_presentation (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indicator_eq_zero_of_not fun e => h ⟨j, e.2⟩, zero_mul]

namespace FiniteAdditiveEncoding
variable (𝓛 : FiniteAdditiveEncoding)
abbrev UnitRatioConditions := 𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction
abbrev theta_coordinate_bound := (Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕ 𝓛.UnitRatioConditions × Option (Fin 𝓛.b)
abbrev plane_map_condition := Option (Fin 𝓛.b) ⊕ 𝓛.PrimeAdicLiftingHypotheses
abbrev finite_index_family_2 := (𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × 𝓛.plane_map_condition

def unit_ratio_plane_map (rw : 𝓛.theta_coordinate_bound → F) (ad : modular_matrix_space 𝓛.T) (u : 𝓛.UnitRatioConditions) : 𝓛.plane_map_condition → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.exists_bounded_projection_code (ad, u))
def plane_coordinate_function (c : Fin (𝓛.H + 1)) (rw : 𝓛.theta_coordinate_bound → F) (s : 𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) : 𝓛.plane_map_condition → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def plane_coordinate_family (c : Fin (𝓛.H + 1)) (rw : 𝓛.theta_coordinate_bound → F) (ad : modular_matrix_space 𝓛.T) (ar : 𝓛.finite_index_family_2 → F) : 𝓛.complex_scalar_tuple_condition → 𝓛.plane_map_condition → F :=
  Sum.elim (𝓛.plane_coordinate_function c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.unit_ratio_plane_map rw ad (.inr u)))
def AdmissibleSubobjectAction (c : Fin (𝓛.H + 1)) (d : 𝓛.plane_map_condition → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c
def PrescribedLocalFactors (c : Fin (𝓛.H + 1)) (d : 𝓛.plane_map_condition → F) (n : Option 𝓛.NormalizedWeightCoordinates) : Prop :=
  (𝓛.AdmissibleSubobjectAction c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.exists_bounded_projection_code m k
def denominator_coordinate_transform (c : Fin (𝓛.H + 1)) (rw : 𝓛.theta_coordinate_bound → F) (d : 𝓛.complex_scalar_tuple_condition → 𝓛.plane_map_condition → F) (y : 𝓛.has_scaled_derivative_denominators → F) : 𝓛.has_scaled_derivative_denominators → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (algebraic_independent_of_adjoin_eq_top (𝓛.AdmissibleSubobjectAction c (d k.1))) (algebraic_independent_of_adjoin_eq_top k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end FiniteAdditiveEncoding

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} (p : SplitIndexSystem 𝓛)

def exists_biquadratic_expansion (g : modular_matrix_space 𝓛.T) (k : 𝓛.finite_index_family_2) : F :=
  exists_full_root_presentation (fun _ => 1) (𝓛.ψ p.addition_formula_derivatives) (fun o => 𝓛.unit_ratio_plane_map (p.modular_coefficient o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma fixed_point_iff_derivation_relation {c : Fin (𝓛.H + 1)} {g : modular_matrix_space 𝓛.T} {d : 𝓛.complex_scalar_tuple_condition → 𝓛.plane_map_condition → F}
    (h : ∀ i, 𝓛.PrescribedLocalFactors c (d i) (p.eval_tagged_role c g i)) (y : 𝓛.has_scaled_derivative_denominators → F) :
    (∀ k, y k = 𝓛.denominator_coordinate_transform c (p.modular_coefficient g) d y k) ↔ ∀ k, y k = p.derivation_relation_of_vanishing c g k := by
  have act : ∀ i, (algebraic_independent_of_adjoin_eq_top (𝓛.AdmissibleSubobjectAction c (d i)) : F) = p.derivation_relation_of_vanishing c g (.inr (i, .inl true)) := fun i =>
    indicator_congr (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.derivation_relation_of_vanishing c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.denominator_coordinate_transform c (p.modular_coefficient g) d y k = p.derivation_relation_of_vanishing c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [FiniteAdditiveEncoding.denominator_coordinate_transform, e, derivation_relation_of_vanishing, indicator_mul_indicator, and_comm]
    · exact act i
    · simp only [FiniteAdditiveEncoding.denominator_coordinate_transform, e, derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.eval_tagged_role c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma coordinate_left_inverse (c : Fin (𝓛.H + 1)) : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c) = c := decode_encode_of_lt_two_pow (c.2.trans_le hb)

lemma selection_iff_selected_weight_index (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (u : 𝓛.UnitRatioConditions) :
    𝓛.AdmissibleSubobjectAction c (𝓛.unit_ratio_plane_map (p.modular_coefficient g) g u) ↔ p.selected_weight_index (g, u) = some c := by
  simp only [FiniteAdditiveEncoding.AdmissibleSubobjectAction, FiniteAdditiveEncoding.unit_ratio_plane_map, modular_coefficient, Sum.elim_inl, Sum.elim_inr]
  rcases p.selected_weight_index (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← coordinate_left_inverse hb c, ← coordinate_left_inverse hb c']; exact congrArg integral_field_realization_norm_of_coords e

variable {p} (ok : p.AffineRelationSystem)
include ok

omit hb in
lemma modular_coefficient_some (g : modular_matrix_space 𝓛.T) (q : 𝓛.integer_index) (t : Fin 𝓛.b) : p.modular_coefficient g (.inr (.inl q, some t)) = p.addition_formula_derivatives (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [modular_coefficient, addition_formula_derivatives, e]

lemma selected_index_and_derivative_bounds (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) (c : Fin (𝓛.H + 1)) : integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c ↔ p.selected_weight_index (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [addition_formula_derivatives, e, coordinate_left_inverse hb, Fin.ext_iff]
lemma card_derivative_fiber_le (c : Fin (𝓛.H + 1)) : #{o | integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [selected_index_and_derivative_bounds hb ok] using ok.2.2.2.2 c
lemma derivative_coordinate_norm_lt (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) : integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(selected_index_and_derivative_bounds hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.LaurentSeriesSpecialization)
include hψ

lemma selected_derivative_weight (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (a : 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) {S : modular_matrix_space 𝓛.T × 𝓛.integer_index → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.addition_formula_derivatives o = (g, a) ∧ p.selected_weight_index (o.1, .inl o.2) = some c) :
    𝓛.PrescribedLocalFactors c (fun k => p.exists_biquadratic_expansion g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.addition_formula_derivatives (card_derivative_fiber_le hb ok) (derivative_coordinate_norm_lt hb ok)).1
  have exists_strip_exp_power : ∀ o, 𝓛.ψ p.addition_formula_derivatives o = (g, a) → (fun k => p.exists_biquadratic_expansion g (a, k)) = 𝓛.unit_ratio_plane_map (p.modular_coefficient o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => root_presentation_apply inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [exists_strip_exp_power _ e]
    refine ⟨by simpa using (p.selection_iff_selected_weight_index hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [exists_strip_exp_power o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.selection_iff_selected_weight_index hb ..).1 a'⟩⟩ h
    · exact absurd ((fiber_value_zero_of_not_in_range _ h').symm.trans a'.1) zero_ne_one

lemma tagged_role_evaluation_identity (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (i : 𝓛.complex_scalar_tuple_condition) :
    𝓛.PrescribedLocalFactors c (𝓛.plane_coordinate_family c (p.modular_coefficient g) g (p.exists_biquadratic_expansion g) i) (p.eval_tagged_role c g i) := by
  rcases i with s | q | r | u
  · simp only [FiniteAdditiveEncoding.PrescribedLocalFactors, FiniteAdditiveEncoding.AdmissibleSubobjectAction, FiniteAdditiveEncoding.plane_coordinate_family, FiniteAdditiveEncoding.plane_coordinate_function, modular_coefficient, eval_tagged_role, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [FiniteAdditiveEncoding.plane_coordinate_family, eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
    exact selected_derivative_weight hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (selected_index_and_derivative_bounds hb ok o c).1
      ((hψ p.addition_formula_derivatives (card_derivative_fiber_le hb ok) (derivative_coordinate_norm_lt hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [FiniteAdditiveEncoding.plane_coordinate_family, eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
    exact selected_derivative_weight hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [FiniteAdditiveEncoding.PrescribedLocalFactors, FiniteAdditiveEncoding.plane_coordinate_family, eval_tagged_role, Sum.elim_inr, p.selection_iff_selected_weight_index hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
