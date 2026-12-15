module
public import P.PadicComplexValuation_M36468
public import P.ProjectiveGeneratorsTrdegBound_M88508
public import P.IsCompatibleSplitIndex_M16704

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section

lemma fiber_value_zero_of_not_in_range {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    exists_full_root_presentation (fun _ => 1) ν v p = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [indicator_eq_zero_of_not fun hj => h ⟨j, hj.2⟩, zero_mul]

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
  have key : ∀ y : 𝓛.has_scaled_derivative_denominators → F, (∀ i, y (.inr (i, .inl true)) = p.derivation_relation_of_vanishing c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.denominator_coordinate_transform c (p.modular_coefficient g) d y k = p.derivation_relation_of_vanishing c g k := by
    intro y hy k
    rcases k with k | ⟨i, a | t⟩
    · rfl
    · have e := hy i
      simp only [SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      cases a
      · simp only [FiniteAdditiveEncoding.denominator_coordinate_transform, SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl, Bool.cond_false, e, indicator_mul_indicator]
        exact indicator_congr (by simp [and_comm])
      · simp only [FiniteAdditiveEncoding.denominator_coordinate_transform, SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl, Bool.cond_true]
        exact indicator_congr (by simpa using (h i).1)
    · have e := hy i
      simp only [SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl, true_or, and_true] at e
      simp only [FiniteAdditiveEncoding.denominator_coordinate_transform, SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, e]
      rcases hi : p.eval_tagged_role c g i with _ | m
      · simp [indicator_eq_zero_of_not]
      · simp [indicator_eq_one_of_true, (h i).2 m hi]
  constructor
  · intro hy
    have hy' : ∀ i, y (.inr (i, .inl true)) = p.derivation_relation_of_vanishing c g (.inr (i, .inl true)) := fun i => by
      rw [hy]
      simp only [FiniteAdditiveEncoding.denominator_coordinate_transform, SplitIndexSystem.derivation_relation_of_vanishing, Sum.elim_inr, Sum.elim_inl, Bool.cond_true, true_or, and_true]
      exact indicator_congr (h i).1
    exact fun k => (hy k).trans (key y hy' k)
  · intro hy k
    rw [key y (fun i => hy _) k, hy]

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma coordinate_left_inverse (c : Fin (𝓛.H + 1)) : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c) = c :=
  decode_encode_of_lt_two_pow (c.2.trans_le hb)

lemma selection_iff_selected_weight_index (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (u : 𝓛.UnitRatioConditions) :
    𝓛.AdmissibleSubobjectAction c (𝓛.unit_ratio_plane_map (p.modular_coefficient g) g u) ↔ p.selected_weight_index (g, u) = some c := by
  unfold FiniteAdditiveEncoding.AdmissibleSubobjectAction FiniteAdditiveEncoding.unit_ratio_plane_map
  rcases e : p.selected_weight_index (g, u) with _ | c'
  · simp [SplitIndexSystem.modular_coefficient, e]
  · simp only [SplitIndexSystem.modular_coefficient, e, Sum.elim_inr, Sum.elim_inl, Option.elim, true_and, Option.some.injEq]
    constructor
    · intro h
      have := congrArg integral_field_realization_norm_of_coords h
      rw [coordinate_left_inverse hb, coordinate_left_inverse hb] at this
      exact Fin.ext this
    · rintro rfl
      rfl

variable {p} (ok : p.AffineRelationSystem)
include ok

omit hb in
lemma modular_coefficient_some (g : modular_matrix_space 𝓛.T) (q : 𝓛.integer_index) (t : Fin 𝓛.b) : p.modular_coefficient g (.inr (.inl q, some t)) = p.addition_formula_derivatives (g, q) t := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 g q)
  simp [SplitIndexSystem.modular_coefficient, SplitIndexSystem.addition_formula_derivatives, hc]

lemma card_derivative_fiber_le (c : Fin (𝓛.H + 1)) : #{o | integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [derivative_weight_eq_iff ok hb] using ok.2.2.2.2 c
lemma derivative_coordinate_norm_lt (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) : integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) < 𝓛.H + 1 := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (ok.2.1 o.1 o.2)
  rw [(derivative_weight_eq_iff ok hb o c).2 hc]
  exact c.2

variable (hψ : 𝓛.LaurentSeriesSpecialization)
include hψ

lemma selected_derivative_weight (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (a : 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) {S : modular_matrix_space 𝓛.T × 𝓛.integer_index → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.addition_formula_derivatives o = (g, a) ∧ p.selected_weight_index (o.1, .inl o.2) = some c) :
    𝓛.PrescribedLocalFactors c (fun k => p.exists_biquadratic_expansion g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (finite_relation_data_of_height_bound ok hψ hb).inj
  have hrec : ∀ o, 𝓛.ψ p.addition_formula_derivatives o = (g, a) →
      (fun k => p.exists_biquadratic_expansion g (a, k)) = 𝓛.unit_ratio_plane_map (p.modular_coefficient o.1) o.1 (.inl o.2) := fun o ho => by
    funext k
    simp only [SplitIndexSystem.exists_biquadratic_expansion, ← ho, transport_derivation_apply inj]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := (hS _).1 hex.choose_spec
    rw [hrec _ h1]
    refine ⟨by simpa using (selection_iff_selected_weight_index p hb c _ _).2 h2, ?_⟩
    rintro m ⟨⟩ k
    rfl
  · refine ⟨⟨fun hA => ?_, fun h => absurd rfl h⟩, fun m h => nomatch h⟩
    by_cases exists_strip_exp_power : ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, a)
    · obtain ⟨o, ho⟩ := exists_strip_exp_power
      rw [hrec o ho, selection_iff_selected_weight_index p hb] at hA
      exact (hex ⟨o, (hS o).2 ⟨ho, hA⟩⟩).elim
    · have := hA.1
      simp only [SplitIndexSystem.exists_biquadratic_expansion, fiber_value_zero_of_not_in_range _ exists_strip_exp_power] at this
      exact (zero_ne_one this).elim

lemma tagged_role_evaluation_identity (c : Fin (𝓛.H + 1)) (g : modular_matrix_space 𝓛.T) (i : 𝓛.complex_scalar_tuple_condition) :
    𝓛.PrescribedLocalFactors c (𝓛.plane_coordinate_family c (p.modular_coefficient g) g (p.exists_biquadratic_expansion g) i) (p.eval_tagged_role c g i) := by
  rcases i with s | q | r | u
  · rcases hs : p.src (g, c, s.1) s.2 with _ | n
    · simp [FiniteAdditiveEncoding.PrescribedLocalFactors, FiniteAdditiveEncoding.AdmissibleSubobjectAction, FiniteAdditiveEncoding.plane_coordinate_family, FiniteAdditiveEncoding.plane_coordinate_function, SplitIndexSystem.modular_coefficient, SplitIndexSystem.eval_tagged_role, hs]
    · simp [FiniteAdditiveEncoding.PrescribedLocalFactors, FiniteAdditiveEncoding.AdmissibleSubobjectAction, FiniteAdditiveEncoding.plane_coordinate_family, FiniteAdditiveEncoding.plane_coordinate_function, SplitIndexSystem.modular_coefficient, SplitIndexSystem.eval_tagged_role, hs]
  · exact selected_derivative_weight hb ok hψ c g (.inl (c, q)) (S := fun o => 𝓛.ψ p.addition_formula_derivatives o = (g, .inl (c, q)))
      fun o => ⟨fun h => ⟨h, (finite_relation_data_of_height_bound ok hψ hb).cell o g (c, q) h⟩, And.left⟩
  · exact selected_derivative_weight hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [FiniteAdditiveEncoding.PrescribedLocalFactors, FiniteAdditiveEncoding.plane_coordinate_family, SplitIndexSystem.eval_tagged_role, Sum.elim_inr]
    split_ifs with h
    · refine ⟨by simpa using (selection_iff_selected_weight_index p hb c g (.inr u)).2 h, ?_⟩
      rintro m ⟨⟩ k
      rfl
    · exact ⟨by simpa using h ∘ (selection_iff_selected_weight_index p hb c g (.inr u)).1, fun m h => nomatch h⟩
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
