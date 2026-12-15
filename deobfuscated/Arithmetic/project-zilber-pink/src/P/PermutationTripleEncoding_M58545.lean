module
public import P.AdmissibleSubobjectAction_M84920

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

lemma weight_filtration_of_coordinate_equality {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hb : ∀ i, depends_on_one_coordinate (b · i)) (wed_100 : depends_on_one_coordinate v) (ho : depends_on_one_coordinate o) :
    joint_weight_filtration (10 * n + 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = algebraic_independent_of_adjoin_eq_top (v x = 1 ∧ a x = b x)) := by
  have hA : ∀ i, depends_on_one_coordinate fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).exists_polynomial_lift_with_support Sum.inl
  have hB : ∀ i, depends_on_one_coordinate fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).exists_polynomial_lift_with_support Sum.inl
  have c1 := h_arg_4220.carry_predicate_weight_bound n hA hB ((Comp.depends_on_one_coordinate.exists_complex_lattice_realization (.inr 0)).map fun _ => 0) (Comp.depends_on_one_coordinate.exists_complex_lattice_realization (.inr 0))
  have c2 := h_arg_4220.carry_predicate_weight_bound n hA hB (wed_100.exists_polynomial_lift_with_support Sum.inl) (Comp.depends_on_one_coordinate.exists_complex_lattice_realization (.inr 1))
  have curve_point_vanishing_of_fiber_hypotheses := joint_weight_filtration_ternary (Comp.depends_on_one_coordinate.exists_complex_lattice_realization (.inr 0 : ι ⊕ Fin 2)) (Comp.depends_on_one_coordinate.exists_complex_lattice_realization (.inr 1)) (ho.exists_polynomial_lift_with_support Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := joint_weight_of_graph (q := fun x => o x = algebraic_independent_of_adjoin_eq_top (v x = 1 ∧ a x = b x)) (joint_weight_filtration_and (joint_weight_filtration_and c1 c2) curve_point_vanishing_of_fiber_hypotheses)
    (fun x => ![algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x)), algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x) ∨ integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_indicator_iff_1, eq_indicator_iff_1, eq_indicator_iff_1, ← binary_encoding_injective.eq_iff]
      have hei_103 : ¬ (0 : F) = 1 := zero_ne_one
      generalize integral_field_realization_norm_of_coords (a x) = A, integral_field_realization_norm_of_coords (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact growth_le_of_power_bound this (by simp; omega)

namespace FiniteAdditiveEncoding
variable (𝓛 : FiniteAdditiveEncoding)
abbrev PermutationTripleEncoding := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.has_scaled_derivative_denominators ⊕ 𝓛.integer_index × Fin 𝓛.b ⊕ Fin 𝓛.ArithmeticProjectorData
abbrev FiniteReductionBounds := ((𝓛.PermutationTripleEncoding ⊕ Option 𝓛.theta_coordinate_bound) ⊕ 𝓛.finite_index_family_2) ⊕ Fin 𝓛.T

def modular_coordinate_condition_2 (y : 𝓛.PermutationTripleEncoding → F) (ok : F) (rw : 𝓛.theta_coordinate_bound → F) (ar : 𝓛.finite_index_family_2 → F) (ad : modular_matrix_space 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.denominator_coordinate_transform c rw (𝓛.plane_coordinate_family c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def theta_plane_coordinates (rw : 𝓛.theta_coordinate_bound → F) (ar : 𝓛.finite_index_family_2 → F) (ad : modular_matrix_space 𝓛.T) :
    𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × 𝓛.plane_map_condition → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.unit_ratio_plane_map rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.PermutationTripleEncoding → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.theta_coordinate_bound → F}
  {ar : (ι → F) → 𝓛.finite_index_family_2 → F} {ad : (ι → F) → modular_matrix_space 𝓛.T}

lemma depends_on_one_coordinate_apply (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) (u k) :
    depends_on_one_coordinate fun x => 𝓛.unit_ratio_plane_map (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact eventually_det_norm_controls_sum _
  · exact Comp.depends_on_one_coordinate.const (ι := ι) (𝓛.cn u t)
lemma coefficient_depends_on_one_coordinate (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k)) (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) (c i k) :
    depends_on_one_coordinate fun x => 𝓛.plane_coordinate_family c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.depends_on_one_coordinate.const (ι := ι) (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c t)
    · exact hrw _
  · exact ball_subset_of_local_bounds _
  · exact ball_subset_of_local_bounds _
  · exact depends_on_one_coordinate_apply hrw eventually_det_norm_controls_sum _ _
lemma evaluation_depends_on_one_coordinate (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k)) (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) (k) :
    depends_on_one_coordinate fun x => 𝓛.theta_plane_coordinates (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact depends_on_one_coordinate_apply hrw eventually_det_norm_controls_sum _ _
  · exact ball_subset_of_local_bounds _

lemma weight_filtration_of_indexed_equality (c) {d : (ι → F) → 𝓛.complex_scalar_tuple_condition → 𝓛.plane_map_condition → F} {z : (ι → F) → 𝓛.has_scaled_derivative_denominators → F} (hrw : ∀ k, depends_on_one_coordinate (rw · k))
    (hd : ∀ i k, depends_on_one_coordinate (d · i k)) (hz : ∀ k, depends_on_one_coordinate (z · k)) (k) :
    joint_weight_filtration (10 * 𝓛.b + 5) fun x => algebraic_independent_of_adjoin_eq_top (z x k = 𝓛.denominator_coordinate_transform c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (algebraic_independent_of_adjoin_eq_top (i.isLeft = true) : F) * w) (by omega)
    · exact weight_filtration_of_coordinate_equality (a := fun x t => d x i (.inl (some t))) (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.depends_on_one_coordinate.const (ι := ι) _) (hd i _) (hz _)
  · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma joint_weight_filtration_bound_2 (hy : ∀ k, depends_on_one_coordinate (y · k)) (h_loc_2816 : depends_on_one_coordinate ok) (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k))
    (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) :
    joint_weight_filtration (1 + ((𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators * (10 * 𝓛.b + 5)) + (card 𝓛.integer_index * 𝓛.b + 𝓛.ArithmeticProjectorData)))
      fun x => algebraic_independent_of_adjoin_eq_top (𝓛.modular_coordinate_condition_2 (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine growth_le_of_power_bound (joint_weight_filtration_and (joint_weight_filtration_ternary h_loc_2816 h_loc_2816 h_loc_2816 fun u _ _ => u = 1) (joint_weight_filtration_and
    (joint_weight_filtration_forall fun c => joint_weight_filtration_forall fun k => weight_filtration_of_indexed_equality c (d := fun x => 𝓛.plane_coordinate_family c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => coefficient_depends_on_one_coordinate hrw ball_subset_of_local_bounds eventually_det_norm_controls_sum c i k) (fun _ => hy _) k)
    (joint_weight_filtration_and (joint_weight_filtration_forall fun q => joint_weight_filtration_forall fun t => joint_weight_filtration_ternary (hy _) (hrw _) h_loc_2816 fun u w _ => u = w)
      (joint_weight_filtration_forall fun r => joint_weight_filtration_ternary (hy _) (hrw _) h_loc_2816 fun u w _ => u = w)))) ?_
  simp
end
end FiniteAdditiveEncoding

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.AffineRelationSystem)
include hb ok

lemma exists_addition_derivative_data (hψ : 𝓛.LaurentSeriesSpecialization) (g : modular_matrix_space 𝓛.T) (y : 𝓛.PermutationTripleEncoding → F) :
    𝓛.modular_coordinate_condition_2 y 1 (p.modular_coefficient g) (p.exists_biquadratic_expansion g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.derivation_relation_of_vanishing c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.addition_formula_derivatives (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.modular_coefficient g (.inr (.inr (.inl (r, false)), none)) = algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [SplitIndexSystem.modular_coefficient, Sum.elim_inr]
    cases p.selected_weight_index (g, .inr (.inl (r, false))) <;> simp [algebraic_independent_of_adjoin_eq_top]
  simp only [FiniteAdditiveEncoding.modular_coordinate_condition_2, true_and, modular_coefficient_some ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_iff_derivation_relation (tagged_role_evaluation_identity hb ok hψ c g) _)

lemma coordinate_norm_fiber_description {Θ : (modular_matrix_space 𝓛.T → 𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × 𝓛.plane_map_condition → F) → DifferentialHeightData}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : modular_matrix_space 𝓛.T × 𝓛.integer_index, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : modular_matrix_space 𝓛.T → 𝓛.finite_index_family_2 → F) : Θ (fun g => 𝓛.theta_plane_coordinates (p.modular_coefficient g) (ar g) g) = algebraic_independent_of_adjoin_eq_top (ar = p.exists_biquadratic_expansion) := by
  have hk : ∀ (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) t, 𝓛.theta_plane_coordinates (p.modular_coefficient o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.addition_formula_derivatives o t :=
    fun o t => modular_coefficient_some ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using card_derivative_fiber_le hb ok γ) (fun o => by simpa only [hk] using derivative_coordinate_norm_lt hb ok o)]
  refine indicator_congr ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end SplitIndexSystem

lemma FiniteAdditiveEncoding.card_theta_coordinates_le (𝓛 : FiniteAdditiveEncoding) (abv_100 : 𝓛.b ≤ 𝓛.T) : card 𝓛.theta_coordinate_bound ≤ (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators := by
  simp only [FiniteAdditiveEncoding.theta_coordinate_bound, FiniteAdditiveEncoding.has_scaled_derivative_denominators, FiniteAdditiveEncoding.complex_scalar_tuple_condition, FiniteAdditiveEncoding.UnitRatioConditions, FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, FiniteAdditiveEncoding.integer_index, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.ArithmeticProjectorData * 2 + 𝓛.skew_adjoint_of_hermitian_contraction) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.ThetaAdditionLaw + 𝓛.ArithmeticProjectorData * 2 + 𝓛.skew_adjoint_of_hermitian_contraction)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities)]
lemma FiniteAdditiveEncoding.projector_sum_le_card_denominators (𝓛 : FiniteAdditiveEncoding) : 𝓛.ThetaAdditionLaw + 𝓛.ArithmeticProjectorData ≤ card 𝓛.has_scaled_derivative_denominators := by
  simp only [FiniteAdditiveEncoding.has_scaled_derivative_denominators, FiniteAdditiveEncoding.complex_scalar_tuple_condition, FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.complex_parameter_condition_1 * card 𝓛.iterated_ratio_closure), Nat.zero_le (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities)]

lemma FiniteAdditiveEncoding.index_cardinalities_lt_bound {𝓛 : FiniteAdditiveEncoding} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.theta_coordinate_bound) < x ∧ card 𝓛.finite_index_family_2 ≤ x ∧
      c * card 𝓛.integer_index * (card 𝓛.plane_map_condition + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators * (10 * 𝓛.b + 5)) + (card 𝓛.integer_index * 𝓛.b + 𝓛.ArithmeticProjectorData)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.card_theta_coordinates_le abv_100
  have hB := 𝓛.projector_sum_le_card_denominators
  have abc_polynomial_bound : card 𝓛.plane_map_condition ≤ 4 * 𝓛.T := by
    simp only [FiniteAdditiveEncoding.plane_map_condition, FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have integral_base_eq : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators + card 𝓛.integer_index + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem derivative_index_count_bound {𝓛 : FiniteAdditiveEncoding} {x c : ℕ} (hψ : 𝓛.LaurentSeriesSpecialization) (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (abv_100 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_loc_9582 : x ≤ 2 ^ 𝓛.T) : differential_height_family_condition (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → 𝓛.PermutationTripleEncoding → F) =>
      algebraic_independent_of_adjoin_eq_top (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.exists_bounded_multiplicities fun g k => y g (.inl k)).derivation_relation_of_vanishing c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.exists_bounded_multiplicities fun g k => y g (.inl k)).addition_formula_derivatives (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          algebraic_independent_of_adjoin_eq_top ((P.exists_bounded_multiplicities fun g k => y g (.inl k)).selected_weight_index (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, h_ne_zero_973⟩ := hn 𝓛.plane_map_condition
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := 𝓛.index_cardinalities_lt_bound h5 abv_100 h7
  have hl := differential_height_family_condition.exists_column_choice_for_det_product (I := AdmissibleIndexSplitting 𝓛 x) (T := 𝓛.T) (FiniteAdditiveEncoding.joint_weight_filtration_bound_2 (ι := 𝓛.FiniteReductionBounds)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)
    (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _))
  have hp := (differential_height_family_condition.reindex_bounded_family (I := AdmissibleIndexSplitting 𝓛 x) hΘ).comp
    (fun (z : 𝓛.FiniteReductionBounds → F) k => 𝓛.theta_plane_coordinates (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (FiniteAdditiveEncoding.evaluation_depends_on_one_coordinate (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _))
  have h4 := (((hl.mul hp).block_perturbation_estimate fun _ g => g).pol_100).fif_100 h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.PermutationTripleEncoding))
    (fun (P : AdmissibleIndexSplitting 𝓛 x) κ p => algebraic_independent_of_adjoin_eq_top (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.exists_bounded_multiplicities fun g k => κ (g, k)).modular_coefficient p.1))
    (fun P => P.fn) (by simpa using s1) h_loc_9582
  refine differential_height_family_condition.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have h_loc_2816 := P.ok _ hg
      simp only [indicator_eq_one_of_true hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [SplitIndexSystem.coordinate_norm_fiber_description hb h_loc_2816 h_ne_zero_973 b, mul_comm], sum_indicator_eq_mul, prod_indicator_eq_indicator_forall]
      exact indicator_congr ⟨fun h => ⟨hg, fun g => (SplitIndexSystem.exists_addition_derivative_data hb h_loc_2816 hψ g (y g)).1 (h g)⟩,
        fun h g => (SplitIndexSystem.exists_addition_derivative_data hb h_loc_2816 hψ g (y g)).2 (h.2 g)⟩
    · simp only [indicator_eq_zero_of_not hg, zero_mul]
      rw [indicator_eq_zero_of_not fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact indicator_eq_zero_of_not fun h => zero_ne_one h.1

end
end Ari_102.PolynomialEliminationData
