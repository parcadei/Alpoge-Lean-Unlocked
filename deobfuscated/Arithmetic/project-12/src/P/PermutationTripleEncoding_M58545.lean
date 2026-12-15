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
  have w : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : depends_on_one_coordinate ci) t => PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound n (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl)
    (fun i => (hb i).exists_polynomial_lift_with_support Sum.inl) h (w t)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (cmp (depends_on_one_coordinate.const 0) false) (cmp (wed_100.exists_polynomial_lift_with_support Sum.inl) true))
    (joint_weight_filtration_ternary (ho.exists_polynomial_lift_with_support Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x) ∨ integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, eq_indicator_iff_1,
    ← binary_encoding_injective.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize integral_field_realization_norm_of_coords (a x) = A, integral_field_realization_norm_of_coords (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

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
  exacts [hrw _, eventually_det_norm_controls_sum _, depends_on_one_coordinate.const (𝓛.cn u t)]
lemma coefficient_depends_on_one_coordinate (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k)) (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) (c i k) :
    depends_on_one_coordinate fun x => 𝓛.plane_coordinate_family c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, depends_on_one_coordinate.const _, hrw _]
  exacts [ball_subset_of_local_bounds _, ball_subset_of_local_bounds _, depends_on_one_coordinate_apply hrw eventually_det_norm_controls_sum _ _]
lemma evaluation_depends_on_one_coordinate (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k)) (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) (k) :
    depends_on_one_coordinate fun x => 𝓛.theta_plane_coordinates (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, depends_on_one_coordinate_apply hrw eventually_det_norm_controls_sum _ _, ball_subset_of_local_bounds _]

lemma weight_filtration_of_indexed_equality (c) {d : (ι → F) → 𝓛.complex_scalar_tuple_condition → 𝓛.plane_map_condition → F} {z : (ι → F) → 𝓛.has_scaled_derivative_denominators → F} (hrw : ∀ k, depends_on_one_coordinate (rw · k))
    (hd : ∀ i k, depends_on_one_coordinate (d · i k)) (hz : ∀ k, depends_on_one_coordinate (z · k)) (k) :
    joint_weight_filtration (10 * 𝓛.b + 5) fun x => algebraic_independent_of_adjoin_eq_top (z x k = 𝓛.denominator_coordinate_transform c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = algebraic_independent_of_adjoin_eq_top i.isLeft * b) (by omega)
  · exact weight_filtration_of_coordinate_equality (fun t => hd i (.inl (some t))) (fun t => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c t)) (hd _ _) (hz _)
  · exact growth_le_of_power_bound (joint_weight_filtration_ternary (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma joint_weight_filtration_bound_2 (hy : ∀ k, depends_on_one_coordinate (y · k)) (h_loc_2816 : depends_on_one_coordinate ok) (hrw : ∀ k, depends_on_one_coordinate (rw · k)) (ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate (ar · k))
    (eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate (ad · k)) :
    joint_weight_filtration (1 + ((𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators * (10 * 𝓛.b + 5)) + (card 𝓛.integer_index * 𝓛.b + 𝓛.ArithmeticProjectorData)))
      fun x => algebraic_independent_of_adjoin_eq_top (𝓛.modular_coordinate_condition_2 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  growth_le_of_power_bound (joint_weight_filtration_and (joint_weight_filtration_ternary h_loc_2816 h_loc_2816 h_loc_2816 fun a _ _ => a = 1) (joint_weight_filtration_and
    (joint_weight_filtration_forall fun c => joint_weight_filtration_forall fun k =>
      weight_filtration_of_indexed_equality c hrw (coefficient_depends_on_one_coordinate hrw ball_subset_of_local_bounds eventually_det_norm_controls_sum c) (fun k => hy (.inr (.inl (c, k)))) k) (joint_weight_filtration_and
    (joint_weight_filtration_forall fun q => joint_weight_filtration_forall fun t => joint_weight_filtration_ternary (hy _) (hrw _) h_loc_2816 fun a b _ => a = b)
    (joint_weight_filtration_forall fun r => joint_weight_filtration_ternary (hy _) (hrw _) h_loc_2816 fun a b _ => a = b)))) (by simp)
end
end FiniteAdditiveEncoding

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.AffineRelationSystem)
include hb ok

lemma exists_addition_derivative_data (hψ : 𝓛.LaurentSeriesSpecialization) (g : modular_matrix_space 𝓛.T) (y : 𝓛.PermutationTripleEncoding → F) :
    𝓛.modular_coordinate_condition_2 y 1 (p.modular_coefficient g) (p.exists_biquadratic_expansion g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.derivation_relation_of_vanishing c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.addition_formula_derivatives (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.modular_coefficient g (.inr (u, none)) = algebraic_independent_of_adjoin_eq_top (p.selected_weight_index (g, u) ≠ none) := fun u => by
    simp only [modular_coefficient, Sum.elim_inr]
    rcases p.selected_weight_index (g, u) with _ | c <;> simp
  simp only [FiniteAdditiveEncoding.modular_coordinate_condition_2, true_and, modular_coefficient_some ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_iff_derivation_relation (tagged_role_evaluation_identity hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma coordinate_norm_fiber_description {Θ : (modular_matrix_space 𝓛.T → 𝓛.integer_index × Fin 𝓛.b ⊕ (𝓛.integer_index ⊕ 𝓛.integer_index ⊕ Fin 𝓛.ThetaAdditionLaw) × 𝓛.plane_map_condition → F) → DifferentialHeightData}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : modular_matrix_space 𝓛.T × 𝓛.integer_index, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : modular_matrix_space 𝓛.T → 𝓛.finite_index_family_2 → F) : Θ (fun g => 𝓛.theta_plane_coordinates (p.modular_coefficient g) (ar g) g) = algebraic_independent_of_adjoin_eq_top (ar = p.exists_biquadratic_expansion) := by
  have key : ∀ (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) t, 𝓛.theta_plane_coordinates (p.modular_coefficient o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.addition_formula_derivatives o t :=
    fun o t => modular_coefficient_some ok ..
  rw [hΘ _ (by simpa only [key] using card_derivative_fiber_le hb ok) (by simpa only [key] using derivative_coordinate_norm_lt hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end SplitIndexSystem

lemma FiniteAdditiveEncoding.card_theta_coordinates_le (𝓛 : FiniteAdditiveEncoding) (abv_100 : 𝓛.b ≤ 𝓛.T) : card 𝓛.theta_coordinate_bound ≤ (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.complex_parameter_condition_1 = w, card 𝓛.iterated_ratio_closure = l, card 𝓛.EvenHeightInequalities = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.ArithmeticProjectorData * 2 + 𝓛.skew_adjoint_of_hermitian_contraction)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.ThetaAdditionLaw + (𝓛.ArithmeticProjectorData * 2 + 𝓛.skew_adjoint_of_hermitian_contraction))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.ThetaAdditionLaw + (𝓛.ArithmeticProjectorData * 2 + 𝓛.skew_adjoint_of_hermitian_contraction)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma FiniteAdditiveEncoding.projector_sum_le_card_denominators (𝓛 : FiniteAdditiveEncoding) : 𝓛.ThetaAdditionLaw + 𝓛.ArithmeticProjectorData ≤ card 𝓛.has_scaled_derivative_denominators := by
  have : card 𝓛.complex_scalar_tuple_condition * 1 ≤ card 𝓛.complex_scalar_tuple_condition * card (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.ThetaAdditionLaw + 𝓛.ArithmeticProjectorData ≤ card 𝓛.complex_scalar_tuple_condition := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.complex_scalar_tuple_condition]; omega

lemma FiniteAdditiveEncoding.index_cardinalities_lt_bound {𝓛 : FiniteAdditiveEncoding} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (abv_100 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.theta_coordinate_bound) < x ∧ card 𝓛.finite_index_family_2 ≤ x ∧
      c * card 𝓛.integer_index * (card 𝓛.plane_map_condition + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators * (10 * 𝓛.b + 5)) + (card 𝓛.integer_index * 𝓛.b + 𝓛.ArithmeticProjectorData)) ≤ x := by
  have raw := 𝓛.card_theta_coordinates_le abv_100
  have modular_matrix_entry : 𝓛.ThetaAdditionLaw + 𝓛.ArithmeticProjectorData ≤ (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators := 𝓛.projector_sum_le_card_denominators.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.plane_map_condition ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.finite_index_family_2 = (card 𝓛.integer_index + 𝓛.ThetaAdditionLaw) * card 𝓛.plane_map_condition := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have transpose_mul_form_eq_form_mul : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have closed_pair_orbit_bound : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators + c * card 𝓛.integer_index + card 𝓛.integer_index + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans closed_pair_orbit_bound)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators + card 𝓛.integer_index + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.has_scaled_derivative_denominators = n, card 𝓛.integer_index = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem derivative_index_count_bound {𝓛 : FiniteAdditiveEncoding} {x c : ℕ} (hψ : 𝓛.LaurentSeriesSpecialization) (hn : 𝓛.finite_family_bound_1 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (abv_100 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.has_scaled_derivative_denominators + 1) + (c + 1) * (card 𝓛.integer_index + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_loc_9582 : x ≤ 2 ^ 𝓛.T) : differential_height_family_condition (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : AdmissibleIndexSplitting 𝓛 x) (y : modular_matrix_space 𝓛.T → 𝓛.PermutationTripleEncoding → F) =>
      algebraic_independent_of_adjoin_eq_top (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.exists_bounded_multiplicities fun g k => y g (.inl k)).derivation_relation_of_vanishing c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.exists_bounded_multiplicities fun g k => y g (.inl k)).addition_formula_derivatives (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          algebraic_independent_of_adjoin_eq_top ((P.exists_bounded_multiplicities fun g k => y g (.inl k)).selected_weight_index (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := FiniteAdditiveEncoding.index_cardinalities_lt_bound h5 abv_100 h7
  obtain ⟨Θ, hΘ, h_loc_22041⟩ := hn 𝓛.plane_map_condition
  have hrw : ∀ k, depends_on_one_coordinate fun z : 𝓛.FiniteReductionBounds → F => z (.inl (.inl (.inr (some k)))) := fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have ball_subset_of_local_bounds : ∀ k, depends_on_one_coordinate fun z : 𝓛.FiniteReductionBounds → F => z (.inl (.inr k)) := fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have eventually_det_norm_controls_sum : ∀ k, depends_on_one_coordinate fun z : 𝓛.FiniteReductionBounds → F => z (.inr k) := fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have loc := differential_height_family_condition.exists_column_choice_for_det_product (T := 𝓛.T) (I := AdmissibleIndexSplitting 𝓛 x) (growth_le_of_power_bound (FiniteAdditiveEncoding.joint_weight_filtration_bound_2 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl (.inr none)))) hrw ball_subset_of_local_bounds eventually_det_norm_controls_sum) determinant_product_equations_of_pos)
  have psi := (differential_height_family_condition.reindex_bounded_family (I := AdmissibleIndexSplitting 𝓛 x) (exists_nonzero_twisted_power_sum.mono hΘ mul_vec_eq_zero_of_det_ne_zero)).comp _ (FiniteAdditiveEncoding.evaluation_depends_on_one_coordinate hrw ball_subset_of_local_bounds eventually_det_norm_controls_sum)
  refine (differential_height_family_condition.fif_100 h5 ((psi.mul loc).block_perturbation_estimate fun _ g => g).pol_100 Sum.inl _ (fun P => P.fn) s1 h_loc_9582).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_indicator_eq_indicator_forall, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, indicator_true, one_mul, SplitIndexSystem.coordinate_norm_fiber_description hb (P.ok _ hg) h_loc_22041, sum_indicator_eq_mul, SplitIndexSystem.exists_addition_derivative_data hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, false_indicator_eq_zero, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [indicator_eq_zero_of_not fun h => zero_ne_one (h 0).1, mul_zero]

end
end Ari_102.PolynomialEliminationData
