module

public import P.EvalSumElimEqAlgebraMapMul_M64718

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G polar_bilinear_form NormalizedWeightCoordinates L Y P ι : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure EncodingSizeBounds (H G polar_bilinear_form NormalizedWeightCoordinates L Y : Type) [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card polar_bilinear_form
  slots : 2 * κ ≤ card polar_bilinear_form
  log : 2 * card polar_bilinear_form ≤ 2 ^ σ
  bits : card (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def exists_adjoin_coeffs_of_valuation_cover (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma coordinate_bound_ge_sum (m R σ : ℕ) : m * R + m * (σ + 1) ≤ exists_adjoin_coeffs_of_valuation_cover m R σ := by
  rw [exists_adjoin_coeffs_of_valuation_cover, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : DifferentialHeightFunctional H G NormalizedWeightCoordinates L Y} (hd : joint_weight_filtration 1 T.converges_adically) (wed_100 : ∀ v, joint_weight_filtration 1 (T.lift_residue_array v)) (hF : EncodingSizeBounds H G polar_bilinear_form NormalizedWeightCoordinates L Y κ σ R)
include hF

lemma residual_independence_coordinate_bound {c : (ι → F) → polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (hc : ∀ j k, depends_on_one_coordinate (c · j k)) (s : finite_support_data) :
    joint_weight_filtration (400 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun x => algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s (c x)) := by
  refine growth_le_of_power_bound (residual_independence_degree_bound (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := coordinate_bound_ge_sum (card polar_bilinear_form) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card polar_bilinear_form + 1 ≤ 2 * card polar_bilinear_form by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card polar_bilinear_form * R)]

lemma coordinate_dependence_of_components {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → polar_bilinear_form → F} {val : (ι → F) → polar_bilinear_form → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, depends_on_one_coordinate (act · j)) (h1 : ∀ j k, depends_on_one_coordinate (val · j k))
    (h2 : ∀ j k, depends_on_one_coordinate (out · j k)) : joint_weight_filtration (200000 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ i : Fin (2 * κ), out x i = lie_word_functional_of_card_bound (act x · = 1) (val x) i) := by
  have := hF.slots
  refine growth_le_of_power_bound (equivariant_level_comparison_1 ι polar_bilinear_form K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card polar_bilinear_form) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [exists_adjoin_coeffs_of_valuation_cover]; ring

include hd in
lemma summable_admissible_ray {c : (ι → F) → polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, depends_on_one_coordinate (c · j k))
    (hs : ∀ j k, depends_on_one_coordinate (sl · j k)) : joint_weight_filtration (200003 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun x => T.admissible_ray_of_local_bounds (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, depends_on_one_coordinate fun x : ι ⊕ polar_bilinear_form × H × L → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine growth_le_of_power_bound (joint_weight_sum (B := polar_bilinear_form × H × L) ((joint_weight_filtration_and
    (joint_weight_filtration_forall fun q : polar_bilinear_form × H × L => joint_weight_filtration_ternary ((hc q.1 fail).exists_polynomial_lift_with_support Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (coordinate_dependence_of_components hF (K := H × L) (by omega) (fun j => (hc j fail).exists_polynomial_lift_with_support Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).exists_polynomial_lift_with_support Sum.inl)).mul (joint_weight_filtration_prod fun b : polar_bilinear_form => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).exists_polynomial_lift_with_support Sum.inl, w _]
  · have := coordinate_bound_ge_sum (card polar_bilinear_form) R σ
    have := Nat.mul_le_mul_left (card polar_bilinear_form) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card polar_bilinear_form) (show 1 ≤ R by omega)
    rw [Fintype.card_prod polar_bilinear_form]
    omega

include hd in
lemma specialization_coordinate_bound (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, depends_on_one_coordinate (Θ · p)) :
    joint_weight_filtration (card P + 200403 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun x => T.coordinate_derivative_of_simple_root e (Θ x) :=
  growth_le_of_power_bound ((joint_weight_filtration_forall fun p : P => joint_weight_filtration_ternary (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((residual_independence_coordinate_bound hF (fun _ _ => hΘ _) none).mul (summable_admissible_ray hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include wed_100 in
lemma coordinate_dependence_of_encoding (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → polar_bilinear_form → L → F}
    {w : (ι → F) → polar_bilinear_form → (Bool × G) × Y → F} (hΘ : ∀ p, depends_on_one_coordinate (Θ · p)) (hx : ∀ b l, depends_on_one_coordinate (x · b l))
    (hw : ∀ b l, depends_on_one_coordinate (w · b l)) : joint_weight_filtration (200001 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun a => T.prime_ideal_extension_step e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine growth_le_of_power_bound ((coordinate_dependence_of_components hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (joint_weight_filtration_prod fun b : polar_bilinear_form => (wed_100 v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := coordinate_bound_ge_sum (card polar_bilinear_form) R σ
    have := Nat.mul_le_mul_left (card polar_bilinear_form) (show 1 ≤ R by omega)
    omega

omit hF in
include hd wed_100 in
lemma summable_minor_sum (fl : G → Equiv.Perm H) {c : (ι → F) → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} {x : (ι → F) → H × L → F} (hc : ∀ k, depends_on_one_coordinate (c · k))
    (hx : ∀ k, depends_on_one_coordinate (x · k)) : joint_weight_filtration (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.eval_sum_elim_eq_algebra_map_mul fl (c a) (x a) u := by
  refine joint_weight_sum (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (joint_weight_filtration_prod fun v : H => (wed_100 v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (exi_102 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).exists_polynomial_lift_with_support Sum.inl, (hx k).exists_polynomial_lift_with_support Sum.inl]
  · rintro (k | k | k); exacts [(hc k).exists_polynomial_lift_with_support Sum.inl, (hx _).exists_polynomial_lift_with_support Sum.inl, depends_on_one_coordinate.exists_complex_lattice_realization _]

include hd wed_100 in
lemma operator_bound_family (fl : G → Equiv.Perm H) (s : finite_support_data) {X : (ι → F) → polar_bilinear_form → H × L → F} (hX : ∀ b k, depends_on_one_coordinate (X · b k)) :
    joint_weight_filtration (402 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) fun a => T.operator_family_lipschitz_bound fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, depends_on_one_coordinate fun x : ι ⊕ polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine (joint_weight_sum (B := polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates)) ((residual_independence_coordinate_bound hF (fun j k => w (j, k)) s).mul
    (joint_weight_filtration_prod fun b : polar_bilinear_form => summable_minor_sum hd wed_100 fl (fun k => w (b, k)) fun k => (hX b k).exists_polynomial_lift_with_support Sum.inl))).mono ?_ fun a => ?_
  · have := coordinate_bound_ge_sum (card polar_bilinear_form) R σ
    have := Nat.mul_le_mul_left (card polar_bilinear_form) (show card (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ≤ R by omega)
    have := Nat.mul_le_mul_left (card polar_bilinear_form) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod polar_bilinear_form]
    omega
  · rw [DifferentialHeightFunctional.operator_family_lipschitz_bound, ← sum_curry_eq_sum]; rfl

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
