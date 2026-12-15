module

public import P.BoundedLieFiltration_M72781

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

variable {H G polar_bilinear_form NormalizedWeightCoordinates L Y P : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def exi_102 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure DifferentialHeightFunctional (H G NormalizedWeightCoordinates L Y : Type) where
  converges_adically : ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ H × L → F) → DifferentialHeightData
  lift_residue_array : H → ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ L ⊕ (Bool × G) × Y → F) → DifferentialHeightData
  good : ∀ c y, c fail ≠ 1 → converges_adically (Sum.elim c y) = 1

variable (T : DifferentialHeightFunctional H G NormalizedWeightCoordinates L Y) (fl : G → Equiv.Perm H)

def DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul (c : BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (x : H × L → F) (u : (H × G) × Y → F) : DifferentialHeightData :=
  T.converges_adically (Sum.elim c x) * ∏ v, T.lift_residue_array v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (exi_102 fl v p.1, p.2)))
def DifferentialHeightFunctional.operator_family_lipschitz_bound (κ : ℕ) (s : finite_support_data) (X : polar_bilinear_form → H × L → F) : DifferentialHeightData :=
  ∑ c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F, algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ s c) * ∏ b, ∑ u, T.eval_sum_elim_eq_algebra_map_mul fl (c b) (X b) u

def DifferentialHeightFunctional.admissible_ray_of_local_bounds (c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F) (sl : Fin (2 * κ) → H × L → F) : DifferentialHeightData :=
  ∑ y : polar_bilinear_form × H × L → F, algebraic_independent_of_adjoin_eq_top ((∀ q : polar_bilinear_form × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = lie_word_functional_of_card_bound (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.converges_adically (Sum.elim (c b) fun p => y (b, p))

lemma DifferentialHeightFunctional.admissible_ray_of_bounded_coefficients {c : polar_bilinear_form → BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (h : bounded_coefficient_condition κ none c) (X : polar_bilinear_form → H × L → F) :
    T.admissible_ray_of_local_bounds (κ := κ) c (fun i => lie_word_functional_of_card_bound (fun b => c b fail = 1) X i) = ∏ b, T.converges_adically (Sum.elim (c b) (X b)) := by
  let := Val.aeval_zero_of_universal_vanishing
  let y₀ : polar_bilinear_form × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : polar_bilinear_form × H × L → F, ((∀ q : polar_bilinear_form × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      lie_word_functional_of_card_bound (fun b => c b fail = 1) X i = lie_word_functional_of_card_bound (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : exi_111 (fun b => c b fail = 1) q.1 < 2 * κ :=
          (submodule_indices_lt (S := fun b => c b fail = 1) hq).trans_le (by convert h.card_failure_support_le)
        have := h2 ⟨_, hlt⟩
        rw [functional_apply_of_mem (S := fun b => c b fail = 1) hq, functional_apply_of_mem (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold lie_word_functional_of_card_bound
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [DifferentialHeightFunctional.admissible_ray_of_local_bounds, key, sum_indicator_eq_mul]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev FiniteAdditiveEncoding (κ : ℕ) (H polar_bilinear_form NormalizedWeightCoordinates L P : Type) := polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates L P)
def DifferentialHeightFunctional.coordinate_derivative_of_simple_root (Θ : P → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none fun b k => Θ (e (.inl (b, k)))) *
    T.admissible_ray_of_local_bounds (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def DifferentialHeightFunctional.prime_ideal_extension_step (v : H) (Θ : P → F) (x : polar_bilinear_form → L → F) (w : polar_bilinear_form → (Bool × G) × Y → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = lie_word_functional_of_card_bound (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.lift_residue_array v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma DifferentialHeightFunctional.ring (X : polar_bilinear_form → H × L → F) :
    ∑ u : polar_bilinear_form → (H × G) × Y → F, ∑ Θ : P → F, T.coordinate_derivative_of_simple_root e Θ *
      ∏ v, T.prime_ideal_extension_step e v Θ (fun b l => X b (v, l)) (fun b p => u b (exi_102 fl v p.1, p.2)) = T.operator_family_lipschitz_bound fl κ none X := by
  rw [sum_comm]
  let Φ : (polar_bilinear_form × (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ Fin (2 * κ) × H × L → F) → DifferentialHeightData := fun a =>
    algebraic_independent_of_adjoin_eq_top (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = lie_word_functional_of_card_bound (fun b => a (.inl (b, fail)) = 1) X i) *
      (algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none fun b k => a (.inl (b, k))) * T.admissible_ray_of_local_bounds (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : polar_bilinear_form → (H × G) × Y → F, ∏ b, ∏ v, T.lift_residue_array v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (exi_102 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : polar_bilinear_form → (H × G) × Y → F, T.coordinate_derivative_of_simple_root e Θ *
      ∏ v, T.prime_ideal_extension_step e v Θ (fun b l => X b (v, l)) (fun b p => u b (exi_102 fl v p.1, p.2)) =
      algebraic_independent_of_adjoin_eq_top (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [DifferentialHeightFunctional.coordinate_derivative_of_simple_root, DifferentialHeightFunctional.prime_ideal_extension_step, Φ, prod_mul_distrib, prod_indicator_eq_indicator_forall, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, indicator_congr (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = lie_word_functional_of_card_bound (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : polar_bilinear_form → Prop) i v l, lie_word_functional_of_card_bound S (fun b l => X b (v, l)) i l = lie_word_functional_of_card_bound S X i (v, l) := fun S i v l => by
        unfold lie_word_functional_of_card_bound; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_extend_relation_terms 0 e e.injective Φ, sum_pi_sum_type_mul, DifferentialHeightFunctional.operator_family_lipschitz_bound, ← sum_curry_eq_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_curry_eq_sum fun sl : Fin (2 * κ) → H × L → F => algebraic_independent_of_adjoin_eq_top (∀ i : Fin (2 * κ), sl i =
    lie_word_functional_of_card_bound (fun b => c (b, fail) = 1) X i) * (algebraic_independent_of_adjoin_eq_top (bounded_coefficient_condition κ none fun b k => c (b, k)) * T.admissible_ray_of_local_bounds (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => lie_word_functional_of_card_bound (fun b => c (b, fail) = 1) X i), sum_indicator_eq_mul]
  by_cases hc : bounded_coefficient_condition κ none fun b k => c (b, k)
  · rw [T.admissible_ray_of_bounded_coefficients hc, mul_assoc, sum_pi_prod_eq_prod_sum fun b (u : (H × G) × Y → F) => ∏ v, T.lift_residue_array v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (exi_102 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul, mul_sum]
  · simp only [indicator_eq_zero_of_not hc, zero_mul]

def LocalSiegelChart (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma siegel_chart_product_identity {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : LocalSiegelChart fl) (i₀ : G) (f : H → Z → DifferentialHeightData) :
    ∑ θ : H × G → Z, ∏ v, (algebraic_independent_of_adjoin_eq_top (∀ p, θ (exi_102 fl v p) = θ (exi_102 fl v (false, i₀))) * f v (θ (exi_102 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra eva_108
  have h1 : ∀ v p, θ (exi_102 fl v p) = θ (v, i₀) := fun v =>
    of_indicator_ne_zero (left_ne_zero_of_mul fun h0 => eva_108 (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [exi_102, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
