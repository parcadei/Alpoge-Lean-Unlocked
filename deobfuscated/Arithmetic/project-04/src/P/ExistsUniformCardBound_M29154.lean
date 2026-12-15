module

public import P.GenericPointDegreeComparison_M58773
public import P.ArithmeticAction_M92676

@[expose] public section

namespace Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

lemma sum_elim_evaluation {T s : ℕ} {ι B : Type} [Fintype B] {p : (modular_matrix_space T → ι ⊕ B → F) → Prop} {q : (modular_matrix_space T → ι → F) → Prop}
    (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (modular_matrix_space T → ι → F) → modular_matrix_space T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : has_prescribed_valuation_exponents (card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (PolynomialEliminationData.h_arg_4220.sum_indicator_unique _ (e x)).symm

lemma modular_matrix_card_bound {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData}
    {P : (modular_matrix_space T → ι → F) → Prop} (U : (modular_matrix_space T → ι → F) → modular_matrix_space T → A → F) (hA : card A ≤ a)
    (hL : differential_height_functional_condition s 0 fun x : modular_matrix_space T → ι ⊕ A → F =>
      algebraic_independent_of_adjoin_eq_top (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, depends_on_one_coordinate (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    joint_complexity_bound s 0 a (fun x => algebraic_independent_of_adjoin_eq_top (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, indicator_and_1, mul_assoc, ← mul_sum]
  rw [sum_indicator_eq_mul (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [indicator_eq_zero_of_not h, zero_mul, zero_mul]

lemma polynomial_parameter_inequality {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have transpose_mul_form_eq_form_mul : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (transpose_mul_form_eq_form_mul 1 (by omega)))))
  have abv_100 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma exists_uniform_card_bound : ∃ c, ∀ (T W a j k κ : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card PrimeAdicLiftingHypotheses + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (Num_100 : (modular_matrix_space T × Q × J → F) → Prop)
      (Z : (modular_matrix_space T → Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → modular_matrix_space T → Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Num_100 S) ∧
      (∀ x, Num_100 (fun p => x p.1 (p.2.1, p.2.2, arithmeticAction_1)) → modular_differential_height (Z x) =
        ∏ g, ∏ q, if PolynomialListBounds a κ (wt fun i => x g (q, i, arithmeticAction_1)) then IntegralFieldRealization fun p => x g (q, p) else 1) ∧
      has_prescribed_valuation_exponents (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1))
        fun x : modular_matrix_space T → Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F =>
          algebraic_independent_of_adjoin_eq_top (Num_100 (fun p => x p.1 (.inl (p.2.1, p.2.2, arithmeticAction_1))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := equivariant_coordinate_transfer
  obtain ⟨d, D⟩ := modular_function_comparison
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := H a j k κ J PrimeAdicLiftingHypotheses Kv blo_104 hk a0 hκ
  obtain ⟨Q₁, _, PairedRepresentationBounds, ν, d1, d2, d3, analytic_complexity_bound⟩ := D T W j κ Q (J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) hQ hκ hW hW'
  let fl : (modular_matrix_space T × Q × J → F) → modular_matrix_space T × Q → F := fun S p => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (modular_matrix_space T → Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → modular_matrix_space T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, arithmeticAction_1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => PairedRepresentationBounds (fl S),
    fun x g p => exists_full_root_presentation (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), mixed_anticommutator_eq_scaled_delta.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact abs_weighted_coefficient_le a0 (by simpa [mul_comm] using hQ) S h
  · rw [modular_differential_height, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_root_presentations_eq_filtered_prod (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) IntegralFieldRealization (integral_realization_eq_one fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : PolynomialListBounds a κ (wt fun i => x r.1 (r.2, i, arithmeticAction_1))
    · rw [ite_eq_left q, ite_eq_left (indicator_eq_one_of_true q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (indicator_eq_one_iff_2.1 o)]
  refine exists_nonzero_twisted_power_sum.mono (sum_elim_evaluation (B := Q × (Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv)) (prescribed_exponents_mono_congr (real_matrix_map_mul (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_forall fun q : Q =>
    joint_weight_filtration_reindex h_le_4472 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (prescribed_exponents_comp_coordinatewise (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) analytic_complexity_bound ?_)) le_rfl
      fun x => by rw [prod_indicator_eq_indicator_forall, indicator_mul_indicator])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .exists_complex_lattice_realization _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (Equ_100 PrimeAdicLiftingHypotheses Kv) = 2 + (card PrimeAdicLiftingHypotheses + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact polynomial_parameter_inequality hQ (mixed_anticommutator_eq_scaled_delta.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
