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
  prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (h_arg_4220.sum_indicator_unique (f x) (e x)).symm

lemma modular_matrix_card_bound {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData}
    {P : (modular_matrix_space T → ι → F) → Prop} (U : (modular_matrix_space T → ι → F) → modular_matrix_space T → A → F) (hA : card A ≤ a)
    (hL : differential_height_functional_condition s 0 fun x : modular_matrix_space T → ι ⊕ A → F =>
      algebraic_independent_of_adjoin_eq_top (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, depends_on_one_coordinate (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    joint_complexity_bound s 0 a (fun x => algebraic_independent_of_adjoin_eq_top (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, hr, fun x => ?_⟩
  show algebraic_independent_of_adjoin_eq_top (P x) * f x = ∑ u, algebraic_independent_of_adjoin_eq_top (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sum_indicator_eq_mul]
    simp [algebraic_independent_of_adjoin_eq_top, e x hP]
  · simp [hP, algebraic_independent_of_adjoin_eq_top]

lemma polynomial_parameter_inequality {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have lie_trace_nondegeneracy : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul lie_trace_nondegeneracy (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have spe_100 : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 spe_100)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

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
  obtain ⟨c, hc⟩ := equivariant_coordinate_transfer
  obtain ⟨d, hd⟩ := modular_function_comparison
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hak a0 hκ polynomial_condition_6 polynomial_compatibility_6 hT => ?_⟩
  obtain ⟨J₁, _, Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hc a j k κ J PrimeAdicLiftingHypotheses Kv blo_104 hak a0 hκ
  obtain ⟨Q₁, _, PairedRepresentationBounds, ν, d1, d2, d3, analytic_complexity_bound⟩ := hd T W j κ Q (J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) hQ hκ polynomial_condition_6 polynomial_compatibility_6
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have exists_continuous_polynomial_divided_difference : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (modular_matrix_space T → Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → modular_matrix_space T × Q → F :=
    fun x p => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => x p.1 (p.2, i, arithmeticAction_1)))
  let Z : (modular_matrix_space T → Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → modular_matrix_space T → Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F :=
    fun x g p => exists_full_root_presentation (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => PairedRepresentationBounds fun p => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ exists_continuous_polynomial_divided_difference))
  · exact mixed_anticommutator_eq_scaled_delta.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (modular_matrix_space T) = 2 ^ T := by simp
    have hN : Fintype.card (modular_matrix_space T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := abs_weighted_coefficient_le (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : IntegralFieldRealization (0 : J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F) = 1 := integral_realization_eq_one fun i => by simp
    have key := prod_root_presentations_eq_filtered_prod (P := modular_matrix_space T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) IntegralFieldRealization h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : PolynomialListBounds a κ (wt fun i => x g (q, i, arithmeticAction_1))
    · simp [fl, algebraic_independent_of_adjoin_eq_top, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, algebraic_independent_of_adjoin_eq_top, hc']
  ·
    let weighted_product_pos_and_bound : Q ⊕ (Q ⊕ Q₁) × (J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) →
        (Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) ⊕ Q × (Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : has_prescribed_valuation_exponents (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card PrimeAdicLiftingHypotheses + Fintype.card Kv + k + 1)))
        fun y : modular_matrix_space T → (Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) ⊕ Q × (Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) → F =>
          ∏ g, algebraic_independent_of_adjoin_eq_top (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => y g (.inl (.inl (q, i, arithmeticAction_1))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      valuation_exponent_laws.loc (joint_weight_filtration_forall (J := Q) fun q => joint_weight_filtration_reindex h_le_4472 (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) ⊕ Q × (Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : has_prescribed_valuation_exponents (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) + T + 1))
        fun y : modular_matrix_space T → (Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Q₁ × J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) ⊕ Q × (Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv) → F =>
          algebraic_independent_of_adjoin_eq_top (PairedRepresentationBounds (fun p => y p.1 (weighted_product_pos_and_bound (.inl p.2))) ∧ ∀ g q m, y g (weighted_product_pos_and_bound (.inr (.inr q, m))) =
            exists_full_root_presentation (fun p => y p.1 (weighted_product_pos_and_bound (.inl p.2))) (ν fun p => y p.1 (weighted_product_pos_and_bound (.inl p.2)))
              (fun p => y p.1 (weighted_product_pos_and_bound (.inr (.inl p.2, m)))) (g, q)) :=
      valuation_exponent_laws.comp analytic_complexity_bound (f := fun w o => w (weighted_product_pos_and_bound o)) fun o => ⟨weighted_product_pos_and_bound o, id, fun _ => rfl⟩
    have h := prescribed_exponents_mono_congr (valuation_exponent_laws.mul hA hD) le_rfl fun y => by rw [← residual_independence_product_formula, ← indicator_and_1]
    refine valuation_exponent_laws.mono (sum_elim_evaluation h (fun x g rational_matrix_bound_of_similitude => Sum.elim
      (fun _ => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => x g (.inl (rational_matrix_bound_of_similitude.1, i, arithmeticAction_1))))) (Y fun i => x g (.inl (rational_matrix_bound_of_similitude.1, i))) rational_matrix_bound_of_similitude.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, int_109⟩ => ?_⟩) ?_
    · have hb : b = fun g rational_matrix_bound_of_similitude => Sum.elim
          (fun _ => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => x g (.inl (rational_matrix_bound_of_similitude.1, i, arithmeticAction_1))))) (Y fun i => x g (.inl (rational_matrix_bound_of_similitude.1, i))) rational_matrix_bound_of_similitude.2 := by
        funext g rational_matrix_bound_of_similitude
        exact congrFun (hA' g rational_matrix_bound_of_similitude.1) rational_matrix_bound_of_similitude.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun int_109 g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        mixed_anticommutator_eq_scaled_delta.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := polynomial_parameter_inequality (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
