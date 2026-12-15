module

public import P.ArithmeticAction_M54149

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace PermutationTripleEncoding
variable (C : PermutationTripleEncoding π)
def bool_pair_map (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev SubmoduleLimitModel := {p : J × Bool // ¬ C.transformed_chart_value p.2 p.1}
lemma bool_pair_fixed_iff (p : J × Bool) : C.bool_pair_map p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [bool_pair_map, Prod.ext_iff]
lemma bool_pair_map_involutive (p : J × Bool) : C.bool_pair_map (C.bool_pair_map p) = p := by
  simp [bool_pair_map, C.inv]
lemma conjugate_dual_list_criterion (p : J × Bool) : C.bool_pair_map (C.bool_pair_map p) = p ∧ (C.bool_pair_map p = p → ¬ C.transformed_chart_value p.2 p.1) ∧
    (C.bool_pair_map p ≠ p → (¬ C.transformed_chart_value (C.bool_pair_map p).2 (C.bool_pair_map p).1 ↔ ¬ ¬ C.transformed_chart_value p.2 p.1)) := by
  exact ⟨C.bool_pair_map_involutive p, fun e r => C.action_ne_self r ((C.bool_pair_fixed_iff p).1 e),
    fun n => not_congr (C.transformed_chart_involution_iff_not (mt (C.bool_pair_fixed_iff p).2 n))⟩
def rep (p : J × Bool) : C.SubmoduleLimitModel :=
  if h : C.transformed_chart_value p.2 p.1 then ⟨C.bool_pair_map p, fun t => (C.transformed_chart_involution_iff_not (C.action_ne_self h)).1 t h⟩ else ⟨p, h⟩
lemma rep_val (r : C.SubmoduleLimitModel) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma rep_bool_pair_map (p : J × Bool) : C.rep (C.bool_pair_map p) = C.rep p := by
  by_cases e : C.bool_pair_map p = p
  · rw [e]
  have t := C.transformed_chart_involution_iff_not (mt (C.bool_pair_fixed_iff p).2 e)
  unfold rep
  by_cases r : C.transformed_chart_value p.2 p.1 <;> simp_all [PermutationTripleEncoding.bool_pair_map, C.inv]
lemma rep_eq_or_bool_pair_map (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.bool_pair_map p := by
  unfold rep; split_ifs <;> simp

lemma sum_invariant_eq_sum_representatives {V : Type} [Fintype V] (G : (J × Bool → V) → DifferentialHeightData) :
    ∑ m : J × Bool → V, algebraic_independent_of_adjoin_eq_top (∀ p, m p = m (C.bool_pair_map p)) * G m =
      ∑ μ : C.SubmoduleLimitModel → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.rep_val] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.rep_bool_pair_map]).symm
  rw [indicator_eq_zero_of_not fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.rep_eq_or_bool_pair_map p with e | e <;> simp [e, ← hs]
end PermutationTripleEncoding

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (weighted_index_family R w ⊕ Bool × L → F) → DifferentialHeightData) (c : J → Option (Bool × Fin τ) → F)

def operator_family_lipschitz_bound (x : J × Bool × L → F) (y : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F) : DifferentialHeightData :=
  ∏ j, Non_101 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def mul_vec_mem_ideal (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def PermutationTripleEncoding.height_estimate_of_quartic_duplication (C : PermutationTripleEncoding π) (m : J × Bool → weighted_index_family R w → F) : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F :=
  relation_generator_set e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def PermutationTripleEncoding.field_range_le_of_ratios_generate (C : PermutationTripleEncoding π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : weighted_index_family R w → F) : DifferentialHeightData :=
  if C.bool_pair_map r = r then algebraic_independent_of_adjoin_eq_top (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.bool_pair_map r) r)))

def finite_family_condition_6 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inactive_block_exponent_eq_zero (h2 : finite_family_condition_6 A) {g g' m x} (h : exists_uniform_homogeneous_map_bound A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (eq_zero_or_one_2 _).resolve_right t
  unfold exists_uniform_homogeneous_map_bound at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(of_indicator_ne_zero h).1]; rfl

lemma chart_local_index_condition (hk : card J ≤ 2 ^ k) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (y : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F)
    (m : J → Bool × weighted_index_family R w → F) :
    (∀ j, weighted_block_relation_1 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = relation_generator_set e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.level_coordinate_eq hk j _)] using (C.scaled_pair_sum C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [PermutationTripleEncoding.u, this]

theorem addition_formula_derivatives (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (x y) :
    operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y = ∑ v, ∑ m : J × Bool → weighted_index_family R w → F, algebraic_independent_of_adjoin_eq_top (∀ p, m p = m (C.bool_pair_map p)) *
      (algebraic_independent_of_adjoin_eq_top (y = C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m) *
        ∏ p, exists_uniform_homogeneous_map_bound A (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 p.1)) (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 (C.σ p.2 p.1))) (m p) (mul_vec_mem_ideal x v p)) := by
  simp only [operator_family_lipschitz_bound, Non_101, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_curry_eq_sum]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [sum_function_uncurry]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [prime_ideal_extension_step, prod_mul_distrib, prod_indicator_eq_indicator_forall, Sum.elim_inl, Sum.elim_inr, C.transformed_chart_cond hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, mul_vec_mem_ideal, PermutationTripleEncoding.height_estimate_of_quartic_duplication]
    rw [indicator_congr (chart_local_index_condition e₁ e₂ e₃ hk h C y _),
      mul_comm (algebraic_independent_of_adjoin_eq_top (∀ p : J × Bool, m p = m (C.bool_pair_map p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [of_indicator_ne_zero (left_ne_zero_of_mul z), relation_generator_indicator e₁ e₂ e₃ hk h C _ fun s j i l t => inactive_block_exponent_eq_zero h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact indicator_congr ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => of_indicator_ne_zero (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = relation_generator_set e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (signed_level_set_dichotomy e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma chart_product_reindex (C : PermutationTripleEncoding π) (μ : C.SubmoduleLimitModel → weighted_index_family R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, exists_uniform_homogeneous_map_bound A (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 p.1)) (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.SubmoduleLimitModel, C.field_range_le_of_ratios_generate A X r (μ r) := by
  rw [prod_pair C.conjugate_dual_list_criterion]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_bool_pair_map, C.rep_val]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.bool_pair_map r.1 = r.1
  · simp [exists_uniform_homogeneous_map_bound, PermutationTripleEncoding.field_range_le_of_ratios_generate, e, (C.bool_pair_fixed_iff _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.bool_pair_fixed_iff _).2 e
    simp [exists_uniform_homogeneous_map_bound, PermutationTripleEncoding.field_range_le_of_ratios_generate, PermutationTripleEncoding.bool_pair_map, e', r.2, z, C.transformed_chart_involution_iff_not e', C.inv, Prod.ext_iff, mul_comm]

theorem sum_field_realizations (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (x)
    (G : ((J × EvenHeightInequalities R) × differential_growth_estimate R τ w → F) → DifferentialHeightData) : ∑ y, G y * (operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y) =
      ∑ v, ∑ μ : C.SubmoduleLimitModel → weighted_index_family R w → F, G (C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.SubmoduleLimitModel, C.field_range_le_of_ratios_generate A (mul_vec_mem_ideal x v) r (μ r) := by
  simp only [addition_formula_derivatives e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (algebraic_independent_of_adjoin_eq_top (_ = _)), sum_indicator_eq_mul]
  simp only [mul_left_comm (G _), C.sum_invariant_eq_sum_representatives, chart_product_reindex]

lemma exists_invariant_height_representation (hk : card J ≤ 2 ^ k) (h2 : finite_family_condition_6 A) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {x y}
    (n : operator_family_lipschitz_bound e₁ e₂ e₃ A c x y * IntegralFieldRealization y ≠ 0) :
    ∃ m : J × Bool → weighted_index_family R w → F, (∀ p, m p = m (C.bool_pair_map p)) ∧ y = C.height_estimate_of_quartic_duplication e₁ e₂ e₃ c m := by
  rw [addition_formula_derivatives e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul n), of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma mul_vec_bool_pair_compatibility (C : PermutationTripleEncoding π) (x : J × Bool × L → F) :
    (algebraic_independent_of_adjoin_eq_top (∀ y i, x (y, false, i) = x (π y, true, i)) : DifferentialHeightData) =
      ∑ v, algebraic_independent_of_adjoin_eq_top (∀ p i, mul_vec_mem_ideal x v p (false, i) = mul_vec_mem_ideal x v (C.bool_pair_map p) (true, i)) := by
  refine (sum_indicator_eq_indicator (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [mul_vec_mem_ideal, PermutationTripleEncoding.bool_pair_map, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [mul_vec_mem_ideal, PermutationTripleEncoding.bool_pair_map, C.inv, H, ← C.comp]
  · simpa [mul_vec_mem_ideal, PermutationTripleEncoding.bool_pair_map, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
