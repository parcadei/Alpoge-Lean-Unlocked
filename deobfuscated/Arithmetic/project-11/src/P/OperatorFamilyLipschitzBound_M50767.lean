module

public import P.FermionicVacuumRelations_M55193
public import P.ControlledDifferential_M72641

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteElimination
variable [Val] {J J' PrimeAdicLiftingHypotheses P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def index_weight_1 (j : J') : ℕ := Fintype.equivFin J' j

lemma index_weight_lt_card (j : J') : index_weight_1 j < card J' := (Fintype.equivFin J' j).2
lemma index_weight_injective {i j : J'} (h : index_weight_1 i = index_weight_1 j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_index_weight_eq {n : ℕ} (h : n < card J') : ∃ j : J', index_weight_1 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [index_weight_1]⟩

def lifted_test_vector (cd : ℕ → PrimeAdicLiftingHypotheses → F) (S : J → Prop) (j : J) : Bool ⊕ PrimeAdicLiftingHypotheses → F :=
  Sum.elim (fun b => cond b (algebraic_independent_of_adjoin_eq_top (S j)) 0) (cd (exi_111 S j))
def extend_boolean_coordinates (cd : ℕ → PrimeAdicLiftingHypotheses → F) (S : J → Prop) (j : J') : Bool ⊕ PrimeAdicLiftingHypotheses → F :=
  Sum.elim (fun b => cond b (algebraic_independent_of_adjoin_eq_top (index_weight_1 j < common_zero_iff_of_span_eq S)) 1) (cd (index_weight_1 j))
def adic_lift_compatibility (cd : ℕ → PrimeAdicLiftingHypotheses → F) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) : Prop :=
  c = lifted_test_vector cd (fun j => c j (.inl true) = 1) ∧ c' = extend_boolean_coordinates cd fun j => c j (.inl true) = 1
def labeled_family_agreement (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) (v : J → Y) (v' : J' → Y) : Prop :=
  tagged_family_compatible (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → PrimeAdicLiftingHypotheses → F} {S : J → Prop}

lemma boolean_encoding_iff (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) :
    adic_lift_compatibility cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = lifted_test_vector cd S ∧ c' = extend_boolean_coordinates cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [adic_lift_compatibility, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, lifted_test_vector cd S j (.inl true) = 1 ↔ S j := fun j => indicator_eq_one_iff_2
    exact ⟨by rw [adic_lift_compatibility, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma selected_coordinates_agree (hS : common_zero_iff_of_span_eq S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : labeled_family_agreement (lifted_test_vector cd S) (extend_boolean_coordinates cd S) v v' ↔ ∀ j j', S j → exi_111 S j = index_weight_1 j' → v j = v' j' := by
  have lt : ∀ j, S j → exi_111 S j < card J' := fun j h => (submodule_indices_lt h).trans_le hS
  simp only [labeled_family_agreement, tagged_family_compatible, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, lifted_test_vector, extend_boolean_coordinates, cond, indicator_eq_one_iff_2]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ submodule_indices_lt a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := exists_index_weight_eq (lt j a)
      refine .inr ⟨j', e ▸ submodule_indices_lt a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (index_eq_of_minor_eq b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (index_weight_injective ((hcd _ (lt j a) _ (index_weight_lt_card i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := exists_index_of_rank_lt_card a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (index_eq_of_minor_eq b' b ((hcd _ (index_weight_lt_card j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (index_weight_injective (hcd _ (index_weight_lt_card j') _ (index_weight_lt_card i) t).symm))

lemma coordinate_selection_formula [Fintype Y] [Zero Y] (hS : common_zero_iff_of_span_eq S ≤ card J') (p : J → Y) (V : Y → DifferentialHeightData) :
    ∑ y : J' → Y, algebraic_independent_of_adjoin_eq_top (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') *
      ∏ j', (if index_weight_1 j' < common_zero_iff_of_span_eq S then V (y j') else algebraic_independent_of_adjoin_eq_top (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, algebraic_independent_of_adjoin_eq_top (∀ j, S j → exi_111 S j = index_weight_1 j' → p j = v) *
      (if index_weight_1 j' < common_zero_iff_of_span_eq S then V v else algebraic_independent_of_adjoin_eq_top (v = 0)) =
      (height_bound_of_cm_count S (index_weight_1 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : height_bound_of_cm_count S (index_weight_1 j') with _ | j
    · have h := index_eq_none_iff.1 e
      have : ∀ v, ∀ j, S j → exi_111 S j = index_weight_1 j' → p j = v := fun v j a b => absurd (submodule_indices_lt a) (b ▸ h.not_gt)
      simpa [indicator_eq_one_of_true (this _), h.not_gt] using sum_indicator_eq_mul (K := DifferentialHeightData) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := lookup_eq_some_iff_1.1 e
      have : ∀ v, (∀ i, S i → exi_111 S i = index_weight_1 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [index_eq_of_minor_eq a' a (b'.trans b.symm)]⟩
      have l : index_weight_1 j' < common_zero_iff_of_span_eq S := b ▸ submodule_indices_lt a
      simp [this, l, a]
  rw [← prod_option_eq_of_unique_preimage (fun j' : J' => height_bound_of_cm_count S (index_weight_1 j')) _ fun j h => ?_]
  · simp only [← one, ← sum_pi_prod_eq_prod_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, indicator_congr forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := exists_index_weight_eq ((submodule_indices_lt a).trans_le hS)
    exact ⟨j', lookup_eq_some_iff_1.2 ⟨a, e.symm⟩, fun i q => index_weight_injective ((lookup_eq_some_iff_1.1 q).2.symm.trans e.symm)⟩

def specialized_height_data (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) (a : F) (p : P → F) (w : W₀ → F) : DifferentialHeightData :=
  if a = 1 then algebraic_independent_of_adjoin_eq_top (w = 0) else GradedDomain (Sum.elim p w)
def specialize_height_data (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) (a : F) (p : P → F) (w : W₀ → F) : DifferentialHeightData :=
  if a = 1 then GradedDomain (Sum.elim p w) else algebraic_independent_of_adjoin_eq_top (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype PrimeAdicLiftingHypotheses]

lemma indicator_weighted_sum_true (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) {E : (W₀ → F) → DifferentialHeightData} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, specialized_height_data GradedDomain (algebraic_independent_of_adjoin_eq_top s) p w * E w = if s then 1 else ∑ w, GradedDomain (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [specialized_height_data, a, h]
lemma indicator_weighted_sum_false (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) {E : (W₀ → F) → DifferentialHeightData} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, specialize_height_data GradedDomain (algebraic_independent_of_adjoin_eq_top s) p w * E w = if s then ∑ w, GradedDomain (Sum.elim p w) * E w else algebraic_independent_of_adjoin_eq_top (p = 0) := by
  by_cases a : s
  · simp [specialize_height_data, a]
  · by_cases b : p = 0 <;> simp [specialize_height_data, a, b, h]

def operator_family_lipschitz_bound (cd : ℕ → PrimeAdicLiftingHypotheses → F) (R₀ : (P ⊕ W₀ → F) → DifferentialHeightData) (R₁ : (P ⊕ W₁ → F) → DifferentialHeightData) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility cd c c') * ((∏ j, algebraic_independent_of_adjoin_eq_top (c j (.inl true) = 1 ↔ S j) * specialized_height_data R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', specialize_height_data R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem height_data_product (hS : common_zero_iff_of_span_eq S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → DifferentialHeightData) (R₁ : (P ⊕ W₁ → F) → DifferentialHeightData) {E₀ : (W₀ → F) → DifferentialHeightData} {E₁ : (W₁ → F) → DifferentialHeightData} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {modular_coordinate_value : (P → F) → Y} (hp : modular_coordinate_value.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F, ∑ y, ∑ w, ∑ w', operator_family_lipschitz_bound cd R₀ R₁ S p c c' y w w' *
      (algebraic_independent_of_adjoin_eq_top (labeled_family_agreement c c' (fun j => modular_coordinate_value (p j)) fun j => modular_coordinate_value (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) y w w', operator_family_lipschitz_bound cd R₀ R₁ S p c c' y w w' *
      (algebraic_independent_of_adjoin_eq_top (labeled_family_agreement c c' (fun j => modular_coordinate_value (p j)) fun j => modular_coordinate_value (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      algebraic_independent_of_adjoin_eq_top (c = lifted_test_vector cd S) * (algebraic_independent_of_adjoin_eq_top (c' = extend_boolean_coordinates cd S) * (algebraic_independent_of_adjoin_eq_top (labeled_family_agreement c c' (fun j => modular_coordinate_value (p j)) fun j => modular_coordinate_value (y j)) *
        ((∏ j, specialized_height_data R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, specialize_height_data R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (algebraic_independent_of_adjoin_eq_top (c = _)), indicator_mul_indicator, ← indicator_congr (boolean_encoding_iff c c'), ← indicator_mul_indicator]
    simp only [operator_family_lipschitz_bound, prod_mul_distrib, prod_indicator_eq_indicator_forall]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_indicator_eq_mul]
  rw [sum_pi_prod_eq_prod_sum fun j w => specialized_height_data R₀ (lifted_test_vector cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_pi_prod_eq_prod_sum fun j w => specialize_height_data R₁ (extend_boolean_coordinates cd S j (.inl true)) (y j) w * E₁ w]
  simp only [selected_coordinates_agree hS hcd, hp.eq_iff, lifted_test_vector, extend_boolean_coordinates, Sum.elim_inl, cond, indicator_weighted_sum_true _ h₀, indicator_weighted_sum_false _ h₁,
    mul_left_comm (algebraic_independent_of_adjoin_eq_top _), ← mul_sum]
  rw [coordinate_selection_formula hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end FiniteElimination
end
end Ari_102.PolynomialEliminationData
