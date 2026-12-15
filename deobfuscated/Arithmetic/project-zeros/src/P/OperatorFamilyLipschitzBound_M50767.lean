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

lemma index_weight_lt_card (j : J') : index_weight_1 j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma index_weight_injective {i j : J'} (h : index_weight_1 i = index_weight_1 j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma exists_index_weight_eq {n : ℕ} (h : n < card J') : ∃ j : J', index_weight_1 j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [index_weight_1]⟩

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
  have key : ∀ c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, lifted_test_vector cd S j (.inl true) = 1 ↔ S j := fun j => by simp [lifted_test_vector, indicator_eq_one_eq]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma selected_coordinates_agree (hS : common_zero_iff_of_span_eq S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : labeled_family_agreement (lifted_test_vector cd S) (extend_boolean_coordinates cd S) v v' ↔ ∀ j j', S j → exi_111 S j = index_weight_1 j' → v j = v' j' := by
  have act : ∀ q : Prop, (algebraic_independent_of_adjoin_eq_top q : F) = 1 → q := fun q h => by rwa [indicator_eq_one_eq] at h
  have hN : ∀ j, S j → exi_111 S j < card J' := fun j hj => (submodule_indices_lt hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, wed_100, -⟩ := H (.inl j) (show (algebraic_independent_of_adjoin_eq_top (S j) : F) = 1 from indicator_eq_one_of_true hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (exi_111 S j) = cd (index_weight_1 i) := ht
      obtain rfl : i = j' := index_weight_injective ((hcd _ (hN j hj) _ (index_weight_lt_card i) ht').symm.trans e)
      exact wed_100
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := exists_index_weight_eq (hN j hj)
      refine ⟨.inr j', show (algebraic_independent_of_adjoin_eq_top (index_weight_1 j' < common_zero_iff_of_span_eq S) : F) = 1 from indicator_eq_one_of_true (hj' ▸ submodule_indices_lt hj),
        show cd (exi_111 S j) = cd (index_weight_1 j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (exi_111 S j) = cd (exi_111 S k) := ht
        exact .inl (congrArg _ (index_eq_of_minor_eq hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (exi_111 S j) = cd (index_weight_1 k) := ht
        exact .inr (congrArg _ (index_weight_injective ((hcd _ (hN j hj) _ (index_weight_lt_card k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := exists_index_of_rank_lt_card (act (index_weight_1 j' < common_zero_iff_of_span_eq S) hi)
      refine ⟨.inl j, show (algebraic_independent_of_adjoin_eq_top (S j) : F) = 1 from indicator_eq_one_of_true hj,
        show cd (index_weight_1 j') = cd (exi_111 S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (index_weight_1 j') = cd (exi_111 S k) := ht
        exact .inr (congrArg _ (index_eq_of_minor_eq hk' hj ((hcd _ (index_weight_lt_card j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (index_weight_1 j') = cd (index_weight_1 k) := ht
        exact .inl (congrArg _ (index_weight_injective (hcd _ (index_weight_lt_card j') _ (index_weight_lt_card k) ht').symm))

lemma coordinate_selection_formula [Fintype Y] [Zero Y] (hS : common_zero_iff_of_span_eq S ≤ card J') (p : J → Y) (V : Y → DifferentialHeightData) :
    ∑ y : J' → Y, algebraic_independent_of_adjoin_eq_top (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') *
      ∏ j', (if index_weight_1 j' < common_zero_iff_of_span_eq S then V (y j') else algebraic_independent_of_adjoin_eq_top (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') ↔
      ∀ j', ∀ j, height_bound_of_cm_count S (index_weight_1 j') = some j → p j = y j' := fun y => by
    simp only [lookup_eq_some_iff_1]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, algebraic_independent_of_adjoin_eq_top (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') *
      ∏ j', (if index_weight_1 j' < common_zero_iff_of_span_eq S then V (y j') else algebraic_independent_of_adjoin_eq_top (y j' = 0)) =
      ∏ j', (algebraic_independent_of_adjoin_eq_top (∀ j, height_bound_of_cm_count S (index_weight_1 j') = some j → p j = y j') *
        (if index_weight_1 j' < common_zero_iff_of_span_eq S then V (y j') else algebraic_independent_of_adjoin_eq_top (y j' = 0))) := fun y => by
    rw [indicator_congr (hQ y), ← prod_indicator_eq_indicator_forall (fun j' => ∀ j, height_bound_of_cm_count S (index_weight_1 j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_pi_prod_eq_prod_sum (X := fun _ : J' => Y) (fun j' y => algebraic_independent_of_adjoin_eq_top (∀ j, height_bound_of_cm_count S (index_weight_1 j') = some j → p j = y) *
    (if index_weight_1 j' < common_zero_iff_of_span_eq S then V y else algebraic_independent_of_adjoin_eq_top (y = 0)))]
  rw [← prod_option_eq_of_unique_preimage (fun j' : J' => height_bound_of_cm_count S (index_weight_1 j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : height_bound_of_cm_count S (index_weight_1 j') with _ | j
    · have hc : ¬ index_weight_1 j' < common_zero_iff_of_span_eq S := not_lt.2 (index_eq_none_iff.1 hn)
      simp [hc, indep_congr_1]
    · obtain ⟨hj, e⟩ := lookup_eq_some_iff_1.1 hn
      have hc : index_weight_1 j' < common_zero_iff_of_span_eq S := e ▸ submodule_indices_lt hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, sum_indicator_unique, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := exists_index_weight_eq ((submodule_indices_lt hS').trans_le hS)
    refine ⟨j', lookup_eq_some_iff_1.2 ⟨hS', hj'.symm⟩, fun i hi => index_weight_injective ((lookup_eq_some_iff_1.1 hi).2.symm.trans hj'.symm)⟩

def specialized_height_data (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) (a : F) (p : P → F) (w : W₀ → F) : DifferentialHeightData :=
  if a = 1 then algebraic_independent_of_adjoin_eq_top (w = 0) else GradedDomain (Sum.elim p w)
def specialize_height_data (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) (a : F) (p : P → F) (w : W₀ → F) : DifferentialHeightData :=
  if a = 1 then GradedDomain (Sum.elim p w) else algebraic_independent_of_adjoin_eq_top (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype PrimeAdicLiftingHypotheses]

lemma indicator_weighted_sum_true (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) {E : (W₀ → F) → DifferentialHeightData} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, specialized_height_data GradedDomain (algebraic_independent_of_adjoin_eq_top s) p w * E w = if s then 1 else ∑ w, GradedDomain (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [specialized_height_data, hs, sum_indicator_eq_mul, h]
  · simp [specialized_height_data, hs]
lemma indicator_weighted_sum_false (GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData) {E : (W₀ → F) → DifferentialHeightData} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, specialize_height_data GradedDomain (algebraic_independent_of_adjoin_eq_top s) p w * E w = if s then ∑ w, GradedDomain (Sum.elim p w) * E w else algebraic_independent_of_adjoin_eq_top (p = 0) := by
  by_cases hs : s
  · simp [specialize_height_data, hs]
  · rw [indicator_eq_zero_of_not hs]
    simp only [specialize_height_data, hs, zero_ne_one, ↓reduceIte, ← indicator_mul_indicator, mul_assoc]
    rw [← Finset.mul_sum, sum_indicator_eq_mul, h, mul_one]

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
  classical
  have h_exists_73 : ∀ (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (c' : J' → Bool ⊕ PrimeAdicLiftingHypotheses → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), operator_family_lipschitz_bound cd R₀ R₁ S p c c' y w w' = algebraic_independent_of_adjoin_eq_top (c = lifted_test_vector cd S) * algebraic_independent_of_adjoin_eq_top (c' = extend_boolean_coordinates cd S) *
      ((∏ j, specialized_height_data R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', specialize_height_data R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility cd c c') * algebraic_independent_of_adjoin_eq_top (∀ j, c j (.inl true) = 1 ↔ S j) = (algebraic_independent_of_adjoin_eq_top (c = lifted_test_vector cd S) * algebraic_independent_of_adjoin_eq_top (c' = extend_boolean_coordinates cd S) : DifferentialHeightData) := by
      rw [indicator_mul_indicator, indicator_congr (boolean_encoding_iff c c'), ← indicator_mul_indicator]
    rw [operator_family_lipschitz_bound, Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall, ← key]
    ring
  rw [Finset.sum_eq_single (lifted_test_vector cd S) (fun c _ hc => by simp [h_exists_73, hc]) (by simp),
    Finset.sum_eq_single (extend_boolean_coordinates cd S) (fun c _ hc => by simp [h_exists_73, hc]) (by simp)]
  simp only [h_exists_73, indicator_congr (selected_coordinates_agree hS hcd _ _), hp.eq_iff, indicator_true, one_mul]
  simp only [lifted_test_vector, extend_boolean_coordinates, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, algebraic_independent_of_adjoin_eq_top (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') *
          ((∏ j, ∑ x, specialized_height_data R₀ (algebraic_independent_of_adjoin_eq_top (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, specialize_height_data R₁ (algebraic_independent_of_adjoin_eq_top (index_weight_1 j' < common_zero_iff_of_span_eq S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sum_pi_prod_eq_prod_sum (X := fun _ : J => W₀ → F) (fun j x => specialized_height_data R₀ (algebraic_independent_of_adjoin_eq_top (S j)) (p j) x * E₀ x),
          ← sum_pi_prod_eq_prod_sum (X := fun _ : J' => W₁ → F) (fun j' x => specialize_height_data R₁ (algebraic_independent_of_adjoin_eq_top (index_weight_1 j' < common_zero_iff_of_span_eq S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, algebraic_independent_of_adjoin_eq_top (∀ j j', S j → exi_111 S j = index_weight_1 j' → p j = y j') *
          ∏ j', (if index_weight_1 j' < common_zero_iff_of_span_eq S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else algebraic_independent_of_adjoin_eq_top (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [indicator_weighted_sum_true R₀ h₀, indicator_weighted_sum_false R₁ h₁]
      ring
    _ = _ := by
      have hs := coordinate_selection_formula (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end FiniteElimination
end
end Ari_102.PolynomialEliminationData
