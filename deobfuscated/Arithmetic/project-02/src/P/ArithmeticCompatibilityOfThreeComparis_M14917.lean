module

public import P.TraceSquareRealLe_M49497

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev arithmetic_compatibility_of_three_comparisons (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev PrimitiveIdempotentData (x : ℕ) := Bool × Fin (x + 2)
abbrev CompatibleLevelCorrespondences (x : ℕ) := arithmetic_compatibility_of_three_comparisons x ⊕ PrimitiveIdempotentData x
abbrev period_block_projection (x w : ℕ) := CompatibleLevelCorrespondences x ⊕ arithmetic_compatibility_of_three_comparisons x × Fin w
abbrev finite_window (x w : ℕ) := Bool → (period_block_projection x w ⊕ (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) ⊕ Bool × BranchedFiberData x w → F) → DifferentialHeightData
abbrev weighted_index_family (J T : Type) (x w : ℕ) := (J × finite_index_bound_2 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev finite_index_family_3 (J PrimeAdicLiftingHypotheses T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ J × BranchedFiberData c w) ⊕ weighted_index_family J T x w → F) → DifferentialHeightData

variable {x w : ℕ} {J PrimeAdicLiftingHypotheses T L : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T] [Fintype L]
  (A : finite_window x w) (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F)

def LevelCorrespondenceLifting (t : Bool × L → F) : DifferentialHeightData := algebraic_independent_of_adjoin_eq_top (∀ k, t (false, k) = t (true, k))
def arithmetic_analytic_parametrization_base_change (b : J → F) (p : J × (Bool ⊕ PrimeAdicLiftingHypotheses)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def auxiliary_quartic_bounds (u : J → period_block_projection x w → F) (o : Option (arithmetic_compatibility_of_three_comparisons x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend exists_unique_adic_variable_lift (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def exists_scaled_comparison_maps (c : Bool ⊕ PrimeAdicLiftingHypotheses → F) (u : period_block_projection x w → F) (σ : HomogeneousMonomialCircuit x w → F) (y : BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * LevelCorrespondenceLifting t
  else algebraic_independent_of_adjoin_eq_top (u = 0 ∧ σ = 0) * LevelCorrespondenceLifting t
def trdeg_of_independent_coordinate_polynomials (m : J → CompatibleLevelCorrespondences x → F) (σ : J → HomogeneousMonomialCircuit x w → F) (κ : PrimitiveIdempotentData x) (y : weighted_index_family J T x w → F) : DifferentialHeightData :=
  CompatibleTorsionAction κ.2 (Sum.elim (Sum.elim (arithmetic_analytic_parametrization_base_change c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def bool_pair_map : J → J := (exi_104 c).choose
def SubmoduleLimitModel (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def coefficient_order_condition : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ wed_100 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * wed_100 a
def relation_supported_on : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def level_correspondence_condition (act : F) (m : CompatibleLevelCorrespondences x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  wed_100 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * wed_100 fun r => m (.inl r)

lemma cast_mul_eq_one {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma positive_trace_bool_pair (h : lifting_coefficient_condition c) : PositiveTraceInvolution c (bool_pair_map c) := (exi_104 c).choose_spec h

variable {A c} {π : J → J}
lemma permutation_label_dichotomy (h : PositiveTraceInvolution c π) (j) : π (π j) = j ∧ (π j = j → SubmoduleLimitModel c j) ∧ (π j ≠ j → (SubmoduleLimitModel c (π j) ↔ ¬ SubmoduleLimitModel c j)) := by
  have := h j; have := h (π j); have := @cast_mul_eq_one _ (c j (.inl false)); have := @cast_mul_eq_one _ (c (π j) (.inl false))
  grind [SubmoduleLimitModel]
lemma limit_model_coordinates (h : PositiveTraceInvolution c π) {j} (n : π j ≠ j) (a : SubmoduleLimitModel c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [SubmoduleLimitModel]
lemma fixed_coefficient_ne_one (h : PositiveTraceInvolution c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma inverse_arithmetic_action_cancel (h : PositiveTraceInvolution c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma rows_eq_of_compatible (h : PositiveTraceInvolution c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    lifting_coefficient_condition (fun j k => arithmetic_analytic_parametrization_base_change c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.fg_adjoin_and_is_transcendence_basis _ (fun i m => ⟨not_not.1 fun o => cast_mul_eq_one.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma compatible_rows_iff_permutation_invariant (h : PositiveTraceInvolution c π) (y : J → L → F) :
    (∀ i j, compatible_rows c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.fg_adjoin_and_is_transcendence_basis c (fun _ a => ⟨a, inverse_arithmetic_action_cancel h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma ultrametric_theta_torsion_criterion (h1 : coefficient_order_condition A) {c : Bool ⊕ PrimeAdicLiftingHypotheses → F} {u σ y t} (h : exists_scaled_comparison_maps A c u σ y t ≠ 0) :
    level_correspondence_condition (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold exists_scaled_comparison_maps at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := of_indicator_ne_zero (left_ne_zero_of_mul h)
    simp [level_correspondence_condition, wt, wed_100, funext_iff]

lemma lift_eq_coefficient_indicator {u : J → period_block_projection x w → F} (z : ∀ j, level_correspondence_condition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, IntegralFieldRealization (auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u o) = algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, u j = u (bool_pair_map c j)) := by
  simp only [IntegralFieldRealization, prod_indicator_eq_indicator_forall, Option.forall]
  refine indicator_congr (and_assoc.trans (and_congr (by simp only [lifting_coefficient_condition, compatible_rows, auxiliary_quartic_bounds, Sum.elim_inl, Sum.elim_inr, ext_derivation_quotient]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := positive_trace_bool_pair c v
  generalize bool_pair_map c = π at h
  have k := fun o a => h.fg_adjoin_and_is_transcendence_basis (V := Fin w) (fun j k => auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => ext_derivation_quotient exists_unique_adic_variable_lift (fun k => c i (.inr k)) fun k => c j (.inr k)
  have com_109 : (∀ i j, compatible_rows (fun j k => auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u none (j, .inl k)) i j →
      ∀ k, auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u none (i, .inr k) = auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, inverse_arithmetic_action_cancel h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(ext_derivation_quotient em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (ext_derivation_quotient em _ _).2 e
  rw [com_109]
  have shifted_commutator_sandwich_eq_zero := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => cast_mul_eq_one.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((shifted_commutator_sandwich_eq_zero e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (cast_mul_eq_one.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (cast_mul_eq_one.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(shifted_commutator_sandwich_eq_zero e r).1, ((shifted_commutator_sandwich_eq_zero e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma matrix_base_change_criterion (h : PositiveTraceInvolution c π) {m : J → CompatibleLevelCorrespondences x → F} (z : ∀ j, level_correspondence_condition (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : PrimitiveIdempotentData x) : lifting_coefficient_condition (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  rows_eq_of_compatible h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma permutation_invariant_of_support (h : PositiveTraceInvolution c π) {m : J → CompatibleLevelCorrespondences x → F} {σ : J → HomogeneousMonomialCircuit x w → F} (z : ∀ j, level_correspondence_condition (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : PrimitiveIdempotentData x, ∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : PrimitiveIdempotentData x => (matrix_base_change_criterion (L := BranchedFiberData κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (cast_mul_eq_one.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (cast_mul_eq_one.1 a))).symm

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
