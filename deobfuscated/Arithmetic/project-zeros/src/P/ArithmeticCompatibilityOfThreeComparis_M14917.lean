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
def arithmetic_analytic_parametrization_base_change (b : J → F) (p : J × (Bool ⊕ PrimeAdicLiftingHypotheses)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def auxiliary_quartic_bounds (u : J → period_block_projection x w → F) (o : Option (arithmetic_compatibility_of_three_comparisons x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend exists_unique_adic_variable_lift (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def exists_scaled_comparison_maps (c : Bool ⊕ PrimeAdicLiftingHypotheses → F) (u : period_block_projection x w → F) (σ : HomogeneousMonomialCircuit x w → F)
    (y : BranchedFiberData x w → F) (t : Bool × BranchedFiberData x w → F) : DifferentialHeightData :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * LevelCorrespondenceLifting t
  else algebraic_independent_of_adjoin_eq_top (u = 0 ∧ σ = 0) * LevelCorrespondenceLifting t
def trdeg_of_independent_coordinate_polynomials (m : J → CompatibleLevelCorrespondences x → F) (σ : J → HomogeneousMonomialCircuit x w → F) (κ : PrimitiveIdempotentData x) (y : weighted_index_family J T x w → F) : DifferentialHeightData :=
  CompatibleTorsionAction κ.2 (Sum.elim (Sum.elim (arithmetic_analytic_parametrization_base_change c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def bool_pair_map : J → J := (exi_104 c).choose
def SubmoduleLimitModel (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def coefficient_order_condition : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ wed_100 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * wed_100 a
def relation_supported_on : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def level_correspondence_condition (act : F) (m : CompatibleLevelCorrespondences x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  wed_100 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * wed_100 fun r => m (.inl r)

lemma cast_mul_eq_one {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma positive_trace_bool_pair (h : lifting_coefficient_condition c) : PositiveTraceInvolution c (bool_pair_map c) := by
  exact (exi_104 c).choose_spec h

variable {A c} {π : J → J}
lemma permutation_label_dichotomy (h : PositiveTraceInvolution c π) (j) :
    π (π j) = j ∧ (π j = j → SubmoduleLimitModel c j) ∧ (π j ≠ j → (SubmoduleLimitModel c (π j) ↔ ¬ SubmoduleLimitModel c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [SubmoduleLimitModel, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma limit_model_coordinates (h : PositiveTraceInvolution c π) {j} (n : π j ≠ j) (a : SubmoduleLimitModel c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma fixed_coefficient_ne_one (h : PositiveTraceInvolution c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma inverse_arithmetic_action_cancel (h : PositiveTraceInvolution c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma rows_eq_of_compatible (h : PositiveTraceInvolution c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    lifting_coefficient_condition (fun j k => arithmetic_analytic_parametrization_base_change c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.fg_adjoin_and_is_transcendence_basis _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma compatible_rows_iff_permutation_invariant (h : PositiveTraceInvolution c π) (y : J → L → F) :
    (∀ i j, compatible_rows c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.fg_adjoin_and_is_transcendence_basis c (fun _ e => ⟨e, inverse_arithmetic_action_cancel h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma ultrametric_theta_torsion_criterion (h1 : coefficient_order_condition A) {c : Bool ⊕ PrimeAdicLiftingHypotheses → F} {u σ y t} (h : exists_scaled_comparison_maps A c u σ y t ≠ 0) :
    level_correspondence_condition (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold exists_scaled_comparison_maps at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := PolynomialEliminationData.of_indicator_ne_zero (left_ne_zero_of_mul h)
    simp [level_correspondence_condition, wed_100, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma lift_eq_coefficient_indicator {u : J → period_block_projection x w → F} (z : ∀ j, level_correspondence_condition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, IntegralFieldRealization (auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u o) = algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition c ∧ ∀ j, u j = u (bool_pair_map c j)) := by
  have S := fun π (hI : PositiveTraceInvolution c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.fg_adjoin_and_is_transcendence_basis (V := Fin w) (fun j k => auxiliary_quartic_bounds exists_unique_adic_variable_lift em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, inverse_arithmetic_action_cancel hI a⟩, ⟨by_contra fun n => cast_mul_eq_one.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => ext_derivation_quotient exists_unique_adic_variable_lift (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [IntegralFieldRealization, prod_indicator_eq_indicator_forall]
  refine indicator_congr ⟨fun H => ?_, fun ⟨wed_100, hu⟩ o => ?_⟩
  · have wed_100 : lifting_coefficient_condition c := by simpa [lifting_coefficient_condition, compatible_rows, auxiliary_quartic_bounds, ext_derivation_quotient] using (H none).1
    have hI := positive_trace_bool_pair c            wed_100
    have hm : ∀ j k, u j (.inl k) = u (bool_pair_map c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (ext_derivation_quotient em (u j ∘ Sum.inl) (u (bool_pair_map c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨wed_100, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (cast_mul_eq_one.1 b), (z _).2 r i (cast_mul_eq_one.1 (by rwa [hm] at b))]
  · have T := S _ (positive_trace_bool_pair c wed_100) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [auxiliary_quartic_bounds, hu i]⟩

lemma matrix_base_change_criterion (h : PositiveTraceInvolution c π) {m : J → CompatibleLevelCorrespondences x → F} (z : ∀ j, level_correspondence_condition (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : PrimitiveIdempotentData x) : lifting_coefficient_condition (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact rows_eq_of_compatible h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma permutation_invariant_of_support (h : PositiveTraceInvolution c π) {m : J → CompatibleLevelCorrespondences x → F} {σ : J → HomogeneousMonomialCircuit x w → F}
    (z : ∀ j, level_correspondence_condition (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : PrimitiveIdempotentData x, ∀ i j, compatible_rows (fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((matrix_base_change_criterion h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((matrix_base_change_criterion h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (cast_mul_eq_one.1 a), z' _ b c k (cast_mul_eq_one.1 (by rwa [e j] at a))]

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
