module

public import P.ExistsUniformWitnesses_M41636
public import P.ExistsBoundAfterMatrixMap_M03255
import P.ExtendedFamilyValue_M54139
import P.EvalSumElimEqAlgebraMapMul_M51933

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def Moc_101.weightless_point_mass_sum (e : Moc_101 A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (scaled_pair_sum : ∀ p, A → M p)
    (q : Q → double_block_equiv) : Moc_101 A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  sum_index_eq := Sum.rec e.sum_index_eq inferInstance
  T ω z := if ∀ p, z (.inr p) = scaled_pair_sum p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  wei_121 := e.wei_121

def Moc_101.valuation_transfer_compatible (e' e : Moc_101 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv),
    e'.labelled_configuration_relation (e.weightless_point_mass_sum M scaled_pair_sum q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_pair_sum p ω

def Moc_101.local_transfer_comparison_2 (R : ℝ) (e' e : Moc_101 A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → double_block_equiv), (∀ p, ‖q p‖ ≤ R) ∧ e'.labelled_configuration_relation (e.weightless_point_mass_sum (fun _ => Unit) (fun _ _ => ()) q)

namespace Moc_101
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem scaled_pair_sum_factorization (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω z) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).T ω z = exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr p) = scaled_pair_sum p ω) * e.T ω fun l => z (.inl l) := ite_eq_indicator_mul _

private theorem norm_sum_restrict_left (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (z) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card z = e.norm_sum_le_homogeneous_card fun l => z (.inl l) := by
  refine congrArg (· + e.wei_121) ((Fintype.sum_sum_type fun l => (e.weightless_point_mass_sum M scaled_pair_sum q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def variable_condition_extend (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.weightless_point_mass_sum M scaled_pair_sum q).X l := Sum.rec y fun p => scaled_pair_sum p ω

private theorem extended_family_value (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (ω y) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).norm_sum_le_homogeneous_card (variable_condition_extend e scaled_pair_sum q ω y) = e.norm_sum_le_homogeneous_card y := norm_sum_restrict_left ..

private theorem polynomial_direction_condition_1.weightless_point_mass_sum {P : A → Type} [∀ ω, Fintype (P ω)] {e : Moc_101 A} {n c} (h : e.polynomial_direction_condition_1 (P := P) n c)
    (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) :
    (e.weightless_point_mass_sum M scaled_pair_sum q).polynomial_direction_condition_1 (fun ω y => variable_condition_extend e scaled_pair_sum q ω (n ω y)) c := fun ω x => by
  refine (scaled_pair_sum_factorization ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem labelled_configuration_weighted_sum (e : Moc_101 A) (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) : e.labelled_configuration_relation (e.weightless_point_mass_sum M scaled_pair_sum q) :=
  ((polynomial_direction_condition_1.self e).exists_column_choice_for_det_product ((polynomial_direction_condition_1.self e).weightless_point_mass_sum scaled_pair_sum q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (extended_family_value ..).ge).prime_degree_bounds_map_cast_int_matrix fun l => .inr ⟨.inl l, rfl⟩

private theorem labelled_configuration_sum {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : Moc_101 A) (f : Moc_101 B)
    (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) (extend_pair_index : ∀ p, B → M' p) (q' : Q' → double_block_equiv) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → scaled_pair_sum p ω.1 = scaled_pair_sum p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → extend_pair_index p ω.2 = extend_pair_index p ω'.2) :
    ((e.weightless_point_mass_sum M scaled_pair_sum q).mul (f.weightless_point_mass_sum M' extend_pair_index q')).labelled_configuration_relation ((e.mul f).weightless_point_mass_sum N lb (Sum.elim q q')) := by
  refine ((((polynomial_direction_condition_1.self e).weightless_point_mass_sum scaled_pair_sum q).mul ((polynomial_direction_condition_1.self f).weightless_point_mass_sum extend_pair_index q')).exists_column_choice_for_det_product
    (((polynomial_direction_condition_1.self e).mul (polynomial_direction_condition_1.self f)).weightless_point_mass_sum lb _) ?_ fun ω y => le_of_eq ?_).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [pair_norm_sum, extended_family_value, extended_family_value, extended_family_value, pair_norm_sum]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem labelled_configuration_sigma (a : ι → Moc_101 A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (scaled_pair_sum : ∀ i p, A → M i p) (q : ∀ i, Q i → double_block_equiv) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ scaled_pair_sum i p ω.2 = scaled_pair_sum i p ω'.2) :
    (eval_sum_elim_eq_algebra_map_mul fun i => (a i).weightless_point_mass_sum (M i) (scaled_pair_sum i) (q i)).labelled_configuration_relation ((eval_sum_elim_eq_algebra_map_mul a).weightless_point_mass_sum N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).weightless_point_mass_sum (M i) (scaled_pair_sum i) (q i)
  have padic_complex_valuation_partial_deriv (i l j ω) (y : ∀ l, (a j).X l) :
      exists_map_of_aeval_eq_zero_iff a' j (variable_condition_extend (a j) (scaled_pair_sum j) (q j) ω y) (some ⟨i, .inl l⟩) = exists_map_of_aeval_eq_zero_iff a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (initial_term_some (a := a') _ _).trans (initial_term_some y l).symm
    · exact (tagged_coordinates_ne_zero (a := a') _ hj _).trans (tagged_coordinates_ne_zero y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      exists_map_of_aeval_eq_zero_iff a' i (variable_condition_extend (a i) (scaled_pair_sum i) (q i) ω y) (some ⟨i, .inr p⟩) = some (scaled_pair_sum i p ω) := initial_term_some (a := a') _ _
  refine ((polynomial_direction_condition_1.eval_sum_elim_eq_algebra_map_mul fun i => (polynomial_direction_condition_1.self (a i)).weightless_point_mass_sum (scaled_pair_sum i) (q i)).exists_column_choice_for_det_product
    ((polynomial_direction_condition_1.eval_sum_elim_eq_algebra_map_mul fun i => polynomial_direction_condition_1.self (a i)).weightless_point_mass_sum lb _) ?_ fun ω y => le_of_eq ?_).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (padic_complex_valuation_partial_deriv i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (padic_complex_valuation_partial_deriv i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (tagged_coordinates_ne_zero (a := a') _ (Ne.symm hj) _).trans (tagged_coordinates_ne_zero (a := a') _ hj'.symm _).symm
  · exact (norm_initial_eq (a := a') _).trans ((extended_family_value ..).trans ((extended_family_value ..).trans (norm_initial_eq y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem exists_coordinate_recovery (e : Moc_101 A) {N : Type} [Nonempty N] (scaled_pair_sum : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = scaled_pair_sum ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_pair_sum ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = scaled_pair_sum ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end Moc_101

section
set_option linter.unusedSectionVars false
theorem Moc_101.labelled_configuration_relation.valuation_compatible_of_labelled {e e' : Moc_101 A} (h : e'.labelled_configuration_relation e) : e'.valuation_transfer_compatible e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (Moc_101.labelled_configuration_weighted_sum ..),
    fun p => p.elim⟩
theorem Moc_101.labelled_configuration_relation.local_transfer_comparison_1 {e e' : Moc_101 A} (h : e'.labelled_configuration_relation e) (R : ℝ) : e'.local_transfer_comparison_2 R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (Moc_101.labelled_configuration_weighted_sum ..)⟩
theorem Moc_101.valuation_transfer_compatible.up {e e' : Moc_101 A} (h : e'.valuation_transfer_compatible e) (c : ℝ) : (e'.up c).valuation_transfer_compatible (e.up c) :=
  let ⟨Q, _, M, _, scaled_pair_sum, q, h, hq⟩ := h
  ⟨Q, _, M, _, scaled_pair_sum, q, h.up le_rfl, hq⟩
theorem Moc_101.local_transfer_comparison_2.up {R : ℝ} {e e' : Moc_101 A} (h : e'.local_transfer_comparison_2 R e) (c : ℝ) : (e'.up c).local_transfer_comparison_2 R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem Moc_101.valuation_transfer_compatible.mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e'.valuation_transfer_compatible e) (h' : f'.valuation_transfer_compatible f) :
    (e'.mul f').valuation_transfer_compatible (e.mul f) := by
  obtain ⟨Q, _, M, _, scaled_pair_sum, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, extend_pair_index, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (scaled_pair_sum p ω.1)) fun p ω => some (extend_pair_index p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (Moc_101.labelled_configuration_sum e f scaled_pair_sum q extend_pair_index q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (Moc_101.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (Moc_101.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem Moc_101.local_transfer_comparison_2.mul {R : ℝ} {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e'.local_transfer_comparison_2 R e) (h' : f'.local_transfer_comparison_2 R f) :
    (e'.mul f').local_transfer_comparison_2 R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (Moc_101.labelled_configuration_sum e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem Moc_101.valuation_transfer_compatible_of_comparison {a a' : ι → Moc_101 A} (h : ∀ i, (a' i).valuation_transfer_compatible (a i)) : (eval_sum_elim_eq_algebra_map_mul a').valuation_transfer_compatible (eval_sum_elim_eq_algebra_map_mul a) := by
  choose Q _ M _ scaled_pair_sum q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (scaled_pair_sum p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (labelled_configuration_congr h).trans
    (labelled_configuration_sigma a scaled_pair_sum q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (scaled_pair_sum i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have h_loc_10146 : ω'.1 = i := not_not.1 fun h_loc_10146 => by cases e'.trans (ite_eq_right h_loc_10146)
    exact ⟨h_loc_10146, Option.some.inj (e'.trans (ite_eq_left h_loc_10146))⟩
  · obtain ⟨r', hr'⟩ := exists_coordinate_recovery (eval_sum_elim_eq_algebra_map_mul a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := exists_embedding_of_subset hx
      by_cases hj : j = i
      · subst hj
        rw [block_tensor_apply_embedding] at hx
        exact (congrArg _ (initial_term_some y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (tagged_coordinates_ne_zero y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : Moc_101 B) (u : Moc_101 A) (k : B → A → ℚ)
include hG

private theorem witt_lift_bound_of_support {M Q : Type} [Fintype M] [Fintype Q] (scaled_pair_sum : A → M) (q : Q → double_block_equiv) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = scaled_pair_sum ω) {δ : ℝ}
    (hδ : witt_lift_binary_variable_weight (u.d '' S ∪ Set.range q) ≤ witt_lift_binary_variable_weight (u.d '' S) + δ) :
    (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum (fun _ => M) (fun _ => scaled_pair_sum) q) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_loc_16306⟩⟩
  · rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (FiniteVariableFamily.ex_nonneg ..) (Real.exp_pos _).le
  let a := matrix_relation_of_modular_compatibility s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => scaled_pair_sum h_loc_16306) r
  have hc : a.variable_family_compatibility S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have wed_100 : ∀ v ∈ S', c v (z v) = scaled_pair_sum α := fun v wed_100 => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 wed_100).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (wed_100 v h).trans (wed_100 w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, wed_100⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 wed_100).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum (fun _ => M) (fun _ => scaled_pair_sum) q) k).labelled_configuration_relation (a.variable_condition_extend (.inr l₀) (c (.inr l₀)) q) := by
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((ite_eq_indicator_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (Moc_101.scaled_pair_sum_factorization ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((sum_transfer_norm_eq_add ..).trans (Eq.symm ((FiniteVariableFamily.extended_family_value ..).trans ((sum_transfer_norm_eq_add ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (Moc_101.norm_sum_restrict_left u (fun _ => scaled_pair_sum) q fun l => z (.inr l)).symm
  refine (h₁.ex_le_exp_mul F hG).trans ((FiniteVariableFamily.extension_cost_le F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [half_support_integral_eq_range, half_support_integral_eq_range, Set.Sum.elim_range, hS']
  have h₂ := FiniteVariableFamily.ex_nonneg F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem matrix_relation_ex_mono {u' : Moc_101 A} (h : u'.valuation_transfer_compatible u) : (matrix_relation_of_modular_compatibility s t u' k).ex F G ≤ (matrix_relation_of_modular_compatibility s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, scaled_pair_sum, q, h, hq⟩ := h
  refine ((modular_configuration_relation (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix t) h k).ex_le_exp_mul F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨h_loc_16306⟩⟩
  · rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact FiniteVariableFamily.ex_nonneg ..
  suffices H : ∀ D : Finset Q, (matrix_relation_of_modular_compatibility s t (u.weightless_point_mass_sum M (D.piecewise scaled_pair_sum fun p _ => scaled_pair_sum p h_loc_16306) q) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) (((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum _ q).exists_column_choice_for_det_product (Moc_101.polynomial_direction_condition_1.self u) ?_
      fun _ _ => (Moc_101.extended_family_value ..).le) k).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise scaled_pair_sum fun p _ => scaled_pair_sum p h_loc_16306
    have noe_100 : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := witt_lift_bound_of_support (F := F) (s := s) hG t (u.weightless_point_mass_sum M lb q) k (scaled_pair_sum p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => scaled_pair_sum p h_loc_16306) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((Moc_101.scaled_pair_sum_factorization ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.weightless_point_mass_sum M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← width_convex_hull noe_100]
        exact bounded_set_bound_mono (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 noe_100))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) (((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum _ q).exists_column_choice_for_det_product
      (((Moc_101.polynomial_direction_condition_1.self u).weightless_point_mass_sum lb q).weightless_point_mass_sum _ _) ?_ fun _ _ => le_of_eq ?_) k).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise scaled_pair_sum (fun p _ => scaled_pair_sum p h_loc_16306) p' ω =
          (insert p D).piecewise scaled_pair_sum (fun p _ => scaled_pair_sum p h_loc_16306) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [Moc_101.extended_family_value, Moc_101.extended_family_value, Moc_101.extended_family_value]

private theorem valuation_transfer_ex_le_exp {R : ℝ} (hR : 0 ≤ R) {a a' : ι → Moc_101 A} (h : ∀ i, (a' i).local_transfer_comparison_2 R (a i))
    (k : B → ι × A → ℚ) : (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((modular_configuration_relation (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix t) ((Moc_101.labelled_configuration_congr h).trans (Moc_101.labelled_configuration_sigma a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).ex_le_exp_mul F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (FiniteVariableFamily.ex_nonneg ..) (Real.exp_pos _).le
  refine witt_lift_bound_of_support hG t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt Moc_101.configuration_zero_of_label_ne hx)
  · refine (width_le_add_pi_mul (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem exponent_le_of_linear_tests {s G : ℝ} (hG : 0 < G) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (hb : ∀ k, (b' k).valuation_transfer_compatible (b k))
    (ha : ∀ i, (a' i).valuation_transfer_compatible (a i)) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b' a' m).ex F G ≤ (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  rw [homogeneous_zero_of_linear_tests, homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast]
  refine mul_le_mul_of_nonneg_left ((matrix_relation_ex_mono hG _ _ _ (Moc_101.valuation_transfer_compatible_of_comparison ha)).trans ?_) (Real.exp_pos _).le
  rw [matrix_pairing_swap, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b)]
  exact matrix_relation_ex_mono hG _ _ _ (Moc_101.valuation_transfer_compatible_of_comparison hb)

theorem homogeneous_test_ex_mono {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A}
    (hb : ∀ k, (b' k).local_transfer_comparison_2 R (b k)) (ha : ∀ i, (a' i).local_transfer_comparison_2 R (a i)) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s b' a' m).ex F G ≤ (homogeneous_zero_of_linear_tests s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [homogeneous_zero_of_linear_tests, homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (FiniteVariableFamily.ex ..)]
  refine mul_le_mul_of_nonneg_left ((valuation_transfer_ex_le_exp hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [matrix_pairing_swap, matrix_pairing_swap F G s (Moc_101.eval_sum_elim_eq_algebra_map_mul b)]
  exact valuation_transfer_ex_le_exp hG _ hR hb _

variable {I : Finset indexed_three_by_three_matrix} {j : ℕ} {x : configuration_space indexed_three_by_three_matrix} {E E' : Finset ℝ}

private def transfer_coordinate_family (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) (ω : CMFieldProperties_1 I j) : ∀ l, (configuration_transfer I j x E).X l :=
  Option.rec ω fun e => ω.scaled_pair_sum (x e)

private theorem configuration_direction_one (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    (configuration_transfer I j x E).polynomial_direction_condition_1 (fun ω (_ : Unit) => transfer_coordinate_family x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (ite_eq_indicator_mul 1).trans (congrArg (exists_bounded_eliminant_of_invariant_family · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem transfer_statistic_eq_neg (z) : (configuration_transfer I j x E).norm_sum_le_homogeneous_card z = -configuration_statistic x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem configuration_transfer_labelled (h : E ⊆ E') : (configuration_transfer I j x E).labelled_configuration_relation (configuration_transfer I j x E') := by
  refine ((configuration_direction_one x E).exists_column_choice_for_det_product (configuration_direction_one x E') ?_ fun _ _ => ((transfer_statistic_eq_neg _).trans (transfer_statistic_eq_neg _).symm).le).prime_degree_bounds_map_cast_int_matrix ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem value_eq_top (hx : x.EventualResidueModel) (hE : configuration_level_condition x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem exists_compatible_configuration_transfer (hx : x.EventualResidueModel) (hE : configuration_level_condition x E) (hle_121 : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * det_scaled_evaluations_eq_smul j ≤ R) :
    ∃ e, (configuration_transfer I j x E').local_transfer_comparison_2 R e ∧ e.valuation_transfer_compatible (configuration_transfer I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let scaled_pair_sum (t : Q) (ω : CMFieldProperties_1 I j) : AdmissibleSequenceBounds I j := ω.scaled_pair_sum (x t.1)
  let q (t : E') : double_block_equiv := !₂[t * det_scaled_evaluations_eq_smul j, 0]
  refine ⟨(configuration_transfer I j x E).weightless_point_mass_sum (fun _ => AdmissibleSequenceBounds I j) scaled_pair_sum fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, scaled_pair_sum, _, Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * det_scaled_evaluations_eq_smul j := mul_nonneg (hle_121 t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((configuration_direction_one x E').exists_column_choice_for_det_product (((configuration_direction_one x E).weightless_point_mass_sum _ _).weightless_point_mass_sum _ q) ?_ fun _ _ => le_of_eq ?_).prime_degree_bounds_map_cast_int_matrix ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.scaled_pair_sum (x t) = ω'.scaled_pair_sum (x t)
        rw [value_eq_top hx hE (hle_121 t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [Moc_101.extended_family_value, Moc_101.extended_family_value, transfer_statistic_eq_neg, transfer_statistic_eq_neg]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, stable_subspace_of_commuting_span⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hle_121 t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => stable_subspace_of_commuting_span u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (CMFieldProperties_1.scaled_pair_sum (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * det_scaled_evaluations_eq_smul j, 0] : double_block_equiv) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((ite_eq_indicator_mul 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (CMFieldProperties_1.scaled_pair_sum (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.scaled_pair_sum hxe.symm)

end Ari_102.FiniteConfigurations
