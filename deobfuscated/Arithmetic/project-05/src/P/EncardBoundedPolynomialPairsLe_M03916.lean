module

public import P.LogBoundByMinorCard_M38355
public import P.FiltrationPairAgreement_M12743

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : FiniteFamilyData B} (t : FiniteIndexData_1 D Z W) (T : Inv_100 B Z W V X) (T₀ : Inv_100 B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev MinimalPole : Type := W₀ × (Z₀ → t.ArithmeticCompatibility) × Option Z₀

def next_family_index (D : FiniteFamilyData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def exists_coeff_enumeration (b : B) : Finset (MinimalPole Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def presentation_polynomials : (∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : D.A => MinimalPole Z₀ W₀ t) p) → ℚ :=
  ((T.exists_bounded_integer_kernel_generators T₀).extend_siegel_family D.node (exists_coeff_enumeration Z₀ W₀ t)).differential_family_estimate (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * algebraic_independent_of_adjoin_eq_top (z.1.2 ∈ s b) * algebraic_independent_of_adjoin_eq_top (z.2.2.2 = next_family_index D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev finite_configuration : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.ArithmeticCompatibility)

def thr_101 (h : finite_configuration Z₀ W₀ X X₀ t) (b : B) : MinimalPole Z₀ W₀ t := (h.1.2.2 b, h.2 b, next_family_index D b (h.1.2.1 b))

def configuration_weight_2 (h : finite_configuration Z₀ W₀ X X₀ t) : ℚ :=
  algebraic_independent_of_adjoin_eq_top (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    family_tensor t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def left_coordinate_constraint : ∀ p, finite_configuration Z₀ W₀ X X₀ t → transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => MinimalPole Z₀ W₀ t) p → ℚ
  | .inl v, h, x => algebraic_independent_of_adjoin_eq_top (x = h.1.1 v)
  | .inr q, h, x => algebraic_independent_of_adjoin_eq_top (q.isLeft → x = thr_101 t h (faithful_killing_representation D q))

def sum_constant_family_map {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    transformed_pair_mem Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → transformed_pair_mem Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem analytic_coordinates_independent {A M : Type} (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, transformed_pair_mem X (fun _ : A => M) p) : T.extend_siegel_family node analytic_polynomial_bound_3 z w x =
      algebraic_independent_of_adjoin_eq_top ((∀ b, (z b).2 ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [Inv_100.extend_siegel_family, algebraic_independent_of_adjoin_eq_top, ite_mul, one_mul, zero_mul]
  congr

theorem presentation_polynomials_restrict (x : ∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => MinimalPole Z₀ W₀ t) p) :
    power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (left_coordinate_constraint t) x = presentation_polynomials t T T₀ s fun p => sum_constant_family_map p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.ArithmeticCompatibility) × (B → Z) → B → (Z × Z₀) × MinimalPole Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, next_family_index D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [presentation_polynomials, Inv_100.differential_family_estimate, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [power_series_lift_of_generators, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun mixed_monomial_reconstruction _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (mixed_monomial_reconstruction.2 b, l b, next_family_index D b (mixed_monomial_reconstruction.1 b)) ∈ exists_coeff_enumeration Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [exists_coeff_enumeration, next_family_index, hb]
      simp only [configuration_weight_2, family_tensor, Inv_100.differential_family_estimate, Fintype.prod_sum_type, left_coordinate_constraint, prod_indicator_eq_indicator_forall, e, analytic_coordinates_independent, Inv_100.exists_bounded_integer_kernel_generators, exists_bounded_integer_kernel_generators,
        sum_constant_family_map, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = thr_101 t ((fun v => x (.inl v), mixed_monomial_reconstruction), l) (faithful_killing_representation D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [indicator_congr key]
      simp only [thr_101, faithful_killing_representation, Sum.elim_inl, implies_true, indicator_true]
      ring
    · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_eq_zero_of_not wed_100.symm))
  · have : ∃ b, (z b).2.2.2 ≠ next_family_index D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [indicator_eq_zero_of_not hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_compatibility_le {b : B} (hb : ¬D.pt b = true) : Real.log (exists_coeff_enumeration Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ArithmeticCompatibility) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.ArithmeticCompatibility) := by
    have := Real.log_natCast_nonneg (Fintype.card t.ArithmeticCompatibility)
    positivity
  simp only [exists_coeff_enumeration, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def right_component_option {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, transformed_pair_mem Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def transformed_pair_weight (p : V ⊕ Q D) (h : finite_configuration Z₀ W₀ X X₀ t)
    (x : transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => MinimalPole Z₀ W₀ t) p) : ℚ :=
  left_coordinate_constraint t p h x * algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ sum_filtered_indices V (fun q => faithful_killing_representation D q = b) → right_component_option p x = some (thr_101 t h b))

def encard_bounded_polynomial_pairs_le (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.auxiliary_matrix_minor) → ℚ :=
  operator_family_lipschitz_bound (fun _ : D.J => Z₀ → t.auxiliary_matrix_minor) fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def modular_function_comparison : FinitelyIndexedTypes Z₀ W₀ X X₀ t ≃ finite_configuration Z₀ W₀ X X₀ t × (D.J → Z₀ → t.auxiliary_matrix_minor) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem polynomial_pair_count_bound : BasedComparisonFamily (configuration_weight t T T₀ s ∅) (exists_bounded_integer_kernel_generators (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t)) (encard_bounded_polynomial_pairs_le t Z₀ V)) := by
  rw [configuration_weight, encard_bounded_polynomial_pairs_le, operator_family_lipschitz_bound, product_block_expansion]
  refine based_comparison_reindex (modular_function_comparison t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc_of_precomp (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [local_configuration_factor, transformed_pair_weight, left_coordinate_constraint, agree_on_incident_indices, modular_function_comparison]
  refine Loc.loc_of_indicator_factor (equivalence_prod eq_equivalence (incident_agreement_equivalence
      (fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (thr_101 t (modular_function_comparison t h).1 (faithful_killing_representation D q), (modular_function_comparison t h).2))
    (fun (y : MinimalPole Z₀ W₀ t × (D.J → Z₀ → t.auxiliary_matrix_minor)) (x : characteristic_locus Z₀ W₀ t) => algebraic_independent_of_adjoin_eq_top (q.isLeft → x.1.2 = y.1.1) *
      algebraic_independent_of_adjoin_eq_top (PolynomialTraceRealization ∅ q → some x.1.1 = y.1.2.2) *
        algebraic_independent_of_adjoin_eq_top (x.2.1 = fun ι => bound_index t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [bound_index, show m j = m' j from hm j (by simp)]
    · simp only [bound_index, show m j = m' j from hm j (by simp)]
  · rw [indicator_and_1, transformed_pair_weight, left_coordinate_constraint, ← indicator_and_1]
    congr 1
    refine indicator_congr ⟨fun k => Option.some.inj (k.2 _ (inr_mem_iff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inr_mem_iff.1 hb ▸ congrArg some k
  · simp only [local_configuration_factor, gen, relation_generator_eq_indicator t (not_finite_constraint_empty q)]
    congr 2
    · refine indicator_congr (forall_congr' fun hq => ?_)
      have exists_ad_nilpotent_eigenvector_of_row_pairings : D.pt (faithful_killing_representation D q) = true := (hq.resolve_left (not_finite_constraint_empty q)).2
      simp [thr_101, next_family_index, modular_function_comparison, exists_ad_nilpotent_eigenvector_of_row_pairings]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.Num_100 ε γ₀) (F : Flat) (y : V → double_block_equiv)
include hD

omit [Fintype B] [DecidableEq V] in
theorem left_fiber_nonempty (b : B) : (sum_filtered_indices V fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  ⟨.inr (.inl a), inr_mem_iff.2 ⟨rfl, ha⟩⟩

theorem eval_section_le_sum [Fintype W] (hΦ : tensor_family_condition F.toMonotoneTensorFunctional (T.exists_bounded_integer_kernel_generators T₀) y D.node D.pos Φ fun b => witt_lift_binary_variable_weight (D.exists_finite_valuation_test b))
    (h0 : configuration_weight t T T₀ s ∅ ≠ 0) : F.val (is_term_eval_section (configuration_weight t T T₀ s ∅) (D.extend_block_coordinates y)) ≤
      Φ + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.prime_measure_scale_estimate b := by
  have hsub : ∀ b, (sum_filtered_indices V fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b) ⊆ sum_filtered_indices V fun q => faithful_killing_representation D q = b :=
    fun b => sum_filtered_indices_mono fun _ h => h.2
  have h_mem_1440 : ∀ b, ∀ u ∈ sum_filtered_indices V fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b, ∀ (h : finite_configuration Z₀ W₀ X X₀ t) x,
      left_coordinate_constraint t u h x ≠ 0 → right_component_option u x = some (thr_101 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_filtered_indices v)
    · obtain ⟨hq, rfl⟩ := inr_mem_iff.1 hu
      exact congrArg some (residual_independence_nonzero_consequence hx hq)
  have hres := polynomial_pair_count_bound t T T₀ s
  have h1 : power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t) ≠ 0 := fun h =>
    hres.local_factor_congruence h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : presentation_polynomials t T T₀ s ≠ 0 := fun h => support_label_compatibility (left_fiber_nonempty hD) hsub h_mem_1440 h1
    (funext fun x => by rw [presentation_polynomials_restrict, h]; rfl)
  have v1 : F.val (is_term_eval_section (presentation_polynomials t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.weighted_pullback_factorization (Sum.map id Sum.inl) (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (left_coordinate_constraint t)) (presentation_polynomials t T T₀ s) (fun _ _ => 1)
    sum_constant_family_map (fun x => by rw [presentation_polynomials_restrict, prod_const_one, one_mul]) (D.extend_block_coordinates y)
  rw [show D.extend_block_coordinates y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (exists_coeff_enumeration Z₀ W₀ t b).card ≤ ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ArithmeticCompatibility)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.prepend_apply_zero b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_card_compatibility_le t hb) (bounded_set_functional_nonneg (bounded_valuation_test b))
  have le_mul_pow_succ_of_div_le := weighted_flat_label_bound F (D.extend_block_coordinates y) (configuration_weight_2 t T T₀ s) (fun _ => right_component_option) (fun b h => some (thr_101 t h b))
    (left_fiber_nonempty hD) hsub h_mem_1440
  simp only [witness_indices_eq_image, image_left_fiber] at le_mul_pow_succ_of_div_le
  have integer_height_one_prime := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (witt_lift_image_le (r := fun q => faithful_killing_representation D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (MinimalPole Z₀ W₀ t))))
  have v6 : F.val (is_term_eval_section (encard_bounded_polynomial_pairs_le t Z₀ V) (D.extend_block_coordinates y)) =
      Fintype.card Z₀ * ∑ j, D.sum_nat_abs_coeff_le j * Real.log (Fintype.card t.auxiliary_matrix_minor) := by
    simp only [encard_bounded_polynomial_pairs_le, flat_eval_formula, witness_indices_eq_image, paired_image_measure, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have h_le_5573 : F.val (is_term_eval_section (configuration_weight t T T₀ s ∅) (D.extend_block_coordinates y)) ≤ _ := (F.exists_residue_specialization hres _).trans (F.mat_101 ..)
  change F.val (is_term_eval_section (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t)) _) ≤ _ at le_mul_pow_succ_of_div_le
  simp only [← sum_mul] at v3
  simp only [log_bound_by_minor_card, ← sum_mul] at v6 ⊢
  linarith

end Ari_102.FiniteConfigurations.FiniteSelections
