module

public import P.LogBoundByMinorCard_M38355
public import P.FiltrationPairAgreement_M12743

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSelections
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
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

def thr_101 (h : finite_configuration Z₀ W₀ X X₀ t) (b : B) : MinimalPole Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, next_family_index D b (h.1.2.1 b))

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
      algebraic_independent_of_adjoin_eq_top ((∀ b, (z b).2 ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [Inv_100.extend_siegel_family, algebraic_independent_of_adjoin_eq_top]
  split_ifs <;> simp

private theorem compatibility_tuple_mem (b : B) (w : W₀) (l : Z₀ → t.ArithmeticCompatibility) (ι : Z₀) :
    (w, l, next_family_index D b ι) ∈ exists_coeff_enumeration Z₀ W₀ t b := by
  unfold exists_coeff_enumeration next_family_index; split_ifs <;> simp

theorem presentation_polynomials_restrict (x : ∀ p, transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => MinimalPole Z₀ W₀ t) p) :
    power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (left_coordinate_constraint t) x =
      presentation_polynomials t T T₀ s fun p => sum_constant_family_map p (x (Sum.map id Sum.inl p)) := by
  rw [presentation_polynomials, Inv_100.differential_family_estimate]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.ArithmeticCompatibility)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, next_family_index D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [power_series_lift_of_generators, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun definable_exists_coordinates hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (indicator_eq_zero_of_not fun e => wed_100 e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun wei_121 _ => sum_congr rfl fun l _ => ?_
    simp only [configuration_weight_2, family_tensor, Inv_100.differential_family_estimate, mul_sum, sum_mul]
    refine sum_congr rfl fun adjoint_conjugate_bracket_coordinates _ => ?_
    simp [analytic_coordinates_independent, Inv_100.exists_bounded_integer_kernel_generators, Ari_102.exists_bounded_integer_kernel_generators, sum_constant_family_map, compatibility_tuple_mem, Fintype.prod_sum_type, left_coordinate_constraint, thr_101, faithful_killing_representation,
      prod_mul_distrib, prod_indicator_eq_indicator_forall, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ next_family_index D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [indicator_eq_zero_of_not hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_compatibility_le {b : B} (hb : ¬D.pt b = true) : Real.log (exists_coeff_enumeration Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ArithmeticCompatibility) := by
  rw [exists_coeff_enumeration, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def right_component_option {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, transformed_pair_mem Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def transformed_pair_weight (p : V ⊕ Q D) (h : finite_configuration Z₀ W₀ X X₀ t)
    (x : transformed_pair_mem (fun v => X v × X₀ v) (fun _ : Q D => MinimalPole Z₀ W₀ t) p) : ℚ :=
  left_coordinate_constraint t p h x * algebraic_independent_of_adjoin_eq_top (∀ b, p ∈ sum_filtered_indices V (fun q => faithful_killing_representation D q = b) → right_component_option p x = some (thr_101 t h b))

def encard_bounded_polynomial_pairs_le (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.auxiliary_matrix_minor) → ℚ :=
  operator_family_lipschitz_bound (fun _ : D.J => Z₀ → t.auxiliary_matrix_minor) fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def modular_function_comparison : FinitelyIndexedTypes Z₀ W₀ X X₀ t ≃ finite_configuration Z₀ W₀ X X₀ t × (D.J → Z₀ → t.auxiliary_matrix_minor) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem polynomial_pair_count_bound :
    BasedComparisonFamily (configuration_weight t T T₀ s ∅) (exists_bounded_integer_kernel_generators (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t)) (encard_bounded_polynomial_pairs_le t Z₀ V)) := by
  rw [encard_bounded_polynomial_pairs_le, operator_family_lipschitz_bound, product_block_expansion]
  refine based_comparison_reindex (modular_function_comparison t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc_of_precomp (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [local_configuration_factor, transformed_pair_weight, left_coordinate_constraint, agree_on_incident_indices, modular_function_comparison]
  refine Loc.loc_of_indicator_factor (equivalence_prod eq_equivalence (incident_agreement_equivalence
    (fun j => sum_filtered_indices V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (thr_101 t (modular_function_comparison t h).1 (faithful_killing_representation D q), (modular_function_comparison t h).2))
    (fun y o => algebraic_independent_of_adjoin_eq_top (q.isLeft → o.1.2 = y.1.1) * algebraic_independent_of_adjoin_eq_top (PolynomialTraceRealization ∅ q → some o.1.1 = y.1.2.2) *
      algebraic_independent_of_adjoin_eq_top (o.2.1 = fun ι => bound_index t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [agree_on_incident_indices] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [bound_index, hl]
  · simp only [transformed_pair_weight, left_coordinate_constraint, right_component_option, inr_mem_iff, Option.some_inj, ← indicator_and_1]
    exact indicator_congr ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : PolynomialTraceRealization ∅ q → (thr_101 t (modular_function_comparison t h).1 (faithful_killing_representation D q)).2.2 = some (h.1.2.1 (faithful_killing_representation D q)) :=
      fun hH => if_pos (hH.resolve_left (not_finite_constraint_empty q)).2
    simp only [local_configuration_factor, gen, relation_generator_eq_indicator t (not_finite_constraint_empty q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (indicator_congr (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => algebraic_independent_of_adjoin_eq_top (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.Num_100 ε γ₀) (F : Flat) (y : V → double_block_equiv)
include hD

omit [Fintype B] [DecidableEq V] in
theorem left_fiber_nonempty (b : B) : (sum_filtered_indices V fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  exact ⟨.inr (.inl a), inr_mem_iff.2 ⟨rfl, rfl⟩⟩

theorem eval_section_le_sum [Fintype W]
    (hΦ : tensor_family_condition F.toMonotoneTensorFunctional (T.exists_bounded_integer_kernel_generators T₀) y D.node D.pos Φ fun b => witt_lift_binary_variable_weight (D.exists_finite_valuation_test b))
    (h0 : configuration_weight t T T₀ s ∅ ≠ 0) : F.val (is_term_eval_section (configuration_weight t T T₀ s ∅) (D.extend_block_coordinates y)) ≤
      Φ + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.prime_measure_scale_estimate b := by
  have hres := polynomial_pair_count_bound t T T₀ s
  have hK : power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t) ≠ 0 := fun h =>
    hres.local_factor_congruence h0 (by rw [h]; funext; simp [exists_bounded_integer_kernel_generators])
  have hf : ∀ b, ∀ u ∈ sum_filtered_indices V (fun q : Q D => q.isLeft ∧ faithful_killing_representation D q = b), ∀ (h : finite_configuration Z₀ W₀ X X₀ t) x,
      left_coordinate_constraint t u h x ≠ 0 → right_component_option u x = some (thr_101 t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_filtered_indices v)
    · obtain ⟨hl, rfl⟩ := inr_mem_iff.1 hu
      exact congrArg some (residual_independence_nonzero_consequence hx hl)
  have hL : presentation_polynomials t T T₀ s ≠ 0 := fun h => support_label_compatibility (left_fiber_nonempty hD)
    (fun b => sum_filtered_indices_mono fun q h => h.2) hf hK (funext fun z => by rw [presentation_polynomials_restrict, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (is_term_eval_section (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t)) (D.extend_block_coordinates y)) ≤
      F.val (is_term_eval_section (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (left_coordinate_constraint t)) (D.extend_block_coordinates y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      weighted_flat_label_bound F _ _ (fun _ => right_component_option) (fun b h => some (thr_101 t h b)) (left_fiber_nonempty hD)
        (fun b => sum_filtered_indices_mono fun q h => h.2) hf⟩
    rw [witness_indices_eq_image, witness_indices_eq_image, image_left_fiber]
    linarith [witt_lift_image_le hD (r := fun q => faithful_killing_representation D q = b) fun _ h => h]
  have v3 := F.weighted_pullback_factorization (Sum.map id Sum.inl) (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (left_coordinate_constraint t)) (presentation_polynomials t T T₀ s)
    (fun _ _ => 1) sum_constant_family_map (fun z => by rw [presentation_polynomials_restrict]; simp) (D.extend_block_coordinates y)
  rw [show D.extend_block_coordinates y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have le_mul_pow_succ_of_div_le : F.val (is_term_eval_section (presentation_polynomials t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (exists_coeff_enumeration Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have integer_height_one_prime : ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (exists_coeff_enumeration Z₀ W₀ t b).card ≤
      ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) * Real.log (Fintype.card t.ArithmeticCompatibility))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.prepend_apply_zero b hb]
      · nlinarith [log_card_compatibility_le (Z₀ := Z₀) (W₀ := W₀) t hb, bounded_set_functional_nonneg (bounded_valuation_test (D := D) b)]
  rw [sum_add_distrib] at integer_height_one_prime
  have v6 : F.val (is_term_eval_section (encard_bounded_polynomial_pairs_le t Z₀ V) (D.extend_block_coordinates y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.sum_nat_abs_coeff_le j * Real.log (Fintype.card t.auxiliary_matrix_minor)) := by
    rw [encard_bounded_polynomial_pairs_le, flat_eval_formula]
    exact sum_congr rfl fun j _ => by
      rw [witness_indices_eq_image, paired_image_measure, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [log_bound_by_minor_card, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.exists_residue_specialization hres (D.extend_block_coordinates y),
    F.mat_101 (power_series_lift_of_generators (configuration_weight_2 t T T₀ s) (transformed_pair_weight t)) (encard_bounded_polynomial_pairs_le t Z₀ V) (D.extend_block_coordinates y)]

end Ari_102.FiniteConfigurations.FiniteSelections
