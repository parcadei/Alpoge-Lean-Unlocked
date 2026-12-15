module
public import P.EventuallyAndOfFieldExtensions_M12343
public import P.ControlledDifferential_M72641

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι X PrimeAdicLiftingHypotheses parity_subring : Type} [Fintype X]

def reindex_sigma_of_admissible (z : X) : ℕ := Fintype.equivFin X z
lemma injective_sigma_reindex : (reindex_sigma_of_admissible : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma reindex_lt_card (z : X) : reindex_sigma_of_admissible z < card X :=
  (Fintype.equivFin X z).isLt

def orbit_triple_indices (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (a (ρ y)) (a y)

lemma orbit_indices_same_cycle (ρ : Equiv.Perm X) : (∀ y i, orbit_triple_indices ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (b (ρ y)) (b y)) ↔ b = orbit_triple_indices ρ) ∧
    ∀ y z, orbit_triple_indices ρ y 0 = orbit_triple_indices ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := exists_unique_controlled_labelling ρ⁻¹ reindex_sigma_of_admissible injective_sigma_reindex reindex_lt_card
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : orbit_triple_indices ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (orbit_triple_indices ρ)).2 rfl
  have translation_bound_of_steps : ∀ n y, orbit_triple_indices ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ orbit_triple_indices ρ s 1 = 0 ∧ orbit_triple_indices ρ s 0 = orbit_triple_indices ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : orbit_triple_indices ρ y 0 = reindex_sigma_of_admissible y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := translation_bound_of_steps _ y rfl
  obtain ⟨t, ht, mem_base_of_mem_dvr_localizations, exc_101⟩ := translation_bound_of_steps _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, exc_101, h]) (by rw [hs1, mem_base_of_mem_dvr_localizations])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma iterate_comp_ne_first {μ σ : X → X} (hμ : μ.Involutive) (h_arg_14235 : ∀ z, μ z ≠ z) (hlo_116 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_arg_14235 z h.symm
  | one => exact fun z h => hlo_116 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def max_101 (μ σ : X → X) (z : X) : F := algebraic_independent_of_adjoin_eq_top (orbit_triple_indices (μ ∘ σ) z 0 < orbit_triple_indices (μ ∘ σ) (μ z) 0)

lemma involution_index_succ {μ σ : X → X} (hμ : μ.Involutive) (h_arg_14235 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hlo_116 : ∀ z, σ z ≠ z)
    (z : X) : max_101 μ σ (μ z) = max_101 μ σ z + 1 ∧ max_101 μ σ (σ z) = max_101 μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, aev_102⟩ := orbit_indices_same_cycle ρ
  have hL := (hiff (orbit_triple_indices ρ)).2 rfl
  change (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (orbit_triple_indices (μ ∘ σ) (μ (σ y))) (orbit_triple_indices (μ ∘ σ) y)) at hL
  have inv : ∀ y, orbit_triple_indices (μ ∘ σ) (μ (σ y)) 0 = orbit_triple_indices (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have abs_val_form_le : orbit_triple_indices (μ ∘ σ) z 0 ≠ orbit_triple_indices (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (aev_102 z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact iterate_comp_ne_first hμ h_arg_14235 hlo_116 hσ k z hk
  have e1 : orbit_triple_indices (μ ∘ σ) (σ z) 0 = orbit_triple_indices (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [max_101, hμ z, e1, e2]
  rcases lt_or_gt_of_ne abs_val_form_le with h | h
  · rw [indicator_eq_one_of_true h, indicator_eq_zero_of_not (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [indicator_eq_zero_of_not (lt_asymm h), indicator_eq_one_of_true h]; exact ⟨by decide, by decide⟩

private lemma height_bound_of_coordinate_dependence {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, depends_on_one_coordinate (a · j t)) (hb : ∀ j t, depends_on_one_coordinate (b · j t)) (hc : depends_on_one_coordinate c) :
    differential_data_joint_weight_filtration (311 * w + 52) fun y => algebraic_independent_of_adjoin_eq_top ((c y = 1 ↔ integral_field_realization_norm_of_coords (a y 0) < e) ∧ integral_field_realization_norm_of_coords (a y 0) = integral_field_realization_norm_of_coords (b y 0) ∧
      ((c y = 1 → integral_field_realization_norm_of_coords (a y 1) = integral_field_realization_norm_of_coords (b y 1) + 1 ∧ integral_field_realization_norm_of_coords (b y 2) = integral_field_realization_norm_of_coords (a y 2) + 1) ∧
        (¬ c y = 1 → integral_field_realization_norm_of_coords (a y 0) = e ∧ integral_field_realization_norm_of_coords (a y 1) = 0 ∧ integral_field_realization_norm_of_coords (b y 2) = 0))) := by
  have lc : ∀ r : F, depends_on_one_coordinate fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have int_109 : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w 0) = 0 := decode_encode_of_lt_two_pow (by positivity)
  have height_cons_one_le_sum : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have eva_108 : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, depends_on_one_coordinate (p · t)) → (∀ t, depends_on_one_coordinate (q · t)) →
      differential_data_joint_weight_filtration (6 * w + 1) fun y => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (p y) = integral_field_realization_norm_of_coords (q y) + k + r.val) := fun p q k r hk hp hq =>
    joint_weight_filtration_congr (joint_weight_coordinate_test w (a := q) (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [decode_encode_of_lt_two_pow hk]
  have cmp := h_arg_4220.carry_predicate_weight_bound w (a := (a · 0)) (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (valuation_nat_cast_eq_one_of_ne_zero w 0 t)
  have h3 := joint_weight_filtration_and (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := joint_weight_filtration_and (add (a · 0) (fun _ => valuation_nat_cast_eq_one_of_ne_zero w 0) e 0 he (ha 0) z)
    (joint_weight_filtration_and (add (a · 1) (fun _ => valuation_nat_cast_eq_one_of_ne_zero w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => valuation_nat_cast_eq_one_of_ne_zero w 0) 0 0 (by positivity) (hb 2) z))
  have hif := joint_weight_filtration_ite hc h3 h4
  simp only [conditional_residual_eq] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_and cmp (joint_weight_filtration_and h0 hif)) fun y => indicator_congr ?_) (by omega)
  simp only [decode_encode_of_lt_two_pow he, int_109, height_cons_one_le_sum, hv1, eva_108, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma functional_eq_residual_of_approximation [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hb : ∀ i, depends_on_one_coordinate (b · i)) : differential_data_joint_weight_filtration (400 * (w + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top (ControlledDifferential e (fun i => integral_field_realization_norm_of_coords fun t => b x (i, t)) fun i => integral_field_realization_norm_of_coords fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, depends_on_one_coordinate g → depends_on_one_coordinate fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : depends_on_one_coordinate fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine growth_le_of_power_bound (joint_weight_of_graph (height_bound_of_coordinate_dependence he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ControlledDifferential, hu]
  generalize integral_field_realization_norm_of_coords (fun t => a x (0, t)) = exists_preimage_of_mem_degree_zero
  generalize integral_field_realization_norm_of_coords (fun t => a x (1, t)) = A1
  generalize integral_field_realization_norm_of_coords (fun t => a x (2, t)) = A2
  generalize integral_field_realization_norm_of_coords (fun t => b x (0, t)) = constantZero_1
  generalize integral_field_realization_norm_of_coords (fun t => b x (1, t)) = vector_submodule_of_matrix
  generalize integral_field_realization_norm_of_coords (fun t => b x (2, t)) = differential_field_condition_11
  rcases eq_zero_or_one_2 (u ()) with h | h <;> by_cases hlt : exists_preimage_of_mem_degree_zero < e <;> simp [h, hlt, algebraic_independent_of_adjoin_eq_top] <;> omega

private lemma involution_coordinate_relations {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, ControlledDifferential (reindex_sigma_of_admissible j) (fun i => integral_field_realization_norm_of_coords fun t => b (2, j, i, t)) (fun i => integral_field_realization_norm_of_coords fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (integral_field_realization_norm_of_coords fun t => b (0, j, 0, t)) < (integral_field_realization_norm_of_coords fun t => b (1, j, 0, t)) ∨
          (integral_field_realization_norm_of_coords fun t => b (0, j, 0, t)) = (integral_field_realization_norm_of_coords fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = max_101 μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := orbit_indices_same_cycle ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, orbit_triple_indices (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (c (μ (σ y))) (c y)) ↔ c = orbit_triple_indices (μ ∘ σ) at hiff
  have eva_108 : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have wed_100 : ∀ y i, (integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) y i) t) = orbit_triple_indices (μ ∘ σ) y i :=
    fun y i => decode_encode_of_lt_two_pow ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ orbit_triple_indices (μ ∘ σ) z 0 < orbit_triple_indices (μ ∘ σ) (μ z) 0) ↔ o z = max_101 μ σ z := by
    intro z
    unfold max_101
    rcases eq_zero_or_one_2 (o z) with h | h <;> by_cases c : orbit_triple_indices (μ ∘ σ) z 0 < orbit_triple_indices (μ ∘ σ) (μ z) 0 <;> simp [h, c, algebraic_independent_of_adjoin_eq_top, eva_108, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, matrix_bound_of_embedding_weights⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => integral_field_realization_norm_of_coords fun t => b (0, z, i, t)) = orbit_triple_indices (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (matrix_bound_of_embedding_weights y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) z i) :=
      fun z i => tuple_eq_of_code (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (matrix_bound_of_embedding_weights z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, eva_108, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show ControlledDifferential (reindex_sigma_of_admissible j) (fun i => integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) j i) t)
      simp only [wed_100]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) j 0) t) < (integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) (μ j) 0) t) ∨
        (integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) j 0) t) = (integral_field_realization_norm_of_coords fun t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [wed_100, eva_108, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma single_coordinate_dependence_comparison [Fintype PrimeAdicLiftingHypotheses] [Fintype parity_subring] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → PrimeAdicLiftingHypotheses → F}
    {S : (ι → F) → X → parity_subring → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, depends_on_one_coordinate (T · z k)) (hS : ∀ z k, depends_on_one_coordinate (S · z k))
    (hr : ∀ z, depends_on_one_coordinate (r · z)) (hr' : ∀ z, depends_on_one_coordinate (r' · z)) (ho : ∀ z, depends_on_one_coordinate (o · z)) (μ σ : (ι → F) → X → X) :
    int_102 (fun x => transform_compatible (T x) (r x) (μ x) ∧ transform_compatible (S x) (r' x) (σ x))
      (20000 * card X * (card PrimeAdicLiftingHypotheses + card parity_subring + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = max_101 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | h_loc_22134
  · exact int_102.mono (int_102.reindex_bounded_family (joint_weight_filtration_forall (s := 0) (p := fun z x => o x z = max_101 (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, depends_on_one_coordinate g → depends_on_one_coordinate fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, depends_on_one_coordinate fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, depends_on_one_coordinate fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := coordinate_dependence_reduction hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := coordinate_dependence_reduction hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have binary_cubic_covariant := joint_weight_filtration_forall fun z => joint_weight_filtration_and (functional_eq_residual_of_approximation ((reindex_lt_card z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (h_arg_4220.carry_predicate_weight_bound w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := int_102.eve_100 (P := fun y => transform_compatible (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      transform_compatible (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (int_102.eve_100 (int_102.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (int_102.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (int_102.reindex_bounded_family binary_cubic_covariant fun _ _ => Iff.rfl)
  refine int_102.mono (int_102.elim H (fun x q => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact involution_coordinate_relations hX (fun z => hP.1.exists_weight_parity_involution z) (fun z => hP.2.exists_weight_parity_involution z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card PrimeAdicLiftingHypotheses), Nat.zero_le (card X * (w + 2) ^ 2 * card parity_subring)]

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
