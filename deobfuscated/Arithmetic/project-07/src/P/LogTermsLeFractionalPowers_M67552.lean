module

public import P.LocalizedIndicatorWeightSubEq_M05497
public import P.ReindexSigmaOfAdmissible_M08076
public import P.ExistsCombinedThetaData_M77173

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J PrimeAdicLiftingHypotheses Kg : Type} [Fintype J]

def permute_signed_indices (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def boolean_coordinate_1 (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def adic_coordinate_extension (w : ℕ) (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (z : J × Bool) : PrimeAdicLiftingHypotheses ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then valuation_nat_cast_eq_one_of_ne_zero w (cond z.2 1 0) i else valuation_nat_cast_eq_one_of_ne_zero w (reindex_sigma_of_admissible z.1 + 2) i

lemma transform_compatible_of_involution {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {π : J → J} (h : PositiveTraceInvolution d π) :
    transform_compatible (adic_coordinate_extension w d) (boolean_coordinate_1 d) (permute_signed_indices d π) := by
  have poly_prime_of_valuation_test : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => valuation_nat_cast_eq_one_of_ne_zero w a i) = (fun i => valuation_nat_cast_eq_one_of_ne_zero w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← decode_encode_of_lt_two_pow (ha.trans_le hw), show valuation_nat_cast_eq_one_of_ne_zero w a = valuation_nat_cast_eq_one_of_ne_zero w b from e, decode_encode_of_lt_two_pow (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := reindex_lt_card i; have := reindex_lt_card j; have := small a; have := small b
  simp only [adic_coordinate_extension, boolean_coordinate_1, permute_signed_indices, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [poly_prime_of_valuation_test _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [compatible_rows, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, injective_sigma_reindex.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma transform_compatible_tail {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, integral_field_realization_norm_of_coords (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    transform_compatible (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, binary_value_succ, binary_value_succ, ← binary_encoding_injective.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma permutation_cycle_constraint {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j derivation_coordinate_eq_sum).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j deriv_eq_sub_base_value, hs, (hA j derivation_coordinate_eq_sum).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg]

def addition_formula_derivatives (c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype PrimeAdicLiftingHypotheses] in
lemma exists_matching_color_rows (c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) (i j : J) : integral_field_realization_norm_of_coords (addition_formula_derivatives c i) = integral_field_realization_norm_of_coords (addition_formula_derivatives c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [binary_encoding_injective.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [addition_formula_derivatives]

def signed_index (z : J × Bool) : ℕ := cond z.2 (card J) 0 + reindex_sigma_of_admissible z.1
lemma signed_index_injective : (signed_index : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := reindex_lt_card i; have := reindex_lt_card j
  cases a <;> cases b <;> simp only [signed_index, cond] at h
  exacts [by rw [injective_sigma_reindex (show reindex_sigma_of_admissible i = reindex_sigma_of_admissible j by omega)], by omega, by omega, by rw [injective_sigma_reindex (show reindex_sigma_of_admissible i = reindex_sigma_of_admissible j by omega)]]
lemma signed_index_lt_twice_card (z : J × Bool) : signed_index z < 2 * card J := by
  have := reindex_lt_card z.1
  unfold signed_index
  cases z.2 <;> simp only [cond] <;> omega

lemma log_terms_le_fractional_powers {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma finite_encoding_bound_1 {σ : ℕ} (blo_104 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) x / 2 =
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) y / 2 ∧
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) x % 2 ≠
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) y % 2 ↔ y = ν c x) :
    int_102 (fun x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J → F => PositiveTraceInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      max_101 (permute_signed_indices (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, joint_weight_filtration_one, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (log_terms_le_fractional_powers blo_104).1
  have hd : ∀ z : J × Bool, signed_index z < 2 ^ (σ + 2) := fun z => (signed_index_lt_twice_card z).trans (log_terms_le_fractional_powers blo_104).1
  have f1 : differential_data_joint_weight_filtration _ fun x => algebraic_independent_of_adjoin_eq_top (∀ z, u x z (.inl false) = boolean_coordinate_1 (d x) z) := joint_weight_filtration_forall fun z =>
    joint_weight_filtration_ternary (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := finite_encoding_dependence hX signed_index_injective hd (k := fun x z => addition_formula_derivatives (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .exists_complex_lattice_realization _) fun _ _ => .exists_complex_lattice_realization _
  have map_ring_bifiltration_exp_mul_exp := single_coordinate_dependence_comparison hX (T := fun x => adic_coordinate_extension (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.exists_complex_lattice_realization _, depends_on_one_coordinate.map (Φ := (d · z.1 (.inl true))) (.exists_complex_lattice_realization _) fun a => if a = 1 then _ else _])
    (fun _ _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _)
    (fun x => permute_signed_indices (d x) (π (c x))) fun x => ν (c x)
  have lie_bracket_matrix_intertwine : differential_data_joint_weight_filtration _ fun x : ι → F => algebraic_independent_of_adjoin_eq_top (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) fun o a r => o = a + r
  refine (int_102.elim ((int_102.reindex_bounded_family (joint_weight_filtration_and f1 f2) fun _ _ => .rfl).eve_100 ((map_ring_bifiltration_exp_mul_exp.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).eve_100 (int_102.reindex_bounded_family lie_bracket_matrix_intertwine fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (max_101 (permute_signed_indices (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (boolean_coordinate_1 (fun j k => x (.inl (j, .inl k))) t.1))
      (valuation_nat_cast_eq_one_of_ne_zero (σ + 2) (localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + signed_index z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact transform_compatible_of_involution (log_terms_le_fractional_powers blo_104).2 h.1
  · exact transform_compatible_tail h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card PrimeAdicLiftingHypotheses = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (tuple_eq_of_code (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => decode_encode_of_lt_two_pow ((indicator_index_le_rank _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma modular_transition {σ : ℕ} (blo_104 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J → F,
    Mie_100 (10 ^ 8 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 3) t ∧ ∀ c, lifting_coefficient_condition (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_rows (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => exi_104 fun j k => c (j, .inl k)
  choose ν denominator_ne_zero_and_spec h_loc_23940 h_le_8749 using fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => exists_block_reindexing (fun j => integral_field_realization_norm_of_coords (addition_formula_derivatives c j)) signed_index_injective
    (W := 2 ^ (σ + 2)) (fun z => (signed_index_lt_twice_card z).trans (log_terms_le_fractional_powers blo_104).1) fun i j => by
      have := reindex_lt_card i
      simp only [signed_index, cond]; omega
  have exists_orbit_parameters : differential_data_joint_weight_filtration _ fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition fun j k => c (j, .inl k)) :=
    joint_weight_filtration_congr (joint_weight_filtration_reindex (joint_weight_bound (Kv := Empty) le_rfl blo_104 le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [IntegralFieldRealization]
  have operator_family_lipschitz_bound := int_102.lie_word_functional_of_graph_condition (g := fun c j => max_101 (permute_signed_indices (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) exists_orbit_parameters ((finite_encoding_bound_1 blo_104 π ν denominator_ne_zero_and_spec).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, lie_word_functional_mono operator_family_lipschitz_bound ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card PrimeAdicLiftingHypotheses = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := transform_compatible_of_involution (log_terms_le_fractional_powers blo_104).2 (hπ c hc)
  have dot_product_singleton_words := transform_compatible_tail (w := σ + 1) (fun z => decode_encode_of_lt_two_pow ((indicator_index_le_rank _ z).trans_lt
    (by simpa [mul_comm] using (log_terms_le_fractional_powers blo_104).1))) (denominator_ne_zero_and_spec c)
  have fl := involution_index_succ m1.exists_weight_parity_involution m1.eval_ne_zero_iff_eventually dot_product_singleton_words.exists_weight_parity_involution dot_product_singleton_words.eval_ne_zero_iff_eventually
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [permute_signed_indices, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine permutation_cycle_constraint (v := v - ρ) (Function.Involutive.injective dot_product_singleton_words.exists_weight_parity_involution) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (exists_matching_color_rows c _ _).1 (h_loc_23940 c (j, false))
      simpa only [this.1, this.2] using h
    · refine h_le_8749 c i j ((exists_matching_color_rows c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
