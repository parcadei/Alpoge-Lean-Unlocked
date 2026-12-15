module
public import P.OperatorFamilyLipschitzBound_M50767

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
open dedekind_bound_1
variable [Val] {ι J J' R PrimeAdicLiftingHypotheses P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma indicator_forall_weight_bound {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, joint_weight_filtration (s j) fun x => algebraic_independent_of_adjoin_eq_top (p j x)) :
    joint_weight_filtration (∑ j, s j) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) := by
  exact (joint_weight_filtration.valuation_bound_finset_prod h).mono le_rfl fun x => prod_indicator_eq_indicator_forall _

lemma valuation_exponents_prod {s : J → ℕ} {Θ : J → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, has_prescribed_valuation_exponents (s j) (Θ j)) :
    has_prescribed_valuation_exponents (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, has_prescribed_valuation_exponents (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_one (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma existential_indicator_weight_bound [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : depends_on_one_coordinate o) :
    joint_weight_filtration (5 * card J + 1) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := h_arg_4220.carry_predicate_weight_bound (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.depends_on_one_coordinate.const 0) (fun i => ha _) (Comp.depends_on_one_coordinate.const 0) ho
  refine joint_weight_filtration_congr H fun x => indicator_congr (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), integral_field_realization_norm_of_coords b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← binary_encoding_injective.eq_iff, show integral_field_realization_norm_of_coords (fun _ : Fin _ => (0 : F)) = 0 by simp [binary_encoding_eq_sum]]
  rw [show integral_field_realization_norm_of_coords (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (eq_zero_or_one_2 _).resolve_left hj⟩

lemma threshold_indicator_weight_bound [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J < 2 ^ w) : joint_weight_filtration (1006 * (card J + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) blo_104
  have hW := joint_weight_filtration_of_coordinate_dependence (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).exists_polynomial_lift_with_support _) (fun i => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)
  have hC := h_arg_4220.carry_predicate_weight_bound w (ι := ι ⊕ Fin w) (a := fun _ => valuation_nat_cast_eq_one_of_ne_zero w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.depends_on_one_coordinate.const _)
    (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (Comp.depends_on_one_coordinate.const 0) (ho.exists_polynomial_lift_with_support _)
  have H := joint_weight_of_graph (q := fun x => o x = 1 ↔ σ < wt (a x)) (joint_weight_filtration_and hW hC) (fun x => valuation_nat_cast_eq_one_of_ne_zero w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx blo_104
      show (integral_field_realization_norm_of_coords b = wt (a x) ∧ (o x = 1 ↔ integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (min σ (card J))) < integral_field_realization_norm_of_coords b ∨
        integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (min σ (card J))) = integral_field_realization_norm_of_coords b ∧ (0 : F) = 1)) ↔ _
      simp only [decode_encode_of_lt_two_pow hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨tuple_eq_of_code h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨decode_encode_of_lt_two_pow hw, h2.trans ?_⟩
        rw [decode_encode_of_lt_two_pow hw]; omega
  exact growth_le_of_power_bound H (by simp only [Fintype.card_fin]; omega)

def signed_level_set_estimate (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev EquivariantFiltrationFamily (scaled_pair_sum : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // scaled_pair_sum r = some j}

variable {scaled_pair_sum : R → Option (ℕ × Bool)}
lemma embedding_weight_correction (κ : R → F) (j) : lie_102 scaled_pair_sum κ j = wt fun r : EquivariantFiltrationFamily scaled_pair_sum j => κ r := by
  simp only [lie_102, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => scaled_pair_sum r = some j) (fun r => κ r = 1))).symm
lemma fiber_card_le_2 : ∑ j : Fin k × Bool, card (EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : signed_level_set_estimate i₀ i = signed_level_set_estimate i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [signed_level_set_estimate, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma index_zero_or_selected (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, lie_102 scaled_pair_sum κ j = 0) ∨ ∃ i : Fin k × Bool, signed_level_set_estimate i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [lie_102, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma exists_large_selected_index (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ Num_100 σ scaled_pair_sum κ ↔ ∃ i : Fin k × Bool, σ < lie_102 scaled_pair_sum κ (signed_level_set_estimate i₀ i) := by
  simp only [Num_100, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases index_zero_or_selected hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma signed_level_embedding_bound (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases index_zero_or_selected hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma card_bad_windows_le {σ₁ N : ℕ} (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) : common_zero_iff_of_span_eq (fun q => ¬ Num_100 σ₁ scaled_pair_sum (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * common_zero_iff_of_span_eq (fun q => ¬ Num_100 σ₁ scaled_pair_sum (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i) := by
    unfold common_zero_iff_of_span_eq
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ Num_100 σ₁ scaled_pair_sum (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (exists_large_selected_index hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma joint_weight_filtration_bound_1 [Nonempty ι] (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, depends_on_one_coordinate (κ · r)) (ho : depends_on_one_coordinate o) :
    joint_weight_filtration (3000 * (card R + (k + 1) * (w + 1))) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ ¬ Num_100 σ scaled_pair_sum (κ x)) := by
  have H1 := indicator_forall_weight_bound (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    threshold_indicator_weight_bound (σ := σ) (J := EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).exists_polynomial_lift_with_support _) (Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := existential_indicator_weight_bound (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (ho.exists_polynomial_lift_with_support _)
  have H := joint_weight_of_graph (q := fun x => o x = 1 ↔ ¬ Num_100 σ scaled_pair_sum (κ x)) (joint_weight_filtration_and H1 H2)
    (fun x i => algebraic_independent_of_adjoin_eq_top (σ < lie_102 scaled_pair_sum (κ x) (signed_level_set_estimate i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← embedding_weight_correction, exists_large_selected_index hl, funext_iff, eq_indicator_iff_1]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine growth_le_of_power_bound H ?_
  have hs := fiber_card_le_2 (scaled_pair_sum := scaled_pair_sum) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma prescribed_valuation_exponents {Q : Type} [Fintype Q] (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, depends_on_one_coordinate (κ · q r)) :
    has_prescribed_valuation_exponents (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q : modular_matrix_space T × Q, lie_102 scaled_pair_sum (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, has_prescribed_valuation_exponents (10 ^ 5 * (card (Q × EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i)) + (T + 1) ^ 2))
      fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∑ g, wt (fun p : Q × EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact weight_threshold_indicator_bound (ι := ι) (T := T) (J := Q × EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have differential_height_finset_prod : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine prescribed_exponents_mono_congr (valuation_exponents_prod hb) ?_ fun x => ?_
  · have hs := fiber_card_le_2 (scaled_pair_sum := scaled_pair_sum) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [prod_indicator_eq_indicator_forall]
    refine indicator_congr ((signed_level_embedding_bound hl (fun q : modular_matrix_space T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [embedding_weight_correction]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (differential_height_finset_prod fun (q : Q) (r : EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i)) => κ (x g) q r).symm))

def exists_bounded_projection_code (e : PrimeAdicLiftingHypotheses ≃ Fin w) (n : ℕ) (t : PrimeAdicLiftingHypotheses) : F := valuation_nat_cast_eq_one_of_ne_zero w n (e t)
lemma eq_projection_code_iff (e : PrimeAdicLiftingHypotheses ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : PrimeAdicLiftingHypotheses → F) :
    t = exists_bounded_projection_code e n ↔ integral_field_realization_norm_of_coords (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [exists_bounded_projection_code, Equiv.apply_symm_apply]
    exact decode_encode_of_lt_two_pow h
  · intro ht
    funext t'
    simpa [exists_bounded_projection_code] using congrFun (tuple_eq_of_code ht) (e t')
lemma binary_encoding_inj_on (e : PrimeAdicLiftingHypotheses ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, exists_bounded_projection_code e a = exists_bounded_projection_code e b → a = b := by
  intro a ha b hb hab
  have h1 := (eq_projection_code_iff e (lt_of_lt_of_le ha h) (exists_bounded_projection_code e a)).1 rfl
  have h2 := (eq_projection_code_iff e (lt_of_lt_of_le hb h) (exists_bounded_projection_code e a)).1 hab
  exact h1.symm.trans h2

lemma finite_family_specialization_bound [Nonempty ι] [Fintype PrimeAdicLiftingHypotheses] (e : PrimeAdicLiftingHypotheses ≃ Fin w) (blo_104 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {c' : (ι → F) → J' → Bool ⊕ PrimeAdicLiftingHypotheses → F} (hc : ∀ j t, depends_on_one_coordinate (c · j t))
    (hc' : ∀ j t, depends_on_one_coordinate (c' · j t)) :
    joint_weight_filtration (10 * (card J + card J' + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility (exists_bounded_projection_code e) (c x) (c' x)) := by
  have h_le_1872 : card PrimeAdicLiftingHypotheses = w := by simpa using Fintype.card_congr e
  have Hc := joint_weight_of_coordinate_dependence (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).exists_polynomial_lift_with_support _) (fun t k => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)
  have Hn : ∀ j : J, joint_weight_filtration (1 + card PrimeAdicLiftingHypotheses) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      algebraic_independent_of_adjoin_eq_top (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => joint_weight_filtration_and (joint_weight_filtration_ternary (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).exists_polynomial_lift_with_support _)
        (Comp.depends_on_one_coordinate.const 0) (Comp.depends_on_one_coordinate.const 0) fun a _ _ => a = 0)
      (joint_weight_filtration_congr (joint_weight_eq_indicator (K := PrimeAdicLiftingHypotheses) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).exists_polynomial_lift_with_support _)
        (fun t => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)) fun y => indicator_congr funext_iff.symm)
  have finite_place_sum : ∀ j' : J', joint_weight_filtration (1 + (card PrimeAdicLiftingHypotheses + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      algebraic_independent_of_adjoin_eq_top (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j')) < integral_field_realization_norm_of_coords (fun i => y (.inr (Fin.last _, i))) ∨
          integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j')) = integral_field_realization_norm_of_coords (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => joint_weight_filtration_and (joint_weight_filtration_ternary (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).exists_polynomial_lift_with_support _)
        (Comp.depends_on_one_coordinate.const 0) (Comp.depends_on_one_coordinate.const 0) fun a _ _ => a = 1)
      (joint_weight_filtration_and (joint_weight_filtration_congr (joint_weight_eq_indicator (K := PrimeAdicLiftingHypotheses) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j') (e t)) (fun t => (hc' j' _).exists_polynomial_lift_with_support _) (fun t => Comp.depends_on_one_coordinate.const _))
          fun y => indicator_congr funext_iff.symm)
        (h_arg_4220.carry_predicate_weight_bound w (a := fun _ => valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.depends_on_one_coordinate.const _)
          (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _) (Comp.depends_on_one_coordinate.const 0) ((hc' j' _).exists_polynomial_lift_with_support _)))
  have H := independence_of_coordinate_norms (G := Fin (card J + 1)) (w := w)
    (v := fun x g => matrix_reduction_of_auxiliary_bounds (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) blo_104)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = valuation_nat_cast_eq_one_of_ne_zero w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ index_weight_1 j' < n (Fin.last _)))
    Hc (joint_weight_filtration_congr (joint_weight_filtration_and (joint_weight_filtration_forall Hn) (joint_weight_filtration_forall finite_place_sum)) fun y => indicator_congr ?_)
  · refine growth_le_of_power_bound (joint_weight_filtration_congr H fun x => indicator_congr ?_) ?_
    · have hrk : ∀ j, exi_111 (fun j => c x j (.inl true) = 1) j =
          matrix_reduction_of_auxiliary_bounds (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have uniform_point_valuation_bound : matrix_reduction_of_auxiliary_bounds (fun j => c x j (.inl true) = 1) (card J) = common_zero_iff_of_span_eq fun j => c x j (.inl true) = 1 := by
        rw [reduction_eq_filter_card]; unfold common_zero_iff_of_span_eq; convert rfl
      simp only [adic_lift_compatibility, lifted_test_vector, extend_boolean_coordinates, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, exists_bounded_projection_code, indicator_eq_one_eq_self, Fin.val_castSucc, Fin.val_last, uniform_point_valuation_bound, eq_indicator_iff_1, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, h_le_1872]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = valuation_nat_cast_eq_one_of_ne_zero w (integral_field_realization_norm_of_coords fun i => y (.inr (g, i))) i := fun g i => congrFun (tuple_eq_of_code (a := fun i => y (.inr (g, i))) rfl) i
    have exists_bounded_automorphy_factor_1 : ∀ j' : J', index_weight_1 j' < 2 ^ w := fun j' => lt_of_lt_of_le (index_weight_lt_card j') hJ'
    simp only [decode_encode_of_lt_two_pow (exists_bounded_automorphy_factor_1 _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma specialized_height_bound [Nonempty ι] (h : differential_data_joint_weight_filtration s GradedDomain) (ha : depends_on_one_coordinate a) (hp : ∀ i, depends_on_one_coordinate (p · i)) (hy : ∀ i, depends_on_one_coordinate (y · i)) :
    joint_weight_filtration (10 * card W₀ + 10 * s) fun x => specialized_height_data GradedDomain (a x) (p x) (y x) := by
  have hl : ∀ i, depends_on_one_coordinate fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact joint_weight_filtration_congr (joint_weight_filtration_ite ha (joint_weight_eq_indicator hy fun _ => Comp.depends_on_one_coordinate.const 0) ((joint_weight_filtration.lift h).comp hl)) fun x => rfl
lemma specialize_height_bound [Nonempty ι] (h : differential_data_joint_weight_filtration s GradedDomain) (ha : depends_on_one_coordinate a) (hp : ∀ i, depends_on_one_coordinate (p · i)) (hy : ∀ i, depends_on_one_coordinate (y · i)) :
    joint_weight_filtration (10 * s + 10 * (card P + card W₀)) fun x => specialize_height_data GradedDomain (a x) (p x) (y x) := by
  have hl : ∀ i, depends_on_one_coordinate fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact joint_weight_filtration_congr (joint_weight_filtration_ite ha ((joint_weight_filtration.lift h).comp hl)
    (joint_weight_filtration_and (joint_weight_eq_indicator hp fun _ => Comp.depends_on_one_coordinate.const 0) (joint_weight_eq_indicator hy fun _ => Comp.depends_on_one_coordinate.const 0))) fun x => rfl

end FiniteElimination
end
end Ari_102.PolynomialEliminationData
