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
    joint_weight_filtration (∑ j, s j) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) := joint_weight_filtration_congr (joint_weight_filtration.valuation_bound_finset_prod h) fun _ => (prod_indicator_eq_indicator_forall _).symm

lemma valuation_exponents_prod {s : J → ℕ} {Θ : J → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, has_prescribed_valuation_exponents (s j) (Θ j)) :
    has_prescribed_valuation_exponents (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, has_prescribed_valuation_exponents (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma existential_indicator_weight_bound [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : depends_on_one_coordinate o) :
    joint_weight_filtration (5 * card J + 1) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine joint_weight_filtration_congr (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound (card J) (a := fun _ => 0) (fun _ => depends_on_one_coordinate.const _) (fun i => ha (e i)) (depends_on_one_coordinate.const 0) ho)
    fun x => indicator_congr (iff_congr Iff.rfl ?_)
  have z : integral_field_realization_norm_of_coords (0 : Fin (card J) → F) = 0 := by simp [binary_encoding_eq_sum]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, binary_encoding_injective.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases eq_zero_or_one_2 (a x (e i)) with h | h <;> simp [h]

lemma threshold_indicator_weight_bound [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : depends_on_one_coordinate o)
    (blo_104 : card J < 2 ^ w) : joint_weight_filtration (1006 * (card J + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine growth_le_of_power_bound (joint_weight_of_graph (B := Fin w) (joint_weight_filtration_and (joint_weight_filtration_of_coordinate_dependence (fun j => (ha j).exists_polynomial_lift_with_support Sum.inl) fun i => depends_on_one_coordinate.exists_complex_lattice_realization (.inr i))
    (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (fun i => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w (min σ (card J)) i)) (fun i => depends_on_one_coordinate.exists_complex_lattice_realization (.inr i)) (depends_on_one_coordinate.const 0)
      (ho.exists_polynomial_lift_with_support Sum.inl))) (fun x => valuation_nat_cast_eq_one_of_ne_zero w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    decode_encode_of_lt_two_pow ((min_le_right σ _).trans_lt blo_104)]
  have e : integral_field_realization_norm_of_coords u = wt (a x) ↔ u = valuation_nat_cast_eq_one_of_ne_zero w (wt (a x)) := ⟨tuple_eq_of_code, fun h => h ▸ decode_encode_of_lt_two_pow ((le x).trans_lt blo_104)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : integral_field_realization_norm_of_coords u = wt (a x) := h
  have := le x
  change min σ (card J) < integral_field_realization_norm_of_coords u ↔ σ < wt (a x)
  omega

def signed_level_set_estimate (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev EquivariantFiltrationFamily (scaled_pair_sum : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // scaled_pair_sum r = some j}

variable {scaled_pair_sum : R → Option (ℕ × Bool)}
lemma embedding_weight_correction (κ : R → F) (j) : lie_102 scaled_pair_sum κ j = wt fun r : EquivariantFiltrationFamily scaled_pair_sum j => κ r := by
  rw [lie_102, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma fiber_card_le_2 : ∑ j : Fin k × Bool, card (EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma index_zero_or_selected (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, lie_102 scaled_pair_sum κ j = 0) ∨ ∃ i : Fin k × Bool, signed_level_set_estimate i₀ i = j := by
  by_cases h : ∃ r, scaled_pair_sum r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [signed_level_set_estimate]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma exists_large_selected_index (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ Num_100 σ scaled_pair_sum κ ↔ ∃ i : Fin k × Bool, σ < lie_102 scaled_pair_sum κ (signed_level_set_estimate i₀ i) := by
  simp only [Num_100, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := index_zero_or_selected hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma signed_level_embedding_bound (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := index_zero_or_selected hl j
  exacts [by simp [e], h i]

lemma card_bad_windows_le {σ₁ N : ℕ} (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, lie_102 scaled_pair_sum (κ q) j ≤ σ) : common_zero_iff_of_span_eq (fun q => ¬ Num_100 σ₁ scaled_pair_sum (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * common_zero_iff_of_span_eq (fun q => ¬ Num_100 σ₁ scaled_pair_sum (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i) := by
        rw [common_zero_iff_of_span_eq, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (exists_large_selected_index hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => lie_102 scaled_pair_sum (κ q) (signed_level_set_estimate i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma joint_weight_filtration_bound_1 [Nonempty ι] (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, depends_on_one_coordinate (κ · r)) (ho : depends_on_one_coordinate o) :
    joint_weight_filtration (3000 * (card R + (k + 1) * (w + 1))) fun x => algebraic_independent_of_adjoin_eq_top (o x = 1 ↔ ¬ Num_100 σ scaled_pair_sum (κ x)) := by
  refine growth_le_of_power_bound (joint_weight_of_graph (B := Fin k × Bool) (joint_weight_filtration_and (indicator_forall_weight_bound fun i => threshold_indicator_weight_bound (σ := σ)
    (fun r : EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i) => (hκ r).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (existential_indicator_weight_bound (fun i => depends_on_one_coordinate.exists_complex_lattice_realization (.inr i)) (ho.exists_polynomial_lift_with_support Sum.inl))) (fun x i => algebraic_independent_of_adjoin_eq_top (σ < lie_102 scaled_pair_sum (κ x) (signed_level_set_estimate i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← embedding_weight_correction, funext_iff, eq_indicator_iff_1, exists_large_selected_index hl]
    exact and_congr_right fun h => by simp only [h]
  · have := fiber_card_le_2 (scaled_pair_sum := scaled_pair_sum) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma prescribed_valuation_exponents {Q : Type} [Fintype Q] (hl : ∀ r j, scaled_pair_sum r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, depends_on_one_coordinate (κ · q r)) :
    has_prescribed_valuation_exponents (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ j, ∑ q : modular_matrix_space T × Q, lie_102 scaled_pair_sum (κ (x q.1) q.2) j ≤ σ) := by
  refine prescribed_exponents_mono_congr (valuation_exponents_prod fun i : Fin k × Bool => weight_threshold_indicator_bound (J := Q × EquivariantFiltrationFamily scaled_pair_sum (signed_level_set_estimate i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (fiber_card_le_2 (scaled_pair_sum := scaled_pair_sum) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_indicator_eq_indicator_forall, signed_level_embedding_bound hl]
    simp only [embedding_weight_correction, wt, card_filter, Fintype.sum_prod_type]

def exists_bounded_projection_code (e : PrimeAdicLiftingHypotheses ≃ Fin w) (n : ℕ) (t : PrimeAdicLiftingHypotheses) : F := valuation_nat_cast_eq_one_of_ne_zero w n (e t)
lemma eq_projection_code_iff (e : PrimeAdicLiftingHypotheses ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : PrimeAdicLiftingHypotheses → F) :
    t = exists_bounded_projection_code e n ↔ integral_field_realization_norm_of_coords (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, exists_bounded_projection_code] using decode_encode_of_lt_two_pow h, fun q => funext fun i => ?_⟩
  simpa [exists_bounded_projection_code] using congrFun (tuple_eq_of_code q) (e i)
lemma binary_encoding_inj_on (e : PrimeAdicLiftingHypotheses ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, exists_bounded_projection_code e a = exists_bounded_projection_code e b → a = b :=
  fun a ha b hb q => ((eq_projection_code_iff e (ha.trans_le h) _).1 rfl).symm.trans ((eq_projection_code_iff e (hb.trans_le h) _).1 q)

lemma finite_family_specialization_bound [Nonempty ι] [Fintype PrimeAdicLiftingHypotheses] (e : PrimeAdicLiftingHypotheses ≃ Fin w) (blo_104 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {c' : (ι → F) → J' → Bool ⊕ PrimeAdicLiftingHypotheses → F} (hc : ∀ j t, depends_on_one_coordinate (c · j t))
    (hc' : ∀ j t, depends_on_one_coordinate (c' · j t)) :
    joint_weight_filtration (10 * (card J + card J' + 1) * (w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (adic_lift_compatibility (exists_bounded_projection_code e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, matrix_reduction_of_auxiliary_bounds S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt blo_104
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine (independence_of_coordinate_norms (G := Fin (card J + 1)) (v := fun x g => matrix_reduction_of_auxiliary_bounds (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        integral_field_realization_norm_of_coords (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = exists_bounded_projection_code e (index_weight_1 j)) ∧
        (c' x j (.inl true) = 1 ↔ index_weight_1 j < n (.last _)))
    (joint_weight_of_coordinate_dependence (fun j => (hc j _).exists_polynomial_lift_with_support Sum.inl) fun t i => v (t, i))
    (joint_weight_filtration_congr (joint_weight_filtration_and
      (joint_weight_filtration_forall fun j => joint_weight_filtration_and (joint_weight_filtration_ternary ((hc j (.inl false)).exists_polynomial_lift_with_support Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (joint_weight_eq_indicator (fun i => (hc j (.inr (e.symm i))).exists_polynomial_lift_with_support Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (joint_weight_filtration_forall fun j => joint_weight_filtration_and
        (joint_weight_filtration_and (joint_weight_filtration_ternary ((hc' j (.inl false)).exists_polynomial_lift_with_support Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (joint_weight_eq_indicator (fun t => (hc' j (.inr t)).exists_polynomial_lift_with_support Sum.inl) fun t => .const (exists_bounded_projection_code e (index_weight_1 j) t)))
        (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (fun i => .const (valuation_nat_cast_eq_one_of_ne_zero w (index_weight_1 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).exists_polynomial_lift_with_support Sum.inl)))) fun x => ?_)).mono ?_ fun x => indicator_congr ?_
  · simp only [binary_encoding_injective.eq_iff, zero_ne_one, and_false, or_false, decode_encode_of_lt_two_pow ((index_weight_lt_card _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, matrix_reduction_of_auxiliary_bounds S (Fintype.equivFin J j).castSucc = exi_111 S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, matrix_reduction_of_auxiliary_bounds S (Fin.last (card J)) = common_zero_iff_of_span_eq S := reduction_eq_filter_card
    have lt_one_of_mul_lt_1 : ∀ (S : J → Prop) j, exi_111 S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => eq_projection_code_iff e (lt_one_of_mul_lt_1 S j) fun t => c x j (.inr t)]
    simp only [adic_lift_compatibility, funext_iff, lifted_test_vector, extend_boolean_coordinates, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, indicator_eq_one_eq_self,
      and_true, eq_indicator_iff_1]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {GradedDomain : (P ⊕ W₀ → F) → DifferentialHeightData} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma specialized_height_bound [Nonempty ι] (h : differential_data_joint_weight_filtration s GradedDomain) (ha : depends_on_one_coordinate a) (hp : ∀ i, depends_on_one_coordinate (p · i)) (hy : ∀ i, depends_on_one_coordinate (y · i)) :
    joint_weight_filtration (10 * card W₀ + 10 * s) fun x => specialized_height_data GradedDomain (a x) (p x) (y x) :=
  joint_weight_filtration_ite ha (joint_weight_eq_indicator hy fun _ => .const 0) ((joint_weight_filtration.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma specialize_height_bound [Nonempty ι] (h : differential_data_joint_weight_filtration s GradedDomain) (ha : depends_on_one_coordinate a) (hp : ∀ i, depends_on_one_coordinate (p · i)) (hy : ∀ i, depends_on_one_coordinate (y · i)) :
    joint_weight_filtration (10 * s + 10 * (card P + card W₀)) fun x => specialize_height_data GradedDomain (a x) (p x) (y x) :=
  joint_weight_filtration_ite ha ((joint_weight_filtration.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (joint_weight_filtration_and (joint_weight_eq_indicator hp fun _ => .const 0) (joint_weight_eq_indicator hy fun _ => .const 0))

end FiniteElimination
end
end Ari_102.PolynomialEliminationData
