module

public import P.PrimeIdealExtensionStep_M03968

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure PermutationTripleEncoding (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  scaled_pair_sum : ∀ b : J → Fin 3 → ℕ, (∀ y, ControlledDifferential (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma nonempty_permutation_triple_encoding (π : Equiv.Perm J) : Nonempty (PermutationTripleEncoding π) := by
  obtain ⟨a, σ, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_unique_controlled_labelling π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (le_one_sub_inv_mul s y).1, fun s y => (le_one_sub_inv_mul s y).2.1, fun s y => (le_one_sub_inv_mul s y).2.2.1,
    fun s y => (le_one_sub_inv_mul s y).2.2.2, iterate_two_pow_le_ack⟩

namespace PermutationTripleEncoding
variable {π : Equiv.Perm J} (C : PermutationTripleEncoding π) {k : ℕ}

def transformed_chart_value (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := valuation_nat_cast_eq_one_of_ne_zero k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma polynomial_pow_fix_iff_mul_vec_zero (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma action_ne_self {s y} (h : C.transformed_chart_value s y) : C.σ s y ≠ y := fun e => by simp [transformed_chart_value, e] at h
lemma transformed_chart_involution_iff_not {s y} (h : C.σ s y ≠ y) : C.transformed_chart_value s (C.σ s y) ↔ ¬ C.transformed_chart_value s y := by
  simp only [transformed_chart_value, C.inv, Ne, C.polynomial_pow_fix_iff_mul_vec_zero] at h ⊢; omega
lemma chart_indicator_eq (s y) : (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y) + algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s (C.σ s y)) : F) = algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.transformed_chart_value s y := fun t => C.action_ne_self t h
    simp [h, this]
  · by_cases t : C.transformed_chart_value s y <;> simp [C.transformed_chart_involution_iff_not h, h, t]
lemma level_coordinate_eq (hk : card J ≤ 2 ^ k) (y b i) : signed_level_set_estimate (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  decode_encode_of_lt_two_pow ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma transformed_chart_cond (hk : card J ≤ 2 ^ k) (e s y b) :
    valuation_det_le_of_span e (C.u k y) (some (s, b)) = algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s (cond b y (C.σ s y))) := by
  cases b <;> simp [valuation_det_le_of_span, C.level_coordinate_eq hk, transformed_chart_value, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma chart_fiber_iff (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y)) = indexed_field_value e₁ (C.u k z) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, valuation_nat_cast_eq_one_of_ne_zero k (C.a i j) t = valuation_nat_cast_eq_one_of_ne_zero k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← binary_encoding_injective.eq_iff, decode_encode_of_lt_two_pow ((C.lt ..).trans_le hk), decode_encode_of_lt_two_pow ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.polynomial_pow_fix_iff_mul_vec_zero s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.transformed_chart_value s y <;> by_cases b : C.transformed_chart_value s z <;>
    simp only [funext_iff, indexed_field_value, indicator_eq_one_iff_2, a, b, ite_true, ite_false, ext_derivation_quotient, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold transformed_chart_value at a b <;> grind

end PermutationTripleEncoding

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure IndexedClassPresentation (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma IndexedClassPresentation.arithmeticAction_1 {c : J → Option (Bool × Fin τ) → F} (h : IndexedClassPresentation c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def relation_generator_set (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × weighted_index_family R w → F) (p : (J × EvenHeightInequalities R) × differential_growth_estimate R τ w) : F :=
  slice_intersection_dimension_bound e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (valuation_det_le_of_span (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma signed_level_set_dichotomy (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × weighted_index_family R w → F}
    (h1 : ∀ j, ControlledDifferential (Fintype.equivFin J j) (signed_level_set_estimate (u j) true) (signed_level_set_estimate (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : IntegralFieldRealization (relation_generator_set e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [field_realization_eq_coordinates] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, evr_100, blm_100, def_100, par_102, -⟩ := of_indicator_ne_zero h3 (z, .inl false) t
      rw [funext_iff] at blm_100 par_102
      rcases s with (_ | _) | s
      · exact absurd rfl def_100
      · rw [← (h.tag z j t evr_100).1 fun i => blm_100 (.inr i)]
        exact ((ext_derivation_quotient e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 par_102 p).symm
      · simpa [relation_generator_set, slice_intersection_dimension_bound] using blm_100 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.scaled_pair_sum fun z => signed_level_set_estimate (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [signed_level_set_estimate, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (tuple_eq_of_code (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (tuple_eq_of_code (this _ i)) j)

lemma indicator_coefficient_sum (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) :
    tagged_family_compatible (fun p : J × Bool => c p.1 none = 1) (fun p => algebraic_independent_of_adjoin_eq_top p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (algebraic_independent_of_adjoin_eq_top (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (compatibility_iff_eq_on_active_indices (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [PermutationTripleEncoding.u])
  rintro ⟨y, b⟩ t
  have t' := (h.arithmeticAction_1 (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.arithmeticAction_1 y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.arithmeticAction_1 y).2 t)
  have := h.tag z _ t₁ ((h.arithmeticAction_1 y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma tagged_family_compatibility (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (eigenvalue_valuation_eq_of_integral_left_mul : J → V) :
    tagged_family_compatible (fun y => algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y))
      (fun y => Sum.elim (fun i => (algebraic_independent_of_adjoin_eq_top (some (s, o) = i) : F)) (indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y)))) eigenvalue_valuation_eq_of_integral_left_mul ↔
    ∀ y, algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → eigenvalue_valuation_eq_of_integral_left_mul y = eigenvalue_valuation_eq_of_integral_left_mul (C.σ s y) := by
  refine compatibility_iff_eq_on_active_indices (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := of_indicator_ne_zero (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.chart_fiber_iff e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.transformed_chart_value s y <;> simp [C.transformed_chart_involution_iff_not n', a]

lemma relation_generator_indicator (hk : card J ≤ 2 ^ k) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    IntegralFieldRealization (relation_generator_set e₁ e₂ e₃ c (C.u k) m) = algebraic_independent_of_adjoin_eq_top (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [field_realization_eq_coordinates]
  refine indicator_congr ?_
  rw [tagged_family_compatible_iff_blocks (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (indicator_eq_one_iff_2.1 (this.symm.trans (indicator_eq_one_iff_2.2 rfl))).symm), Option.forall]
  refine (and_iff_right (indicator_coefficient_sum e₂ h C)).trans ?_
  simp only [Function.comp_def, relation_generator_set, slice_intersection_dimension_bound, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.transformed_chart_cond hk, C.chart_indicator_eq, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (tagged_family_compatibility e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (ext_derivation_quotient e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((tagged_family_compatibility e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((tagged_family_compatibility e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma residual_weight_eq (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (y s o) :
    relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [relation_generator_set, slice_intersection_dimension_bound, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.transformed_chart_cond hk, C.chart_indicator_eq]
lemma chart_false_coordinate_eval (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (y s o) :
    relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y) := by
  simp only [relation_generator_set, slice_intersection_dimension_bound, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.transformed_chart_cond hk]
lemma relation_generator_left_value (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × weighted_index_family R w → F) (y b) :
    relation_generator_set e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
