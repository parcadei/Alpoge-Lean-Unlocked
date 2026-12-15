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
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := exists_unique_controlled_labelling π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace PermutationTripleEncoding
variable {π : Equiv.Perm J} (C : PermutationTripleEncoding π) {k : ℕ}

def transformed_chart_value (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := valuation_nat_cast_eq_one_of_ne_zero k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma polynomial_pow_fix_iff_mul_vec_zero (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma action_ne_self {s y} (h : C.transformed_chart_value s y) : C.σ s y ≠ y :=
  fun e => by simp [transformed_chart_value, e] at h
lemma transformed_chart_involution_iff_not {s y} (h : C.σ s y ≠ y) : C.transformed_chart_value s (C.σ s y) ↔ ¬ C.transformed_chart_value s y := by
  have := (C.polynomial_pow_fix_iff_mul_vec_zero s y).not.1 h
  simp only [transformed_chart_value, C.inv]; omega
lemma chart_indicator_eq (s y) : (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y) + algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s (C.σ s y)) : F) = algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, indicator_eq_zero_of_not fun r => C.action_ne_self r h]
  · rw [indicator_eq_one_of_true (p := C.σ s y ≠ y) h, indicator_congr (C.transformed_chart_involution_iff_not h)]
    by_cases r : C.transformed_chart_value s y <;> simp [r]
lemma level_coordinate_eq (hk : card J ≤ 2 ^ k) (y b i) : signed_level_set_estimate (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [signed_level_set_estimate, PermutationTripleEncoding.u]; exact decode_encode_of_lt_two_pow ((C.lt _ _).trans_le hk)
lemma transformed_chart_cond (hk : card J ≤ 2 ^ k) (e s y b) :
    valuation_det_le_of_span e (C.u k y) (some (s, b)) = algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s (cond b y (C.σ s y))) := by
  cases b <;> simp [valuation_det_le_of_span, C.level_coordinate_eq hk, transformed_chart_value, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma cast_eq_iff_coordinate_eq (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    valuation_nat_cast_eq_one_of_ne_zero k (C.a y i) = valuation_nat_cast_eq_one_of_ne_zero k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← decode_encode_of_lt_two_pow ((C.lt y i).trans_le hk), e, decode_encode_of_lt_two_pow ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma indexed_field_value_formula (s y) : indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y)) =
    Function.extend e₁ (fun q => valuation_nat_cast_eq_one_of_ne_zero k (C.a (cond q.1 (if C.transformed_chart_value s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.transformed_chart_value s y <;>
    simp only [indexed_field_value, r, indicator_true, false_indicator_eq_zero, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [PermutationTripleEncoding.u, C.pos]
lemma chart_fiber_iff (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y)) = indexed_field_value e₁ (C.u k z) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.polynomial_pow_fix_iff_mul_vec_zero s y).not.1 n
  have := C.transformed_chart_involution_iff_not n
  rw [C.indexed_field_value_formula e₁, C.indexed_field_value_formula e₁]
  refine (funext_iff.trans (ext_derivation_quotient e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.cast_eq_iff_coordinate_eq hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.transformed_chart_value s y <;> by_cases r2 : C.transformed_chart_value s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end PermutationTripleEncoding

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure IndexedClassPresentation (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma IndexedClassPresentation.arithmeticAction_1 {c : J → Option (Bool × Fin τ) → F} (h : IndexedClassPresentation c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def relation_generator_set (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × weighted_index_family R w → F) (p : (J × EvenHeightInequalities R) × differential_growth_estimate R τ
    w) : F :=
  slice_intersection_dimension_bound e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (valuation_det_le_of_span (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma signed_level_set_dichotomy (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    weighted_index_family R w → F}
    (h1 : ∀ j, ControlledDifferential (Fintype.equivFin J j) (signed_level_set_estimate (u j) true) (signed_level_set_estimate (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : IntegralFieldRealization (relation_generator_set e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [field_realization_eq_coordinates] at h3; replace h3 := Ari_102.PolynomialEliminationData.of_indicator_ne_zero h3
  have transcendence_basis_specialization_step : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((ext_derivation_quotient e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [relation_generator_set, slice_intersection_dimension_bound] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.scaled_pair_sum fun z => signed_level_set_estimate (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show signed_level_set_estimate (u (π y)) true = signed_level_set_estimate (u y) false from
      funext fun i => congrArg integral_field_realization_norm_of_coords (funext fun j => transcendence_basis_specialization_step y (i, j))] at this
  have hl : ∀ z b i, signed_level_set_estimate (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [signed_level_set_estimate, transcendence_basis_specialization_step, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (tuple_eq_of_code (hl z b i)) j

lemma indicator_coefficient_sum (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) :
    tagged_family_compatible (fun p : J × Bool => c p.1 none = 1) (fun p => algebraic_independent_of_adjoin_eq_top p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (algebraic_independent_of_adjoin_eq_top (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.arithmeticAction_1 _).1 (by rwa [hi])
  refine (compatibility_iff_eq_on_active_indices (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [PermutationTripleEncoding.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.arithmeticAction_1 y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.arithmeticAction_1 y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma tagged_family_compatibility (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (eigenvalue_valuation_eq_of_integral_left_mul : J → V) :
    tagged_family_compatible (fun y => algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value
            s y))
      (fun y => Sum.elim (fun i => (algebraic_independent_of_adjoin_eq_top (some (s, o) = i) : F)) (indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s
          y)))) eigenvalue_valuation_eq_of_integral_left_mul ↔
    ∀ y, algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → eigenvalue_valuation_eq_of_integral_left_mul y = eigenvalue_valuation_eq_of_integral_left_mul (C.σ s y) := by
  have n : ∀ y, algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => Ari_102.PolynomialEliminationData.of_indicator_ne_zero (left_ne_zero_of_mul_eq_one a)
  refine compatibility_iff_eq_on_active_indices (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show algebraic_independent_of_adjoin_eq_top (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.transformed_chart_value s y <;> simp [r, C.transformed_chart_involution_iff_not (n y a)]
  · rw [← C.chart_fiber_iff e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma relation_generator_indicator (hk : card J ≤ 2 ^ k) (h : IndexedClassPresentation c π) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    IntegralFieldRealization (relation_generator_set e₁ e₂ e₃ c (C.u k) m) = algebraic_independent_of_adjoin_eq_top (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (algebraic_independent_of_adjoin_eq_top (some (s, o) = i) : F)) (indexed_field_value e₁ (C.u k y) s (algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [relation_generator_set, slice_intersection_dimension_bound, C.transformed_chart_cond hk]
  have uniform_bound_self_adjoint_integral_matrix : ∀ y s o, relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [relation_generator_set, slice_intersection_dimension_bound, C.transformed_chart_cond hk, C.chart_indicator_eq]
  have sr : ∀ y s o, relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y) := by
    intro y s o; simp [relation_generator_set, slice_intersection_dimension_bound, C.transformed_chart_cond hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × EvenHeightInequalities R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [field_realization_eq_coordinates]; refine indicator_congr ((tagged_family_compatible_iff_blocks E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, relation_generator_set, slice_intersection_dimension_bound] at this ⊢
    first | exact (Ari_102.PolynomialEliminationData.indicator_eq_one_iff_2.1 this.symm).symm | exact (Ari_102.PolynomialEliminationData.indicator_eq_one_iff_2.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, uniform_bound_self_adjoint_integral_matrix, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (ext_derivation_quotient e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((tagged_family_compatibility e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, uniform_bound_self_adjoint_integral_matrix, sr, st] at H1
      exact congrFun ((tagged_family_compatibility e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact indicator_coefficient_sum e₂ h C
    simp only [Function.comp_def, E, uniform_bound_self_adjoint_integral_matrix, sr, st]
    refine (tagged_family_compatibility e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma residual_weight_eq (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (y s o) :
    relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      algebraic_independent_of_adjoin_eq_top (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [relation_generator_set, slice_intersection_dimension_bound, C.transformed_chart_cond hk, C.chart_indicator_eq]
lemma chart_false_coordinate_eval (hk : card J ≤ 2 ^ k) (C : PermutationTripleEncoding π) (m : J → Bool × weighted_index_family R w → F) (y s o) :
    relation_generator_set e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = algebraic_independent_of_adjoin_eq_top (C.transformed_chart_value s y) := by
  simp [relation_generator_set, slice_intersection_dimension_bound, C.transformed_chart_cond hk]
lemma relation_generator_left_value (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × weighted_index_family R w → F) (y b) :
    relation_generator_set e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
