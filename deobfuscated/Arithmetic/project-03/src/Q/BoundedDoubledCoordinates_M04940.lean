module
public import Q.IndicatorEqZeroOfNot_M67946
public import Mathlib.Data.Nat.Choose.Sum
public import Q.ExistsIterateCloseToConstant_M49307
public import Q.CastTwoPowEqRpow_M38184
public import Q.ExistsCombinedThetaData_M79276
public import Q.BasedComparisonFamily_M15940
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Q.ExistsDualCoordinateExpansion_M09019
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : HomogeneousDerivationPolynomial K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def bounded_doubled_coordinates (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  algebraic_independent_of_adjoin_eq_top (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def integral_and_residue_independent (φ : HomogeneousDerivationPolynomial K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (first_factor_relation_of_product (bounded_doubled_coordinates K Bool Q))) / Real.log 2

lemma GermExpressionBound.first_factor_comparison (h : GermExpressionBound φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (first_factor_relation_of_product (bounded_doubled_coordinates K X Q)) ≤ φ (first_factor_relation_of_product (bounded_doubled_coordinates K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ => e) fun x => by simp [bounded_doubled_coordinates])

lemma GermExpressionBound.product_relation_eq_pow (h : GermExpressionBound φ) (n Q) :
    φ (first_factor_relation_of_product (bounded_doubled_coordinates K (Fin n → X) Q)) = φ (first_factor_relation_of_product (bounded_doubled_coordinates K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [bounded_doubled_coordinates, exists_uniform_valuation_bound_of_is_algebraic, prod_indicator_eq_indicator_forall, funext_iff]; congr 1; grind

lemma GermExpressionBound.one_le_germ_expression (h : GermExpressionBound φ) [Nonempty X] (Q) : 1 ≤ φ (first_factor_relation_of_product (bounded_doubled_coordinates K X Q)) :=
  h.one_le_log_norm_discr_sum _ (fun _ => Classical.arbitrary X) (by simp [bounded_doubled_coordinates])

lemma GermExpressionBound.finite_set_distance_nonneg (h : GermExpressionBound φ) (Q) : 0 ≤ integral_and_residue_independent φ Q :=
  div_nonneg (Real.log_nonneg (h.one_le_germ_expression Q)) (Real.log_nonneg one_le_two)

lemma GermExpressionBound.bool_coordinate_size_eq_two_pow (h : GermExpressionBound φ) (Q) : φ (first_factor_relation_of_product (bounded_doubled_coordinates K Bool Q)) = 2 ^ integral_and_residue_independent φ Q := by
  rw [integral_and_residue_independent, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_germ_expression Q))]

lemma GermExpressionBound.coordinate_size_eq_card_pow (h : GermExpressionBound φ) [Nonempty X] (Q) :
    φ (first_factor_relation_of_product (bounded_doubled_coordinates K X Q)) = (Fintype.card X : ℝ) ^ integral_and_residue_independent φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.finite_set_distance_nonneg Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ integral_and_residue_independent φ Q) ^ n = (a ^ n) ^ integral_and_residue_independent φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (le_of_pow_le_polynomial_mul_pow (C := 2 ^ integral_and_residue_independent φ Q) 0 (by positivity) fun n => ?_)
    (le_of_pow_le_polynomial_mul_pow (C := 2 ^ integral_and_residue_independent φ Q) 0 (one_pos.trans_le (h.one_le_germ_expression Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.product_relation_eq_pow, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.first_factor_comparison (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.product_relation_eq_pow, h.bool_coordinate_size_eq_two_pow, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.first_factor_comparison (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.product_relation_eq_pow, h.bool_coordinate_size_eq_two_pow, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma triple_independence_eq_g (u v w : V) : integral_and_residue_independent φ {u, v, w} = g φ u v w := by
  unfold integral_and_residue_independent g; congr 4; ext x; simp only [bounded_doubled_coordinates, exists_universal_support_polynomial]; congr 1; simp; grind
lemma pair_distance_eq_dist (u v : V) : integral_and_residue_independent φ {u, v} = d φ u v := by rw [d, ← triple_independence_eq_g]; simp
lemma doubled_coordinates_insert (ha : a ∈ Q) (x : V → X) :
    bounded_doubled_coordinates K X (insert c Q) x = algebraic_independent_of_adjoin_eq_top (x a = x c) * bounded_doubled_coordinates K X Q x := by
  simp only [bounded_doubled_coordinates, indicator_mul_indicator, mem_insert]; congr 1; grind
lemma GermExpressionBound.dimension_insert_le (h : GermExpressionBound φ) (ha : a ∈ Q) (c) : integral_and_residue_independent φ (insert c Q) ≤ d φ a c + integral_and_residue_independent φ Q := by
  refine le_of_rescaled_pair_le ?_
  rw [← h.bool_coordinate_size_eq_two_pow, funext (doubled_coordinates_insert ha)]
  exact h.product_relation_bound _ _ (by simpa using h.scaled_log_sq_le_nat_sq (Y := Bool) (r := 1) (by simp) a c id id) (h.bool_coordinate_size_eq_two_pow Q).le

omit [Fintype X] in
lemma BasedComparisonFamily.sum_comparison_with_kernel_generators {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, BasedComparisonFamily (S t) T) :
    BasedComparisonFamily (∑ t, S t) (exists_bounded_integer_kernel_generators (bounded_doubled_coordinates K ι univ) T) :=
  BasedComparisonFamily.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [exists_bounded_integer_kernel_generators, bounded_doubled_coordinates] using h t)
    fun z hz v => FiniteCombinatorics_1.of_indicator_ne_zero (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma GermExpressionBound.pull (h : GermExpressionBound φ) (σ : W → V) : ∃ ψ : HomogeneousDerivationPolynomial K W → ℝ, GermExpressionBound ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : GermExpressionBound fun S : HomogeneousDerivationPolynomial K W => φ (first_factor_relation_of_product (push σ S.f)) := ⟨⟨fun S T R => h.exists_residue_specialization (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.log_height_le_of_local_bounds default fun _ => 1) (h.one_le_log_norm_discr_sum _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.fg_adjoin_and_is_transcendence_basis (S := push _ (exists_bounded_integer_kernel_generators S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.fg_adjoin_and_is_transcendence_basis (T := push _ (exists_bounded_integer_kernel_generators S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (le_of_rescaled_pair_le ?_) (le_of_rescaled_pair_le ?_)⟩
  · rw [d, ← hψ.map_first_factor_relation]
    have := h.scaled_log_sq_le_nat_sq (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.fg_adjoin_and_is_transcendence_basis (fun _ s => s) fun x => by simp [push, exists_universal_support_polynomial]) this
  · rw [d, d, ← h.map_first_factor_relation, ← hψ.map_first_factor_relation]; exact h.fg_adjoin_and_is_transcendence_basis (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma equivalence_preserves_components {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma prod_add_eq_sum_subsets (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma subset_prod_eq_split_prod {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma integer_sub_coordinate_ne_zero {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma GermExpressionBound.sum_relation_bound (h : GermExpressionBound φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (first_factor_relation_of_product F) ≤ 2 ^ A) (hG : φ (first_factor_relation_of_product G) ≤ 2 ^ A) :
    φ (first_factor_relation_of_product (F + G)) ≤ 2 ^ (integral_and_residue_independent φ univ + A) := by
  refine le_of_pow_le_polynomial_mul_pow (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.bound_of_disjoint_prime_supports (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [exists_uniform_valuation_bound_of_is_algebraic, prod_add_eq_sum_subsets])
    (b := (2 ^ (integral_and_residue_independent φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := equivalence_preserves_components e
  have := integer_sub_coordinate_ne_zero (Nat.le_of_lt_succ j.2)
  refine (h.exists_residue_specialization (BasedComparisonFamily.sum_comparison_with_kernel_generators (T := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic j F) (exists_uniform_valuation_bound_of_is_algebraic l G)) fun B => BasedComparisonFamily.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    subset_prod_eq_split_prod (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.coordinate_size_eq_card_pow, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.nonneg_of_invariant_approximation (first_factor_relation_of_product F); have := h.nonneg_of_invariant_approximation (first_factor_relation_of_product G); have := h.finite_set_distance_nonneg univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def definable_exists_finite_coefficient_data {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma GermExpressionBound.coefficient_product_bound {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : GermExpressionBound φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (first_factor_relation_of_product (definable_exists_finite_coefficient_data a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (first_factor_relation_of_product (definable_exists_finite_coefficient_data b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma GermExpressionBound.germ_expression_card_bound (h : GermExpressionBound φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (first_factor_relation_of_product (definable_exists_finite_coefficient_data a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.coefficient_product_bound hl a b c e b _).trans ?_; gcongr
  refine (h.coefficient_product_bound hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.coefficient_product_bound hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.coefficient_product_bound hm _ _ _ _ q _).trans ?_; gcongr
  exact h.finrank_add_one_of_cyclic_ker hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem exists_uniform_distance_coefficient (m v : ℕ) (wed_100 : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : HomogeneousDerivationPolynomial K V → ℝ), GermExpressionBound φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' wed_100]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l := 
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, cast_two_pow_eq_rpow]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← cast_two_pow_eq_rpow]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← cast_two_pow_eq_rpow, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.germ_expression_card_bound hl.le hY.le r1 0 1 2 3 4 (fun s t => algebraic_independent_of_adjoin_eq_top (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => algebraic_independent_of_adjoin_eq_top (t = s.2 ::ₛ s.1)
  have t2 := h.germ_expression_card_bound hl.le hY.le r2 0 3 2 1 5 (fun s t => algebraic_independent_of_adjoin_eq_top (s.1 = s.2 ::ₛ t))
    fun s t => algebraic_independent_of_adjoin_eq_top (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have matrix_submodule_bound_combined := (h.fg_adjoin_and_is_transcendence_basis (S := definable_exists_finite_coefficient_data 0 1 2 3 fun x y z w => ∑ t : Sym Y i, algebraic_independent_of_adjoin_eq_top (x = w ::ₛ t) *
    (algebraic_independent_of_adjoin_eq_top (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.pow_le_support_factor_value hl.ge 0 2 2) (h.pow_le_support_factor_value hY.ge 1 3 3) (by positivity) (h.nonneg_of_invariant_approximation _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := le_of_rescaled_pair_le (lo.trans (le_trans (h.fg_adjoin_and_is_transcendence_basis (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.sum_relation_bound _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (matrix_submodule_bound_combined.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.dimension_insert_le (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.dimension_insert_le (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have lift_compatibility_of_intertwining := h.dimension_insert_le (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have level_subgroup_of_matrix_and_polynomial := h.dimension_insert_le (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [pair_distance_eq_dist] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at level_subgroup_of_matrix_and_polynomial
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.dist_self_1] at this
    simp only [eq, Matrix.cons_val, dist_comm_1 c, dist_comm_1 e b'] at this g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [exists_bounded_integer_kernel_generators, exists_universal_support_polynomial, definable_exists_finite_coefficient_data, Pi.add_apply, and_self, mul_assoc, sum_indicator_unique]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, algebraic_independent_of_adjoin_eq_top (A = w ::ₛ t) * (algebraic_independent_of_adjoin_eq_top (C = y ::ₛ t) * -(C.1.count y : K)) =
        algebraic_independent_of_adjoin_eq_top (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (algebraic_independent_of_adjoin_eq_top (A = _)), sum_indicator_unique, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [indicator_mul_indicator, indicator_eq_zero_of_not q, indicator_eq_zero_of_not fun e => q (by rw [e.1, e.2])]; simp

end FiniteModularCombinatorics
