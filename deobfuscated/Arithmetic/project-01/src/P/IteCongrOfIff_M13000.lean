module

public import P.ExistsLogValueRepresentation_M02719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : LabelledConfigurationFunctional P B G)

theorem ite_congr_of_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem indicator_and_eq_mul {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem ite_zero_eq_mul_indicator {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem labelled_configuration_relation.siegel_family_sign_transfer [Fintype V'] {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : SignExponentEncoding y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : labelled_configuration_relation S y' T y := by
  classical
  refine labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.witt_filtration_finset_prod univ (L := fun v x _ => a v (x v))
    fun v _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, kernel_apply_weighted_delta]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem labelled_configuration_relation.siegel_family_local_transfer [Nonempty Z'] {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then kernel_apply_1 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    labelled_configuration_relation S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← reindex_induced_homology_map]
  funext z w x
  simp only [h, reindex_weighted_family, induced_homology_map, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def scaled_pair_sum (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) : Inv_100 B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem scaled_pair_sum_ne_zero (node : A → B) {analytic_polynomial_bound_3 : B → Finset M} (h : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) : scaled_pair_sum node analytic_polynomial_bound_3 ≠ 0 := by
  choose z hz using h
  exact family_ne_zero_iff.2 ⟨z, default, fun a => z (node a), by simp [scaled_pair_sum, hz]⟩

theorem siegel_product_comparison (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (y : V ⊕ A → P) :
    labelled_configuration_relation (T.extend_siegel_family node analytic_polynomial_bound_3) y (siegel_family_prod T (scaled_pair_sum node analytic_polynomial_bound_3)) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => ite_zero_eq_mul_indicator Iff.rfl

theorem siegel_prod_related_extension (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (y : V ⊕ A → P) :
    labelled_configuration_relation (siegel_family_prod T (scaled_pair_sum node analytic_polynomial_bound_3)) y (T.extend_siegel_family node analytic_polynomial_bound_3) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (ite_zero_eq_mul_indicator Iff.rfl).symm

theorem scaled_configuration_relation {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {analytic_polynomial_bound_3 : B → Finset M} {h_arg_5410 : B → Finset M'} (h : ∀ b, (analytic_polynomial_bound_3 b).card ≤ (h_arg_5410 b).card) :
    labelled_configuration_relation (scaled_pair_sum node analytic_polynomial_bound_3) pos (scaled_pair_sum node h_arg_5410) pos := by
  classical
  choose j hm hj using fun b => (analytic_polynomial_bound_3 b).finite_toSet.exists_injOn_of_encard_le (t := (h_arg_5410 b : Set M'))
    (by simpa using h b)
  refine labelled_configuration_relation.siegel_family_local_transfer j (fun b => analytic_polynomial_bound_3 b) hj id ((Loc.witt_filtration_finset_prod univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ analytic_polynomial_bound_3 (node a) then (1 : ℚ) else 0) fun a _ =>
    block_kernel_compatibility.exists_column_choice_for_det_product (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [kernel_apply_weighted_delta]
  simp only [scaled_pair_sum, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ analytic_polynomial_bound_3 b
  · have hz' : ∀ b, j b (z b) ∈ h_arg_5410 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine ite_congr_of_iff ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem scaled_kernel_generators {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (analytic_polynomial_bound_3 : B → Finset M)
    (h_arg_5410 : B → Finset M') :
    labelled_configuration_relation (scaled_pair_sum node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) pos ((scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410)) pos ∧
      labelled_configuration_relation ((scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410)) pos (scaled_pair_sum node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) pos := by
  have key : ∀ z w w' x, (scaled_pair_sum node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) z w x = (scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410) z w' x := by
    intro z w w' x
    refine indicator_and_eq_mul ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨labelled_configuration_relation.square_corner_bounds_reindex (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    labelled_configuration_relation.square_corner_bounds_reindex (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def comparison_flags (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_coordinate_sets_iff_false_off {b : B} {z : B → Bool} : (∀ b', z b' ∈ comparison_flags b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [comparison_flags, h]

theorem fiber_configuration_value (node : A → B) (pos : A → P) (b : B) :
    labelled_configuration_relation (Inv_100.constant_siegel_family b {a // node a = b}) (fun a => pos a) (scaled_pair_sum node (comparison_flags b)) pos := by
  refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [Inv_100.constant_siegel_family, scaled_pair_sum, mem_coordinate_sets_iff_false_off, Equiv.refl_apply]
    refine ite_congr_of_iff (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem node_fibre_pos (node : A → B) (pos : A → P) (b : B) :
    labelled_configuration_relation (scaled_pair_sum node (comparison_flags b)) pos (Inv_100.constant_siegel_family b {a // node a = b}) fun a => pos a := by
  classical
  refine labelled_configuration_relation.siegel_family_sign_transfer (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (SignExponentEncoding.matrix_bound_of_split_map (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [Inv_100.constant_siegel_family, scaled_pair_sum, mem_coordinate_sets_iff_false_off, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine indicator_and_eq_mul ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem le_of_all_nsmul_le_add {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem eq_log_mul_of_monotone (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have exists_square_decomposition_of_quartic : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) exists_square_decomposition_of_quartic.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ exists_square_decomposition_of_quartic.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have evr_100 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have blm_100 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [exists_uniform_valuation_bound_of_is_algebraic _ _ two_pos, exists_uniform_valuation_bound_of_is_algebraic _ _ hk] at a1 a2
    push_cast at a2 evr_100 blm_100
    rw [Real.log_pow, Real.log_pow] at evr_100 blm_100
    push_cast at blm_100
    exact ⟨j, a1, a2, evr_100, blm_100⟩
  refine le_antisymm (le_of_all_nsmul_le_add (C := μ 2) fun n => ?_) (le_of_all_nsmul_le_add (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, evr_100, -⟩ := key n
    have := mul_le_mul_of_nonneg_left evr_100 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, blm_100⟩ := key n
    have := mul_le_mul_of_nonneg_left blm_100 hc
    rw [e2] at a1 ⊢; linarith

def bounded_index_set (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_index_fiber (m : B → ℕ) (b : B) : (bounded_index_set m b).card = m b := by simp [bounded_index_set]

theorem configuration_value_eq_of_card_eq {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {analytic_polynomial_bound_3 : B → Finset M} {h_arg_5410 : B → Finset M'} (h : ∀ b, (analytic_polynomial_bound_3 b).card = (h_arg_5410 b).card) :
    ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) pos = ψ.val (scaled_pair_sum node h_arg_5410) pos :=
  binary_monomial_row_succ ψ (scaled_configuration_relation node pos fun b => (h b).le) (scaled_configuration_relation node pos fun b => (h b).ge)

theorem value_eq_sum_log_card (node : A → B) (pos : A → P) {analytic_polynomial_bound_3 : B → Finset M} (hM : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (analytic_polynomial_bound_3 b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((value_mono_of_labelled ψ ?_).trans (scalar_eval_empty_eq_zero ψ 1 Empty.elim).le) (nonneg_of_invariant_approximation ..)
    refine labelled_configuration_relation.labelled_relation_of_coordinates (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.tendsto_of_flat_valuation_transfer fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [scaled_pair_sum, kernel_apply_1, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (scaled_pair_sum node (bounded_index_set m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → scaled_pair_sum node (bounded_index_set m) ≠ 0 := fun h =>
    scaled_pair_sum_ne_zero node fun b => card_pos.1 (by rw [card_index_fiber]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← binary_monomial_row_succ ψ (scaled_kernel_generators ..).1 (scaled_kernel_generators ..).2]
    exact configuration_value_eq_of_card_eq ψ node pos fun b => by simp [card_index_fiber]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    value_mono_of_labelled ψ (scaled_configuration_relation node pos fun b => by simpa only [card_index_fiber] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := eq_log_mul_of_monotone (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, LabelledConfigurationFunctional.I, binary_monomial_row_succ ψ (fiber_configuration_value node pos b) (node_fibre_pos node pos b)]
    congr 2
    refine configuration_value_eq_of_card_eq ψ node pos fun b' => ?_
    rw [card_index_fiber, Pi.mulSingle_apply, comparison_flags]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (analytic_polynomial_bound_3 b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [configuration_value_eq_of_card_eq ψ node pos fun b => (card_index_fiber (fun b => (analytic_polynomial_bound_3 b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem eval_extended_family_eq_sum {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (analytic_polynomial_bound_3 : B → Finset M) (hM : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    ψ.val (T.extend_siegel_family node analytic_polynomial_bound_3) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (analytic_polynomial_bound_3 b).card := by
  rw [binary_monomial_row_succ ψ (siegel_product_comparison ..) (siegel_prod_related_extension ..), val_siegel_family_prod ψ h0 (scaled_pair_sum_ne_zero node hM), value_eq_sum_log_card ψ node pos hM]

theorem functional_nonneg_1 (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (nonneg_of_invariant_approximation ..) (Real.log_pos one_lt_two).le

theorem functional_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (value_mono_of_labelled ψ ?_) (Real.log_pos one_lt_two).le
  refine labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.witt_filtration_finset_prod univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    block_kernel_compatibility.exists_column_choice_for_det_product (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [kernel_apply_1, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [Inv_100.constant_siegel_family, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact ite_congr_of_iff and_comm
  · rw [Inv_100.constant_siegel_family, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem invariant_comp_surjective {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (functional_comp_le ψ b pos f) ?_
  have := functional_comp_le ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem functional_le_labelled_value {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => isEmptyElim u, zero_div]
    exact functional_nonneg_1 ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : finite_product_integrality (A := Bool) (univ : Finset A) = (Inv_100.constant_siegel_family b A).differential_family_estimate (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [Inv_100.differential_family_estimate, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [finite_product_integrality, Inv_100.constant_siegel_family, mem_univ, forall_const, Pi.single_eq_same]
      exact ite_congr_of_iff ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact arithmetic_parameter_estimate ..

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
