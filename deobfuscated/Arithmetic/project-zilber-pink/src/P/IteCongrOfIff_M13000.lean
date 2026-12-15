module

public import P.ExistsLogValueRepresentation_M02719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : LabelledConfigurationFunctional P B G)

theorem ite_congr_of_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem indicator_and_eq_mul {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem ite_zero_eq_mul_indicator {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem labelled_configuration_relation.siegel_family_sign_transfer [Fintype V'] {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : SignExponentEncoding y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    labelled_configuration_relation S y' T y := by
  classical
  refine labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.witt_filtration_finset_prod (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      block_kernel_compatibility.exists_column_choice_for_det_product (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [kernel_apply_weighted_delta, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem labelled_configuration_relation.siegel_family_local_transfer [Nonempty Z'] {S : Inv_100 B Z' W' V' X'} {T : Inv_100 B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then kernel_apply_1 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    labelled_configuration_relation S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← reindex_induced_homology_map]
  funext z' w' x
  simp only [reindex_weighted_family, induced_homology_map, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def scaled_pair_sum (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) : Inv_100 B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ analytic_polynomial_bound_3 b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem scaled_pair_sum_ne_zero (node : A → B) {analytic_polynomial_bound_3 : B → Finset M} (h : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    scaled_pair_sum node analytic_polynomial_bound_3 ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [scaled_pair_sum, hm] at this

theorem siegel_product_comparison (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (y : V ⊕ A → P) :
    labelled_configuration_relation (T.extend_siegel_family node analytic_polynomial_bound_3) y (siegel_family_prod T (scaled_pair_sum node analytic_polynomial_bound_3)) y := by
  exact labelled_configuration_relation.square_corner_bounds_reindex (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    ite_zero_eq_mul_indicator Iff.rfl

theorem siegel_prod_related_extension (T : Inv_100 B Z W V X) (node : A → B) (analytic_polynomial_bound_3 : B → Finset M) (y : V ⊕ A → P) :
    labelled_configuration_relation (siegel_family_prod T (scaled_pair_sum node analytic_polynomial_bound_3)) y (T.extend_siegel_family node analytic_polynomial_bound_3) y := by
  exact labelled_configuration_relation.square_corner_bounds_reindex (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (ite_zero_eq_mul_indicator Iff.rfl).symm

theorem scaled_configuration_relation {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {analytic_polynomial_bound_3 : B → Finset M} {h_arg_5410 : B → Finset M'} (h : ∀ b, (analytic_polynomial_bound_3 b).card ≤ (h_arg_5410 b).card) :
    labelled_configuration_relation (scaled_pair_sum node analytic_polynomial_bound_3) pos (scaled_pair_sum node h_arg_5410) pos := by
  classical
  choose j hjm hji using fun b => (analytic_polynomial_bound_3 b).finite_toSet.exists_injOn_of_encard_le
    (t := (h_arg_5410 b : Set M')) (by simpa using h b)
  refine labelled_configuration_relation.siegel_family_local_transfer j (analytic_polynomial_bound_3 ·) hji id
    ((Loc.witt_filtration_finset_prod (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ analytic_polynomial_bound_3 (node a) then (1 : ℚ) else 0)
      univ fun a _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ analytic_polynomial_bound_3 (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [kernel_apply_weighted_delta]
  simp only [scaled_pair_sum, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ analytic_polynomial_bound_3 b
  · rw [if_pos hz]
    exact indicator_and_eq_mul ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem scaled_kernel_generators {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (analytic_polynomial_bound_3 : B → Finset M)
    (h_arg_5410 : B → Finset M') :
    labelled_configuration_relation (scaled_pair_sum node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) pos ((scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410)) pos ∧
      labelled_configuration_relation ((scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410)) pos (scaled_pair_sum node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) pos := by
  have h : ∀ z w x, scaled_pair_sum node (fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) z w x =
      (scaled_pair_sum node analytic_polynomial_bound_3).exists_bounded_integer_kernel_generators (scaled_pair_sum node h_arg_5410) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [Inv_100.exists_bounded_integer_kernel_generators, Ari_102.exists_bounded_integer_kernel_generators, scaled_pair_sum]
    exact indicator_and_eq_mul (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨labelled_configuration_relation.square_corner_bounds_reindex (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    labelled_configuration_relation.square_corner_bounds_reindex (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def comparison_flags (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_coordinate_sets_iff_false_off {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ comparison_flags b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [comparison_flags, h]

theorem fiber_configuration_value (node : A → B) (pos : A → P) (b : B) :
    labelled_configuration_relation (Inv_100.constant_siegel_family b {a // node a = b}) (fun a => pos a) (scaled_pair_sum node (comparison_flags b)) pos := by
  classical
  refine labelled_configuration_relation.square_corner_bounds_reindex (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [Inv_100.constant_siegel_family, scaled_pair_sum, Equiv.refl_apply, id, mem_coordinate_sets_iff_false_off]
  refine ite_congr_of_iff ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem node_fibre_pos (node : A → B) (pos : A → P) (b : B) :
    labelled_configuration_relation (scaled_pair_sum node (comparison_flags b)) pos (Inv_100.constant_siegel_family b {a // node a = b}) fun a => pos a := by
  classical
  refine labelled_configuration_relation.siegel_family_sign_transfer (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [scaled_pair_sum, Inv_100.constant_siegel_family, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    mem_coordinate_sets_iff_false_off]
  refine indicator_and_eq_mul ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem le_of_all_nsmul_le_add {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem eq_log_mul_of_monotone (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (le_of_all_nsmul_le_add (C := μ 2 * Real.log 2) fun n => ?_)
    (le_of_all_nsmul_le_add (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have analytic_bound_of_normalizer_reduction := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 analytic_bound_of_normalizer_reduction.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ analytic_bound_of_normalizer_reduction hhi
    have evr_100 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have blm_100 := Real.log_le_log (by exact_mod_cast analytic_bound_of_normalizer_reduction) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 evr_100 blm_100
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left evr_100 h2, mul_le_mul_of_nonneg_left blm_100 h2]

def bounded_index_set (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_index_fiber (m : B → ℕ) (b : B) : (bounded_index_set m b).card = m b := by
  simp [bounded_index_set]

theorem configuration_value_eq_of_card_eq {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {analytic_polynomial_bound_3 : B → Finset M} {h_arg_5410 : B → Finset M'} (h : ∀ b, (analytic_polynomial_bound_3 b).card = (h_arg_5410 b).card) :
    ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) pos = ψ.val (scaled_pair_sum node h_arg_5410) pos := by
  exact binary_monomial_row_succ ψ (scaled_configuration_relation node pos fun b => (h b).le) (scaled_configuration_relation node pos fun b => (h b).ge)

theorem value_eq_sum_log_card (node : A → B) (pos : A → P) {analytic_polynomial_bound_3 : B → Finset M} (hM : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (analytic_polynomial_bound_3 b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show scaled_pair_sum node analytic_polynomial_bound_3 = eval2_pderiv_sum_smul_map default 1 by ext; simp [scaled_pair_sum, eval2_pderiv_sum_smul_map]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((value_mono_of_labelled ψ (coordinate_factor_relation _ 1 pos Empty.elim)).trans_eq (scalar_eval_empty_eq_zero ψ 1 _))
      (nonneg_of_invariant_approximation ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (scaled_pair_sum node (bounded_index_set m)) pos
  have h_loc_24305 : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (h_arg_5410 : B → Finset M'),
      ψ.val (scaled_pair_sum node h_arg_5410) pos = lam fun b => (h_arg_5410 b).card := fun h_arg_5410 =>
    configuration_value_eq_of_card_eq ψ node pos fun b => (card_index_fiber (fun b => (h_arg_5410 b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    value_mono_of_labelled ψ (scaled_configuration_relation node pos fun b => by rw [card_index_fiber, card_index_fiber]; exact h b)
  have eva_108 : ∀ m : B → ℕ, (∀ b, 0 < m b) → scaled_pair_sum node (bounded_index_set m) ≠ 0 := fun m hm =>
    scaled_pair_sum_ne_zero node fun b => card_pos.1 (by rw [card_index_fiber]; exact hm b)
  have log_height_add_le_of_finrank_le : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (scaled_pair_sum node fun b => bounded_index_set m b ×ˢ bounded_index_set m' b) pos = lam (m * m') := by
      rw [h_loc_24305 (fun b => bounded_index_set m b ×ˢ bounded_index_set m' b)]
      congr 1; funext b; simp [card_product, card_index_fiber]
    rw [← e1, binary_monomial_row_succ ψ (scaled_kernel_generators node pos _ _).1 (scaled_kernel_generators node pos _ _).2,
      ψ.mul pos (eva_108 m hm) (eva_108 m' hm')]
  have h1 : lam 1 = 0 := by simpa using log_height_add_le_of_finrank_le 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have h_loc_6107 : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (scaled_pair_sum node (comparison_flags b)) pos := by
      rw [h_loc_24305 (comparison_flags b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [comparison_flags, h, Pi.mulSingle_apply]
    rw [eq_log_mul_of_monotone (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← log_height_add_le_of_finrank_le _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      binary_monomial_row_succ ψ (node_fibre_pos node pos b) (fiber_configuration_value node pos b), LabelledConfigurationFunctional.I]
  have height_bound_prod : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, log_height_add_le_of_finrank_le _ _ (hms a _ (hm a)) ?_, h_loc_6107 a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [h_loc_24305 analytic_polynomial_bound_3, ← height_bound_prod _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem eval_extended_family_eq_sum {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (analytic_polynomial_bound_3 : B → Finset M) (hM : ∀ b, (analytic_polynomial_bound_3 b).Nonempty) :
    ψ.val (T.extend_siegel_family node analytic_polynomial_bound_3) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (analytic_polynomial_bound_3 b).card := by
  rw [binary_monomial_row_succ ψ (siegel_product_comparison T node analytic_polynomial_bound_3 _) (siegel_prod_related_extension T node analytic_polynomial_bound_3 _),
    val_siegel_family_prod ψ h0 (scaled_pair_sum_ne_zero node hM) y pos, value_eq_sum_log_card ψ node pos hM]

theorem functional_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (value_mono_of_labelled ψ (labelled_configuration_relation.labelled_relation_of_coordinates (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.witt_filtration_finset_prod (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => block_kernel_compatibility.exists_column_choice_for_det_product (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, kernel_apply_1, Inv_100.constant_siegel_family]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact indicator_and_eq_mul (by tauto)

theorem invariant_comp_surjective {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (functional_comp_le ψ b pos f) ?_
  have := functional_comp_le ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem functional_le_labelled_value {F : MonotoneTensorFunctional P} (hF : ψ.edge_embedding_compatible F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [MonotoneTensorFunctional.g, LabelledConfigurationFunctional.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.number_field_polynomial_of_local_data (finite_product_integrality (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact nonneg_of_invariant_approximation ψ _ _
  have he : finite_product_integrality (A := Bool) (univ : Finset A) =
      (Inv_100.constant_siegel_family b A).differential_family_estimate (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [Inv_100.differential_family_estimate, prod_const_one, one_mul, Inv_100.constant_siegel_family]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [finite_product_integrality, mem_univ, true_implies, forall_const, Function.update_self]
      exact ite_congr_of_iff ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact arithmetic_parameter_estimate ψ _ pos _ _)

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
