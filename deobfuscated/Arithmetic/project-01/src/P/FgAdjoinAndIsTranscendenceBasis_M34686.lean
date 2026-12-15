import P.EffectiveForm_M76620

namespace ind_102.FormalPointLifts

abbrev relation_index (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev field_set_pair_sequence_predicate (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def compatible_transform_monoid (F : relation_index A) : Prop :=
  ∃ t : A → RingExpr, Computable (fun a => (t a).exists_bounded_projection_code) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace compatible_transform_monoid

variable {F G : relation_index A}

theorem ideal_morphism_transport (h : compatible_transform_monoid F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : compatible_transform_monoid G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : compatible_transform_monoid F) {g : B → A} (hg : Computable g) : compatible_transform_monoid fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem exists_complex_lattice_realization {i : A → ℕ} (hi : Computable i) : compatible_transform_monoid fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), val_166.computable_nat_pair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem linear_differential_operator_identity {i : A → ℕ} (hi : Computable i) : compatible_transform_monoid fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), val_166.computable_nat_pair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : compatible_transform_monoid F) (h' : compatible_transform_monoid G) : compatible_transform_monoid fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair ht hs),
    fun a Ω _ v => by simp only [h, h', RingExpr.eval]⟩

theorem mul (h : compatible_transform_monoid F) (h' : compatible_transform_monoid G) : compatible_transform_monoid fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair ht hs),
    fun a Ω _ v => by simp only [h, h', RingExpr.eval]⟩

theorem exi_106 (h : compatible_transform_monoid F) : compatible_transform_monoid fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), val_166.computable_nat_pair (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, RingExpr.eval]⟩

theorem exi_104 (h : compatible_transform_monoid F) : compatible_transform_monoid fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), val_166.computable_nat_pair (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, RingExpr.eval]⟩

theorem fg_adjoin_and_is_transcendence_basis (h : compatible_transform_monoid F) (h' : compatible_transform_monoid G) : compatible_transform_monoid fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.exi_106).ideal_morphism_transport fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem hol_100 (h : compatible_transform_monoid F) (h' : compatible_transform_monoid G) : compatible_transform_monoid fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.exi_104).ideal_morphism_transport fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem exists_bounded_local_ideal_expansion : compatible_transform_monoid fun (_ : A) Ω _ _ => (0 : Ω) :=
  (linear_differential_operator_identity (Computable.const 0)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_zero

theorem tendsto_of_flat_valuation_transfer : compatible_transform_monoid fun (_ : A) Ω _ _ => (1 : Ω) :=
  (linear_differential_operator_identity (Computable.const 1)).ideal_morphism_transport fun _ _ _ _ => Nat.cast_one

theorem is_term_list_sum {F : relation_index (A × B)} (h : compatible_transform_monoid F) {l : A → List B} (hl : Computable l) :
    compatible_transform_monoid fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (val_166.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 0).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem is_term_list_prod {F : relation_index (A × B)} (h : compatible_transform_monoid F) {l : A → List B} (hl : Computable l) :
    compatible_transform_monoid fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (val_166.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 1).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : compatible_transform_monoid F) {n : A → ℕ} (hn : Computable n) : compatible_transform_monoid fun a Ω _ v => F a Ω v ^ n a :=
  (is_term_list_prod (h.comp (Computable.fst (β := ℕ))) (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ _ => by simp

theorem compatible_transform_sum_range {F : A → relation_index ℕ} {n : A → ℕ} (hn : Computable n)
    (h : compatible_transform_monoid fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    compatible_transform_monoid fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (is_term_list_sum h (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ _ => rfl

theorem is_term_sum_1 {ι : Type} [Fintype ι] {F : ι → relation_index A} (h : ∀ i, compatible_transform_monoid (F i)) :
    compatible_transform_monoid fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, compatible_transform_monoid fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact exists_bounded_local_ideal_expansion
  | insert i s hi ih => exact ((h i).add ih).ideal_morphism_transport fun _ _ _ _ => by rw [Finset.sum_insert hi]

end compatible_transform_monoid

def polynomial_pair_relation (R : field_set_pair_sequence_predicate A) : Prop :=
  ∃ φ : A → FormalPointLift, Computable (fun a => (φ a).exists_bounded_projection_code) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).PolynomialTraceRealization P O v

namespace polynomial_pair_relation

variable {F G : relation_index A} {R S : field_set_pair_sequence_predicate A}

theorem finite_condition_congr (h : polynomial_pair_relation R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : polynomial_pair_relation S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : compatible_transform_monoid F) (h' : compatible_transform_monoid G) : polynomial_pair_relation fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), val_166.computable_nat_pair (Computable.const 0) (val_166.computable_nat_pair ht hs),
    fun a Ω _ P O v => by simp only [h, h', FormalPointLift.PolynomialTraceRealization]⟩

theorem exists_valuation_adapted_coordinates (h : compatible_transform_monoid F) : polynomial_pair_relation fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), val_166.computable_nat_pair (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, FormalPointLift.PolynomialTraceRealization]⟩

theorem int (h : compatible_transform_monoid F) : polynomial_pair_relation fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), val_166.computable_nat_pair (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, FormalPointLift.PolynomialTraceRealization]⟩

theorem prime_power_window_not (h : polynomial_pair_relation R) : polynomial_pair_relation fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), val_166.computable_nat_pair (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, FormalPointLift.PolynomialTraceRealization]⟩

theorem eve_100 (h : polynomial_pair_relation R) (h' : polynomial_pair_relation S) : polynomial_pair_relation fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', FormalPointLift.PolynomialTraceRealization]⟩

theorem lattice_spanning_witness_of_partition (h : polynomial_pair_relation R) (h' : polynomial_pair_relation S) : polynomial_pair_relation fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.prime_power_window_not.eve_100 h'.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ _ _ => by tauto

theorem projective_point_condition_mono (h : polynomial_pair_relation R) (h' : polynomial_pair_relation S) : polynomial_pair_relation fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.eve_100 h'.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : polynomial_pair_relation fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    polynomial_pair_relation fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), val_166.computable_nat_pair (val_166.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem polynomial_relation_exists_projection {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : polynomial_pair_relation fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    polynomial_pair_relation fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.finite_condition_congr fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.finite_condition_congr fun a Ω _ P O v => ?_))).finite_condition_congr fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem polynomial_relation_bounded_forall {R : A → field_set_pair_sequence_predicate ℕ} {n : A → ℕ} (hn : Computable n)
    (h : polynomial_pair_relation fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    polynomial_pair_relation fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (val_166.foldr (val_166.exists_preimage_of_polynomial_relation hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (FormalPointLift.eq (.nat 0) (.nat 0)).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair
        (hφ.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [FormalPointLift.PolynomialTraceRealization]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem polynomial_pair_bounded_exists {R : A → field_set_pair_sequence_predicate ℕ} {n : A → ℕ} (hn : Computable n)
    (h : polynomial_pair_relation fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    polynomial_pair_relation fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (polynomial_relation_bounded_forall (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.prime_power_window_not).prime_power_window_not.finite_condition_congr (by simp)

theorem polynomial_pair_relation_forall_finite {I : Type} [Finite I] {R : I → field_set_pair_sequence_predicate A} (h : ∀ i, polynomial_pair_relation (R i)) :
    polynomial_pair_relation fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, polynomial_pair_relation fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).finite_condition_congr (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq compatible_transform_monoid.exists_bounded_local_ideal_expansion compatible_transform_monoid.exists_bounded_local_ideal_expansion).finite_condition_congr (by simp)
  | insert i s _ ih => exact ((h i).eve_100 ih).finite_condition_congr (by simp)

end polynomial_pair_relation

macro "g_of_lefschetz_and_symmetric_operators" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine compatible_transform_monoid.exists_complex_lattice_realization ?_
    | refine compatible_transform_monoid.mul ?_ ?_
    | refine compatible_transform_monoid.add ?_ ?_
    | refine compatible_transform_monoid.pow ?_ ?_
    | refine compatible_transform_monoid.hol_100 ?_ ?_
    | refine compatible_transform_monoid.exi_106 ?_
    | refine compatible_transform_monoid.exi_104 ?_
    | exact compatible_transform_monoid.exists_bounded_local_ideal_expansion
    | exact compatible_transform_monoid.tendsto_of_flat_valuation_transfer
    | refine compatible_transform_monoid.linear_differential_operator_identity ?_
    | refine compatible_transform_monoid.compatible_transform_sum_range ?_ ?_
    | refine compatible_transform_monoid.is_term_sum_1 fun _ => ?_
    | refine polynomial_pair_relation.eve_100 ?_ ?_
    | refine polynomial_pair_relation.lattice_spanning_witness_of_partition ?_ ?_
    | refine polynomial_pair_relation.prime_power_window_not ?_
    | refine polynomial_pair_relation.eq ?_ ?_
    | refine polynomial_pair_relation.exists_valuation_adapted_coordinates ?_
    | refine polynomial_pair_relation.int ?_
    | refine polynomial_pair_relation.ex ?_
    | refine polynomial_pair_relation.polynomial_relation_exists_projection ?_
    | refine polynomial_pair_relation.projective_point_condition_mono ?_ ?_
    | refine polynomial_pair_relation.polynomial_relation_bounded_forall ?_ ?_
    | refine polynomial_pair_relation.polynomial_pair_bounded_exists ?_ ?_
    | refine polynomial_pair_relation.polynomial_pair_relation_forall_finite fun _ => ?_)))

def ApproximateDerivation_1 (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem approximate_derivation_pair : polynomial_pair_relation ApproximateDerivation_1 := by
  unfold ApproximateDerivation_1
  g_of_lefschetz_and_symmetric_operators

end ind_102.FormalPointLifts
