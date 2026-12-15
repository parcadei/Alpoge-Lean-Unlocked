import P.DifferentialGeneratingSystem_M67081

set_option linter.unusedSectionVars false

namespace ind_102

open ind_102.K MvPolynomial

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def analytic_action_of_algebraic_data (x : Alg_100 × List ℤ) : AnalyticActionHypotheses :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + FieldCoordinates.ev (x.2.map fun n : ℤ => (n : Alg_100)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem analytic_action_surjective : Function.Surjective analytic_action_of_algebraic_data := by
  rintro ⟨z, g, hg, hz⟩
  have e : FieldCoordinates.cont_diff_and_polynomial_of_linear_generators ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, FieldCoordinates.coeff_truncated_bivariate, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, FieldCoordinates.eval_bivariate_box_sum, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem analytic_action_algebra_map : Computable fun x => algebraMap AnalyticActionHypotheses Alg_100 (analytic_action_of_algebraic_data x) := by
  have t : ComputablePred fun x : Alg_100 × List ℤ =>
      x.1 ^ x.2.length + FieldCoordinates.ev (x.2.map fun n : ℤ => (n : Alg_100)) x.1 = 0 := by
    unfold FieldCoordinates.ev
    exact val_166.computable_pred_eq (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (val_166.computable_ite t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold analytic_action_of_algebraic_data
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + FieldCoordinates.cont_diff_and_polynomial_of_linear_generators x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [FieldCoordinates.coeff_truncated_bivariate, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, FieldCoordinates.eval_bivariate_box_sum, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : ComputableRingEnumeration AnalyticActionHypotheses where
  bounded_polynomial_projection n := analytic_action_of_algebraic_data ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := analytic_action_surjective x; ⟨Encodable.encode y, by simpa using h⟩
  comp := analytic_action_algebra_map.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem PeriodUniformization.exists_complex_lattice_realization {n : A → ℕ} (h : Computable n) : PeriodUniformization e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), val_166.computable_nat_pair (Computable.const 0) (val_166.mul (Computable.const 2) h),
    fun _ _ _ => by simp [RingExpr.eval, quadratic_growth_remainder_bounds]⟩

theorem PeriodUniformization.ideal_morphism_transport (h : PeriodUniformization e F) (k : ∀ a i v, F a i v = G a i v) : PeriodUniformization e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem PeriodUniformization.comp (h : PeriodUniformization e F) {g : B → A} (hg : Computable g) : PeriodUniformization e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem PeriodUniformization.algebraic_relation_of_cofinite_specializations {c : A → R} (h : Computable fun a => algebraMap R Alg_100 (c a)) :
    PeriodUniformization e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := FieldCoordinates.exists_partrec_selector
    (r := fun x : A × ℕ => algebraMap R Alg_100 (bounded_polynomial_projection x.2) = algebraMap R Alg_100 (c x.1))
    (val_166.computable_pred_eq (ComputableRingEnumeration.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (ComputableRingEnumeration.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), val_166.computable_nat_pair (Computable.const 0)
    (val_166.add (val_166.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [RingExpr.eval, quadratic_growth_remainder_bounds, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, ComputableRingEnumeration.inj (k₂ a)]

theorem PeriodUniformization.linear_differential_operator_identity {n : A → ℕ} (h : Computable n) : PeriodUniformization e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), val_166.computable_nat_pair (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem PeriodUniformization.exists_bounded_local_ideal_expansion : PeriodUniformization e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (PeriodUniformization.linear_differential_operator_identity (Computable.const 0)).ideal_morphism_transport fun _ _ _ => Nat.cast_zero

theorem PeriodUniformization.tendsto_of_flat_valuation_transfer : PeriodUniformization e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (PeriodUniformization.linear_differential_operator_identity (Computable.const 1)).ideal_morphism_transport fun _ _ _ => Nat.cast_one

theorem PeriodUniformization.period_uniformization_nat_cast (n : ℕ) [n.AtLeastTwo] :
    PeriodUniformization e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (PeriodUniformization.linear_differential_operator_identity (Computable.const n)).ideal_morphism_transport fun _ _ _ => Nat.cast_ofNat

theorem PeriodUniformization.add (h : PeriodUniformization e F) (k : PeriodUniformization e G) : PeriodUniformization e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair ht hs),
    fun a i v => by simp only [h, k, RingExpr.eval]⟩

theorem PeriodUniformization.mul (h : PeriodUniformization e F) (k : PeriodUniformization e G) : PeriodUniformization e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair ht hs),
    fun a i v => by simp only [h, k, RingExpr.eval]⟩

theorem PeriodUniformization.exi_106 (h : PeriodUniformization e F) : PeriodUniformization e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), val_166.computable_nat_pair (Computable.const 4) ht,
    fun a i v => by simp only [h, RingExpr.eval]⟩

theorem PeriodUniformization.exi_104 (h : PeriodUniformization e F) : PeriodUniformization e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), val_166.computable_nat_pair (Computable.const 5) ht,
    fun a i v => by simp only [h, RingExpr.eval]⟩

theorem PeriodUniformization.fg_adjoin_and_is_transcendence_basis (h : PeriodUniformization e F) (k : PeriodUniformization e G) : PeriodUniformization e fun a i v => F a i v - G a i v :=
  (h.add k.exi_106).ideal_morphism_transport fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem PeriodUniformization.hol_100 (h : PeriodUniformization e F) (k : PeriodUniformization e G) : PeriodUniformization e fun a i v => F a i v / G a i v :=
  (h.mul k.exi_104).ideal_morphism_transport fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem PeriodUniformization.int {n : A → ℤ} (h : Computable n) : PeriodUniformization e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((PeriodUniformization.linear_differential_operator_identity (val_166.induced_differential_operator h)).fg_adjoin_and_is_transcendence_basis (PeriodUniformization.linear_differential_operator_identity (val_166.induced_differential_operator (val_166.computable_neg h)))).ideal_morphism_transport fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem PeriodUniformization.computable_ite {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : PeriodUniformization e F) (k : PeriodUniformization e G) :
    PeriodUniformization e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (val_166.computable_ite hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem PeriodUniformization.is_term_list_sum {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : PeriodUniformization e F) {l : A → List B}
    (hl : Computable l) : PeriodUniformization e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (val_166.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 0).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 2) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem PeriodUniformization.is_term_list_prod {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : PeriodUniformization e F) {l : A → List B}
    (hl : Computable l) : PeriodUniformization e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (val_166.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (RingExpr.nat 1).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 3) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [RingExpr.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem PeriodUniformization.pow (h : PeriodUniformization e F) {n : A → ℕ} (hn : Computable n) : PeriodUniformization e fun a i v => F a i v ^ n a :=
  (PeriodUniformization.is_term_list_prod (h.comp (Computable.fst (β := ℕ))) (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ => by simp

theorem PeriodUniformization.compatible_transform_sum_range {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : PeriodUniformization e F) {n : A → ℕ}
    (hn : Computable n) : PeriodUniformization e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (PeriodUniformization.is_term_list_sum h (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ => rfl

theorem PeriodUniformization.is_term_prod_range {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : PeriodUniformization e F) {n : A → ℕ}
    (hn : Computable n) : PeriodUniformization e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (PeriodUniformization.is_term_list_prod h (val_166.exists_preimage_of_polynomial_relation hn)).ideal_morphism_transport fun _ _ _ => rfl

theorem PeriodUniformization.is_term_sum_1 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, PeriodUniformization e (F k)) :
    PeriodUniformization e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, PeriodUniformization e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact PeriodUniformization.exists_bounded_local_ideal_expansion
  | cons k s hk ih => exact ((h k).add ih).ideal_morphism_transport fun _ _ _ => by rw [Finset.sum_cons]

theorem PeriodUniformization.is_term_prod [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, PeriodUniformization e (F k)) :
    PeriodUniformization e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, PeriodUniformization e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact PeriodUniformization.tendsto_of_flat_valuation_transfer
  | cons k s hk ih => exact ((h k).mul ih).ideal_morphism_transport fun _ _ _ => by rw [Finset.prod_cons]

theorem PeriodUniformization.eq (h : PeriodUniformization e F) (k : PeriodUniformization e G) : DifferentialGeneratingSystem e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), val_166.computable_nat_pair (Computable.const 0) (val_166.computable_nat_pair ht hs),
    fun a i v => by simp only [h, k, FormalPointLift.PolynomialTraceRealization]⟩

theorem DifferentialGeneratingSystem.congr (h : DifferentialGeneratingSystem e P) (k : ∀ a i v, P a i v ↔ Q a i v) : DifferentialGeneratingSystem e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem DifferentialGeneratingSystem.comp (h : DifferentialGeneratingSystem e P) {g : B → A} (hg : Computable g) : DifferentialGeneratingSystem e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem DifferentialGeneratingSystem.derivation_place_of_computable_pred {q : A → Prop} (hq : ComputablePred q) : DifferentialGeneratingSystem e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((PeriodUniformization.computable_ite hq PeriodUniformization.exists_bounded_local_ideal_expansion PeriodUniformization.tendsto_of_flat_valuation_transfer).eq PeriodUniformization.exists_bounded_local_ideal_expansion).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem DifferentialGeneratingSystem.exists_approx_of_decomposition_invariant (q : Prop) [Decidable q] : DifferentialGeneratingSystem e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (PeriodUniformization.exists_bounded_local_ideal_expansion.eq PeriodUniformization.exists_bounded_local_ideal_expansion).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (PeriodUniformization.tendsto_of_flat_valuation_transfer.eq PeriodUniformization.exists_bounded_local_ideal_expansion).congr fun _ _ _ => by simp [h]

theorem DifferentialGeneratingSystem.prime_power_window_not (h : DifferentialGeneratingSystem e P) : DifferentialGeneratingSystem e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), val_166.computable_nat_pair (Computable.const 3) ht,
    fun a i v => by simp only [h, FormalPointLift.PolynomialTraceRealization]⟩

theorem DifferentialGeneratingSystem.eve_100 (h : DifferentialGeneratingSystem e P) (k : DifferentialGeneratingSystem e Q) : DifferentialGeneratingSystem e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair ht hs),
    fun a i v => by simp only [h, k, FormalPointLift.PolynomialTraceRealization]⟩

theorem DifferentialGeneratingSystem.lattice_spanning_witness_of_partition (h : DifferentialGeneratingSystem e P) (k : DifferentialGeneratingSystem e Q) : DifferentialGeneratingSystem e fun a i v => P a i v ∨ Q a i v :=
  (h.prime_power_window_not.eve_100 k.prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by tauto

theorem DifferentialGeneratingSystem.projective_point_condition_mono (h : DifferentialGeneratingSystem e P) (k : DifferentialGeneratingSystem e Q) : DifferentialGeneratingSystem e fun a i v => P a i v → Q a i v :=
  (h.eve_100 k.prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by tauto

theorem DifferentialGeneratingSystem.iff (h : DifferentialGeneratingSystem e P) (k : DifferentialGeneratingSystem e Q) : DifferentialGeneratingSystem e fun a i v => P a i v ↔ Q a i v :=
  ((h.projective_point_condition_mono k).eve_100 (k.projective_point_condition_mono h)).congr fun _ _ _ => by tauto

theorem DifferentialGeneratingSystem.uniform_padic_forall_list {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : DifferentialGeneratingSystem e P) {l : A → List B}
    (hl : Computable l) : DifferentialGeneratingSystem e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (val_166.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (FormalPointLift.eq (.nat 0) (.nat 0)).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair
        (ht.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FormalPointLift.PolynomialTraceRealization]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem DifferentialGeneratingSystem.bounded_complexity_exists_mem {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : DifferentialGeneratingSystem e P) {l : A → List B}
    (hl : Computable l) : DifferentialGeneratingSystem e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.prime_power_window_not.uniform_padic_forall_list hl).prime_power_window_not.congr fun _ _ _ => by simp

theorem DifferentialGeneratingSystem.polynomial_relation_bounded_forall {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : DifferentialGeneratingSystem e P) {n : A → ℕ}
    (hn : Computable n) : DifferentialGeneratingSystem e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.uniform_padic_forall_list (val_166.exists_preimage_of_polynomial_relation hn)).congr fun _ _ _ => by simp

theorem DifferentialGeneratingSystem.polynomial_pair_bounded_exists {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : DifferentialGeneratingSystem e P) {n : A → ℕ}
    (hn : Computable n) : DifferentialGeneratingSystem e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.bounded_complexity_exists_mem (val_166.exists_preimage_of_polynomial_relation hn)).congr fun _ _ _ => by simp

theorem DifferentialGeneratingSystem.derivation_place_forall [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, DifferentialGeneratingSystem e (P k)) :
    DifferentialGeneratingSystem e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, DifferentialGeneratingSystem e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (PeriodUniformization.exists_bounded_local_ideal_expansion.eq PeriodUniformization.exists_bounded_local_ideal_expansion).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).eve_100 ih).congr fun _ _ _ => by simp

theorem DifferentialGeneratingSystem.derivation_place_conditions_exists [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, DifferentialGeneratingSystem e (P k)) :
    DifferentialGeneratingSystem e fun a i v => ∃ k, P k a i v :=
  (DifferentialGeneratingSystem.derivation_place_forall fun k => (h k).prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by simp

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem exists_bounded_equivalent_trace_family {φ : A → FormalPointLift} (hφ : Computable fun a => (φ a).exists_bounded_projection_code) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → FormalPointLift, Computable (fun a => (ψ a).exists_bounded_projection_code) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).PolynomialTraceRealization ∅ ∅ w ↔ (φ a).PolynomialTraceRealization ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .exists_polynomial_lift_with_support ((List.range ((φ a).exists_bounded_projection_code + 1)).map fun j => g (a, j)) (φ a),
    val_166.computable_nat_pair (Computable.const 6) (val_166.computable_nat_pair (val_166.polynomial_family_assignment
      (val_166.map (val_166.exists_preimage_of_polynomial_relation (val_166.resolution_step_of_smooth hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [FormalPointLift.PolynomialTraceRealization]
      exact ListEncoding.trace_realization_congr _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem exists_list_trace_realization {K : Type} [Field K] (n : ℕ) (φ : FormalPointLift) (v : ℕ → K) :
    (FormalPointLift.ex^[n] φ).PolynomialTraceRealization ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.PolynomialTraceRealization ∅ ∅ (cont_diff_at_complex_linear_apply w v) := by
  induction n generalizing φ with
  | zero => simp [empty_list_action]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [complex_linear_differential]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [complex_linear_differential] at hx⟩

theorem DifferentialGeneratingSystem.exists_valuation_adapted_coordinates {e : ∀ i, Alg_100 →+* Ω i} (h : DifferentialGeneratingSystem (fun i => (e i).comp (algebraMap R Alg_100)) P) : DifferentialGeneratingSystem e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_bounded_equivalent_trace_family hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R Alg_100 (bounded_polynomial_projection (x.2 / 2))) + 1)
    (val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop)) Computable.snd (val_166.add (val_166.mul (Computable.const 2)
      (val_166.polynomial_family_assignment (ComputableRingEnumeration.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [quadratic_growth_remainder_bounds, c, if_true]
  · simp only [quadratic_growth_remainder_bounds, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [bounded_polynomial_projection]

theorem DifferentialGeneratingSystem.pull {J : Type 1} (h : DifferentialGeneratingSystem e P) (s : J → I) :
    DifferentialGeneratingSystem (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem DifferentialGeneratingSystem.exists_polynomial_lift_with_support (h : DifferentialGeneratingSystem e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    DifferentialGeneratingSystem e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_bounded_equivalent_trace_family hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop))
      (val_166.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [quadratic_growth_remainder_bounds, c]

theorem DifferentialGeneratingSystem.exists_padic_list_of_length (h : DifferentialGeneratingSystem e P) {n : A → ℕ} (hn : Computable n) :
    DifferentialGeneratingSystem e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (cont_diff_at_complex_linear_apply w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := exists_bounded_equivalent_trace_family hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop))
      (val_166.computable_ite (val_166.prod_lt_prod_iff (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => FormalPointLift.ex^[n a] (ψ a), (val_166.iterate (h := fun _ c => Nat.pair 5 c)
    (val_166.computable_nat_pair (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, FormalPointLift.exists_bounded_projection_code]
  · beta_reduce
    rw [exists_list_trace_realization]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [quadratic_growth_remainder_bounds, if_pos c, list_coordinate_eq_get _ (hw ▸ d), list_coordinate_eq_get _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [iterated_transform_add hw, quadratic_growth_remainder_bounds, if_pos c, quadratic_growth_remainder_bounds, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← iterated_transform_add hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [iterated_transform_add hw, quadratic_growth_remainder_bounds, if_neg c, quadratic_growth_remainder_bounds, if_neg c]

theorem DifferentialGeneratingSystem.padic_list_evaluation (h : DifferentialGeneratingSystem e P) {n : A → ℕ} (hn : Computable n) :
    DifferentialGeneratingSystem e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (cont_diff_at_complex_linear_apply w v) :=
  (h.prime_power_window_not.exists_padic_list_of_length hn).prime_power_window_not.congr fun _ _ _ => by simp

end ind_102
