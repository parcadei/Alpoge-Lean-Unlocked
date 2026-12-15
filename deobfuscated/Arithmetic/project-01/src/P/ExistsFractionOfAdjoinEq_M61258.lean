import P.FgAdjoinAndIsTranscendenceBasis_M91169

set_option linter.unusedSectionVars false

namespace ind_102

open ind_102.K MvPolynomial

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem IsTerm.exists_complex_lattice_realization (k : ι) : IsTerm e fun (_ : A) _ x => x k :=
  fun n => PeriodUniformization.exists_complex_lattice_realization (Computable.const (n k))

theorem IsTerm.ideal_morphism_transport (h : IsTerm e F) (k : ∀ a i v, F a i v = G a i v) : IsTerm e G :=
  fun n => (h n).ideal_morphism_transport fun _ _ _ => k _ _ _

theorem IsTerm.comp (h : IsTerm e F) {g : B → A} (hg : Computable g) : IsTerm e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem IsTerm.algebraic_relation_of_cofinite_specializations {c : A → R} (h : Computable fun a => algebraMap R Alg_100 (c a)) :
    IsTerm e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => PeriodUniformization.algebraic_relation_of_cofinite_specializations h

theorem IsTerm.linear_differential_operator_identity {n : A → ℕ} (h : Computable n) : IsTerm e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => PeriodUniformization.linear_differential_operator_identity h

theorem IsTerm.int {n : A → ℤ} (h : Computable n) : IsTerm e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => PeriodUniformization.int h

theorem IsTerm.exists_bounded_local_ideal_expansion : IsTerm e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => PeriodUniformization.exists_bounded_local_ideal_expansion

theorem IsTerm.tendsto_of_flat_valuation_transfer : IsTerm e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => PeriodUniformization.tendsto_of_flat_valuation_transfer

theorem IsTerm.period_uniformization_nat_cast (n : ℕ) [n.AtLeastTwo] :
    IsTerm e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => PeriodUniformization.period_uniformization_nat_cast _

theorem IsTerm.add (h : IsTerm e F) (k : IsTerm e G) : IsTerm e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem IsTerm.mul (h : IsTerm e F) (k : IsTerm e G) : IsTerm e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem IsTerm.fg_adjoin_and_is_transcendence_basis (h : IsTerm e F) (k : IsTerm e G) : IsTerm e fun a i v => F a i v - G a i v :=
  fun n => (h n).fg_adjoin_and_is_transcendence_basis (k n)

theorem IsTerm.hol_100 (h : IsTerm e F) (k : IsTerm e G) : IsTerm e fun a i v => F a i v / G a i v :=
  fun n => (h n).hol_100 (k n)

theorem IsTerm.exi_106 (h : IsTerm e F) : IsTerm e fun a i v => -F a i v :=
  fun n => (h n).exi_106

theorem IsTerm.exi_104 (h : IsTerm e F) : IsTerm e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).exi_104

theorem IsTerm.pow (h : IsTerm e F) {n : A → ℕ} (hn : Computable n) : IsTerm e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem IsTerm.computable_ite {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : IsTerm e F) (k : IsTerm e G) :
    IsTerm e fun a i v => if q a then F a i v else G a i v :=
  fun n => PeriodUniformization.computable_ite hq (h n) (k n)

theorem IsTerm.is_term_list_sum {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : IsTerm e F) {l : A → List B}
    (hl : Computable l) : IsTerm e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).is_term_list_sum hl

theorem IsTerm.is_term_list_prod {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : IsTerm e F) {l : A → List B}
    (hl : Computable l) : IsTerm e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).is_term_list_prod hl

theorem IsTerm.compatible_transform_sum_range {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : IsTerm e F) {n : A → ℕ}
    (hn : Computable n) : IsTerm e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).compatible_transform_sum_range hn

theorem IsTerm.is_term_prod_range {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : IsTerm e F) {n : A → ℕ}
    (hn : Computable n) : IsTerm e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).is_term_prod_range hn

theorem IsTerm.is_term_sum_1 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, IsTerm e (F k)) :
    IsTerm e fun a i v => ∑ k, F k a i v :=
  fun n => PeriodUniformization.is_term_sum_1 fun k => h k n

theorem IsTerm.is_term_prod [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, IsTerm e (F k)) :
    IsTerm e fun a i v => ∏ k, F k a i v :=
  fun n => PeriodUniformization.is_term_prod fun k => h k n

theorem IsTerm.eq (h : IsTerm e F) (k : IsTerm e G) : DerivationPlaceConditions e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem DerivationPlaceConditions.congr (h : DerivationPlaceConditions e P) (k : ∀ a i v, P a i v ↔ Q a i v) : DerivationPlaceConditions e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem DerivationPlaceConditions.comp (h : DerivationPlaceConditions e P) {g : B → A} (hg : Computable g) : DerivationPlaceConditions e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem DerivationPlaceConditions.derivation_place_of_computable_pred {q : A → Prop} (hq : ComputablePred q) : DerivationPlaceConditions e fun a i (_ : ι → Ω i) => q a :=
  fun _ => DifferentialGeneratingSystem.derivation_place_of_computable_pred hq

theorem DerivationPlaceConditions.exists_approx_of_decomposition_invariant (q : Prop) [Decidable q] : DerivationPlaceConditions e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => DifferentialGeneratingSystem.exists_approx_of_decomposition_invariant q

theorem DerivationPlaceConditions.prime_power_window_not (h : DerivationPlaceConditions e P) : DerivationPlaceConditions e fun a i v => ¬ P a i v :=
  fun n => (h n).prime_power_window_not

theorem DerivationPlaceConditions.eve_100 (h : DerivationPlaceConditions e P) (k : DerivationPlaceConditions e Q) : DerivationPlaceConditions e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).eve_100 (k n)

theorem DerivationPlaceConditions.lattice_spanning_witness_of_partition (h : DerivationPlaceConditions e P) (k : DerivationPlaceConditions e Q) : DerivationPlaceConditions e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).lattice_spanning_witness_of_partition (k n)

theorem DerivationPlaceConditions.projective_point_condition_mono (h : DerivationPlaceConditions e P) (k : DerivationPlaceConditions e Q) : DerivationPlaceConditions e fun a i v => P a i v → Q a i v :=
  fun n => (h n).projective_point_condition_mono (k n)

theorem DerivationPlaceConditions.iff (h : DerivationPlaceConditions e P) (k : DerivationPlaceConditions e Q) : DerivationPlaceConditions e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem DerivationPlaceConditions.uniform_padic_forall_list {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : DerivationPlaceConditions e P) {l : A → List B}
    (hl : Computable l) : DerivationPlaceConditions e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).uniform_padic_forall_list hl

theorem DerivationPlaceConditions.bounded_complexity_exists_mem {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : DerivationPlaceConditions e P) {l : A → List B}
    (hl : Computable l) : DerivationPlaceConditions e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).bounded_complexity_exists_mem hl

theorem DerivationPlaceConditions.polynomial_relation_bounded_forall {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : DerivationPlaceConditions e P) {n : A → ℕ}
    (hn : Computable n) : DerivationPlaceConditions e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).polynomial_relation_bounded_forall hn

theorem DerivationPlaceConditions.polynomial_pair_bounded_exists {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : DerivationPlaceConditions e P) {n : A → ℕ}
    (hn : Computable n) : DerivationPlaceConditions e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).polynomial_pair_bounded_exists hn

theorem DerivationPlaceConditions.derivation_place_forall [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, DerivationPlaceConditions e (P k)) :
    DerivationPlaceConditions e fun a i v => ∀ k, P k a i v :=
  fun n => DifferentialGeneratingSystem.derivation_place_forall fun k => h k n

theorem DerivationPlaceConditions.derivation_place_conditions_exists [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, DerivationPlaceConditions e (P k)) :
    DerivationPlaceConditions e fun a i v => ∃ k, P k a i v :=
  fun n => DifferentialGeneratingSystem.derivation_place_conditions_exists fun k => h k n

theorem DerivationPlaceConditions.exists_valuation_adapted_coordinates {e : ∀ i, Alg_100 →+* Ω i} (h : DerivationPlaceConditions (fun i => (e i).comp (algebraMap R Alg_100)) P) : DerivationPlaceConditions e P :=
  fun n => (h n).exists_valuation_adapted_coordinates

theorem DerivationPlaceConditions.pull {J : Type 1} (h : DerivationPlaceConditions e P) (s : J → I) :
    DerivationPlaceConditions (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem IsTerm.exists_integral_reindexing (h : IsTerm e F) (s : ι → κ) : IsTerm e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem DerivationPlaceConditions.exists_integral_reindexing (h : DerivationPlaceConditions e P) (s : ι → κ) : DerivationPlaceConditions e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem DerivationPlaceConditions.exists_fraction_of_adjoin_eq [Finite ι] (h : DerivationPlaceConditions e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    DifferentialGeneratingSystem e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).exists_polynomial_lift_with_support (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (val_166.computable_list_get_default (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem differential_system_exists {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : DifferentialGeneratingSystem e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    DifferentialGeneratingSystem e fun a i v => ∃ y, Q a i v y := by
  refine (h.exists_padic_list_of_length (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [iterated_transform_add hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [iterated_transform_add hw]
    convert q using 2 with k
    rw [list_coordinate_eq_get _ (hw.symm ▸ (ε k).2)]
    simp

theorem DerivationPlaceConditions.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : DerivationPlaceConditions e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    DerivationPlaceConditions e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => differential_system_exists ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem DerivationPlaceConditions.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : DerivationPlaceConditions e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    DerivationPlaceConditions e fun a i x => ∀ y, P a i x y :=
  (DerivationPlaceConditions.ex (P := fun a i x y => ¬ P a i x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by simp

theorem DerivationPlaceConditions.matrix_abs_value_exists_1 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : DerivationPlaceConditions e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    DerivationPlaceConditions e fun a i x => ∃ y, P a i x y :=
  (DerivationPlaceConditions.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.exists_integral_reindexing fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem DerivationPlaceConditions.matrix_condition_forall {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : DerivationPlaceConditions e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    DerivationPlaceConditions e fun a i x => ∀ y, P a i x y :=
  (DerivationPlaceConditions.matrix_abs_value_exists_1 (P := fun a i x y => ¬ P a i x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by simp

theorem DerivationPlaceConditions.derivation_conditions_exists {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : DerivationPlaceConditions e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    DerivationPlaceConditions e fun a i x => ∃ y, P a i x y :=
  (DerivationPlaceConditions.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem DerivationPlaceConditions.derivation_place_conditions_forall {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : DerivationPlaceConditions e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    DerivationPlaceConditions e fun a i x => ∀ y, P a i x y :=
  (DerivationPlaceConditions.derivation_conditions_exists (P := fun a i x y => ¬ P a i x y) h.prime_power_window_not).prime_power_window_not.congr fun _ _ _ => by simp

theorem DerivationPlaceConditions.subst [Finite ι] (h : DerivationPlaceConditions e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, IsTerm e (t k)) :
    DerivationPlaceConditions e fun a i x => P a i fun k => t k a i x :=
  (DerivationPlaceConditions.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((DerivationPlaceConditions.derivation_place_forall fun k => (IsTerm.exists_complex_lattice_realization (Sum.inr k : κ ⊕ ι)).eq ((ht k).exists_integral_reindexing Sum.inl)).eve_100
      (h.exists_integral_reindexing Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem DerivationPlaceConditions.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, IsTerm e fun a i x => s a i x k)
    (ht : ∀ k, IsTerm e fun a i x => t a i x k) : DerivationPlaceConditions e fun a i x => s a i x = t a i x :=
  (DerivationPlaceConditions.derivation_place_forall fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem DerivationPlaceConditions.exi_110 [Finite κ] (s t : κ → ι) :
    DerivationPlaceConditions e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  DerivationPlaceConditions.fun (fun k => IsTerm.exists_complex_lattice_realization (s k)) fun k => IsTerm.exists_complex_lattice_realization (t k)

theorem DerivationPlaceConditions.aut_100 [Finite κ] (s : κ → ι) : DerivationPlaceConditions e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  DerivationPlaceConditions.fun (t := fun _ _ _ => 0) (fun k => IsTerm.exists_complex_lattice_realization (s k)) fun _ => IsTerm.exists_bounded_local_ideal_expansion

theorem DerivationPlaceConditions.proportional_of_torsion [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, IsTerm e fun a i x => s a i x k) (ht : ∀ k, IsTerm e fun a i x => t a i x k) :
    DerivationPlaceConditions e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  DerivationPlaceConditions.matrix_abs_value_exists_1 (P := fun a i x c => s a i x = c • t a i x)
    (DerivationPlaceConditions.fun (fun k => (hs k).exists_integral_reindexing some) fun k => (IsTerm.exists_complex_lattice_realization none).mul ((ht k).exists_integral_reindexing some))

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem encard_le_iff_exists_enumeration {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem DerivationPlaceConditions.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : DerivationPlaceConditions e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : DerivationPlaceConditions e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : DifferentialGeneratingSystem e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.exists_fraction_of_adjoin_eq (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact val_166.add (Computable.const _) (val_166.add (val_166.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : DifferentialGeneratingSystem e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    DifferentialGeneratingSystem.polynomial_pair_bounded_exists (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (DifferentialGeneratingSystem.derivation_place_forall fun k => (PeriodUniformization.exists_complex_lattice_realization (Computable.const _)).eq (PeriodUniformization.exists_complex_lattice_realization (val_166.add (Computable.const _)
        (val_166.add (val_166.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (differential_system_exists ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.projective_point_condition_mono h2).prime_power_window_not).prime_power_window_not
  refine (h3.exists_padic_list_of_length (val_166.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (encard_le_iff_exists_enumeration 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [iterated_transform_add hw] at q
    exact ⟨fun j k => cont_diff_at_complex_linear_apply w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [iterated_transform_add hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have dot_product_singleton_words : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, list_coordinate_eq_get _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, dot_product_singleton_words]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact IsTerm.exists_complex_lattice_realization _ | exact IsTerm.exists_bounded_local_ideal_expansion | exact IsTerm.tendsto_of_flat_valuation_transfer | exact IsTerm.period_uniformization_nat_cast _
  | refine IsTerm.add ?_ ?_ | refine IsTerm.fg_adjoin_and_is_transcendence_basis ?_ ?_ | refine IsTerm.mul ?_ ?_ | refine IsTerm.hol_100 ?_ ?_
  | refine IsTerm.exi_106 ?_ | refine IsTerm.exi_104 ?_ | refine IsTerm.pow ?_ (Computable.const _)
  | refine IsTerm.is_term_sum_1 fun _ => ?_ | refine IsTerm.is_term_prod fun _ => ?_)

macro "h_arg_13723" : tactic => `(tactic| repeat' first
  | assumption | exact DerivationPlaceConditions.exi_110 _ _ | exact DerivationPlaceConditions.aut_100 _
  | refine DerivationPlaceConditions.prime_power_window_not ?_ | refine DerivationPlaceConditions.eve_100 ?_ ?_ | refine DerivationPlaceConditions.lattice_spanning_witness_of_partition ?_ ?_ | refine DerivationPlaceConditions.iff ?_ ?_
  | refine DerivationPlaceConditions.projective_point_condition_mono ?_ ?_ | refine DerivationPlaceConditions.matrix_condition_forall ?_ | refine DerivationPlaceConditions.matrix_abs_value_exists_1 ?_ | refine DerivationPlaceConditions.derivation_place_conditions_forall ?_
  | refine DerivationPlaceConditions.derivation_conditions_exists ?_ | refine DerivationPlaceConditions.all ?_ | refine DerivationPlaceConditions.ex ?_
  | refine DerivationPlaceConditions.derivation_place_forall fun _ => ?_ | refine DerivationPlaceConditions.derivation_place_conditions_exists fun _ => ?_ | exact DerivationPlaceConditions.exists_approx_of_decomposition_invariant _)

example : DerivationPlaceConditions e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  h_arg_13723

end ind_102
