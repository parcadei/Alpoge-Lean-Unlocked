import P.ExistsEndomorphismEventuallyCongruent_M21015
import P.ExistsMapOfAevalEqZeroIff_M78531

namespace ind_102.ComputablePrimePolynomials

open val_166 Filter

theorem eventually_saturated_lift {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → Alg_100 → PadicAlgCl p}
    {e : Alg_100 → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : FormalPointLift) (s : ℕ → Alg_100) :
    ∀ᶠ i in F, (φ.IsSaturated_1 p fun k => w i (s k)) ↔ φ.IsSaturated_1 p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.exists_bounded_projection_code + 1) => h (s k)] with i hi
  exact saturated_congr φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem finite_galois_list_orbit (xs : List Alg_100) : {distinguished_filtration | ∃ g : RingAut Alg_100, xs.map g = distinguished_filtration}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite Alg_100).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : Alg_100 →+* Alg_100).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem get_default_map_zero {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable Alg_100] {A : Type} [Primcodable A]

theorem exists_computable_encoding : ∃ (c : Alg_100 → ℕ) (s : ℕ → Alg_100), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    computable_ite (computable_pred_eq id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [ComputableAlgebraicArithmetic]

theorem uniform_padic_predicate_comp (h : computable_saturated_formal_point_codes) {c : Alg_100 → ℕ} {s : ℕ → Alg_100} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (Alg_100 → PadicAlgCl p) → Prop}
    (hR : uniform_padic_predicate fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : Alg_100 →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : tensor_prime_condition fun (x : (A × List (Alg_100 × Alg_100)) × Alg_100 × Alg_100) _ _ v => v (c x.2.1) :=
    tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)
  have v2 : tensor_prime_condition fun (x : (A × List (Alg_100 × Alg_100)) × Alg_100 × Alg_100) _ _ v => v (c x.2.2) :=
    tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)
  have v3 : tensor_prime_condition fun (x : (A × List (Alg_100 × Alg_100)) × Alg_100 × Alg_100) _ _ v => v (c (x.2.1 + x.2.2)) :=
    tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)
  have le_mul_pow_succ_of_div_le : tensor_prime_condition fun (x : (A × List (Alg_100 × Alg_100)) × Alg_100 × Alg_100) _ _ v => v (c (x.2.1 * x.2.2)) :=
    tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)
  have h1 := exists_bounded_preimage_mod_kernel h ((((tensor_prime_condition.exists_complex_lattice_realization (const (c 1))).eq tensor_prime_condition.tendsto_of_flat_valuation_transfer).eve_100
    (((v3.eq (v1.add v2)).eve_100 (le_mul_pow_succ_of_div_le.eq (v1.mul v2))).uniform_padic_forall_list Computable.snd)).eve_100
    (hR.index Computable.fst))
  refine (FieldCoordinates.re_pred_exists_of_computable (comp_pow_eq_pow_comp h1.not (g := fun y : (ℕ × A) × List (Alg_100 × Alg_100) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (Alg_100 × Alg_100), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v wed_100 using hh'
    have shifted_commutator_sandwich_eq_zero : ∀ y : Alg_100 × Alg_100, ∀ᶠ S : Finset (Alg_100 × Alg_100) in
        (Ultrafilter.of (atTop : Filter (Finset (Alg_100 × Alg_100))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := exists_endomorphism_eventually_congruent (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (wed_100 S).1.1)
      (fun a b => (shifted_commutator_sandwich_eq_zero (a, b)).mono fun S hS => ((wed_100 S).1.2 _ hS).1)
      (fun a b => (shifted_commutator_sandwich_eq_zero (a, b)).mono fun S hS => ((wed_100 S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (eventually_saturated_lift (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (wed_100 S).2⟩

theorem exists_padic_embedding_test (h : computable_saturated_formal_point_codes) (hc : algebraic_numbers_coding) {P : prime_indexed_family A} (hP : uniform_padic_predicate P)
    {xs : A → List Alg_100} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : Alg_100 →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := exists_computable_encoding
  have shifted_commutator_sandwich_eq_zero : uniform_padic_predicate fun (y : A × List Alg_100) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List Alg_100 => y.2.map c) (by fun_prop)).finite_condition_congr
      fun y p _ v => by simp only [get_default_map_zero h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, uniform_padic_predicate_comp h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (shifted_commutator_sandwich_eq_zero.index (id'.pair hxs))⟩
  have mul_106 := uniform_padic_predicate_comp h h1 h3
    (R := fun (y : A × List (List Alg_100)) p _ w => ∀ distinguished_filtration ∈ y.2, ¬ P y.1 p fun i => w (distinguished_filtration.getD i 0))
    ((shifted_commutator_sandwich_eq_zero.index (g := fun y : (A × List (List Alg_100)) × List Alg_100 => (y.1.1, y.2))
      (by fun_prop)).prime_power_window_not.uniform_padic_forall_list Computable.snd)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ComputablePred fun y : (ℕ × A) × List (List Alg_100) =>
      y.1.1.Prime ∧ ∀ distinguished_filtration ∈ y.2, ∃ g : RingAut Alg_100, (xs y.1.2).map g = distinguished_filtration :=
    eventually_mono (computable_pred_prime_comp (by fun_prop))
      (computable_pred_forall_mem_list (r := fun (y : (ℕ × A) × List (List Alg_100)) distinguished_filtration => ∃ g : RingAut Alg_100, (xs y.1.2).map g = distinguished_filtration)
        (comp_pow_eq_pow_comp hc (g := fun z : ((ℕ × A) × List (List Alg_100)) × List Alg_100 => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (FieldCoordinates.re_pred_exists (FieldCoordinates.re_pred_and ad_mul_vec_eq_inclusion_mul_ad_mul_projection.to_re (FieldCoordinates.re_pred_comp_computable mul_106
    (g := fun y : (ℕ × A) × List (List Alg_100) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', exists_map_of_aeval_eq_zero_iff x.1, fun distinguished_filtration hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY distinguished_filtration hy
    refine hh ⟨hp', (exists_map_of_aeval_eq_zero_iff x.1).comp (g : Alg_100 →+* Alg_100), ?_⟩
    simp only [get_default_map_zero (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(finite_galois_list_orbit (xs x.2)).toFinset.toList, ⟨hp.out, fun distinguished_filtration hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', lie_bracket_eq_zero_of_ne⟩
    obtain ⟨g, rfl⟩ := exists_action_comp_embedding e' e
    refine lie_bracket_eq_zero_of_ne ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [get_default_map_zero (map_zero g)]
    exact he

theorem approximate_translation_weight_bound (h : computable_saturated_formal_point_codes) (hc : algebraic_numbers_coding) : ∃ e : MarkedSubalgebraFamily, marked_family_condition e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List Alg_100) × Bool) → List Alg_100, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have com_109 : Computable fun y : List ((ℕ × List Alg_100) × Bool) × (ℕ × List Alg_100) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computable_idx_of (hxs.comp (exists_level_three_translate Computable.fst)) Computable.snd)
  have shifted_commutator_sandwich_eq_zero := exists_padic_embedding_test h hc ((((exists_universal_chart_overlap h).comp (exists_level_three_translate (exists_level_three_translate Computable.snd)) com_109).iff
    (uniform_padic_predicate.const (computable_pred_eq (snd Computable.snd) (const true)))).uniform_padic_forall_list id') hxs
  obtain ⟨e, he⟩ := computable_constraint_criterion (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => Alg_100 →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List Alg_100) e => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = q.1 ∧ φ.IsSaturated_1 p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨exists_map_of_aeval_eq_zero_iff p⟩)
    (shifted_commutator_sandwich_eq_zero.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [get_default_map_zero (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := exists_endomorphism_eventually_congruent (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [eventually_saturated_lift he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [FormalPointLift.binary_encoding_inj_on (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    comp_pow_eq_pow_comp he (g := fun x : (ℕ × ℕ) × List Alg_100 => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end ind_102.ComputablePrimePolynomials

namespace ind_102

theorem approximate_translation_weight_bound [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] (h : computable_saturated_formal_point_codes) (hc : algebraic_numbers_coding) :
    ∃ e : MarkedSubalgebraFamily, marked_family_condition e :=
  ComputablePrimePolynomials.approximate_translation_weight_bound h hc

end ind_102
