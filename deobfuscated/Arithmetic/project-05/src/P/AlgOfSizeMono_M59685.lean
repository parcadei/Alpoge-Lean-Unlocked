module
public import P.ExplicitInequalities_M28577

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open w_arith.V.EffectiveForm_1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  unfold Alg_102 Exceptional_1 Bounded_1 at *
  obtain ⟨H, hH, ⟨hd, hs⟩, hx⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right two_pos hg)⟩, hx⟩

private theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (y i) := by
  classical
  have eva_108 : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.mpr fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  have exists_weighted_homogeneous_monic_relation : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).totalDegree ≤ g :=
    (MvPolynomial.totalDegree_sub _ _).trans (by
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, max_self]
      exact hg)
  have hcard : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support.card ≤ 2 := by
    refine (Finset.card_le_card (MvPolynomial.support_sub _ _ _)).trans ((Finset.card_union_le _ _).trans ?_)
    simp [MvPolynomial.support_X]
  have hcoeff : ∀ a, ((MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).coeff a).natAbs ≤ 1 :=
    fun a => by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      split_ifs <;> simp
  have hsum : ∑ a ∈ (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support,
      ((MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).coeff a).natAbs ≤ 2 ^ g :=
    calc _ ≤ ∑ _a ∈ (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun a _ => hcoeff a
      _ ≤ 2 ^ 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hcard
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg
  have exi_115 : MvPolynomial.aeval (fun o : Option τ => o.elim (y i) y)
      (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact sub_self _
  unfold Alg_102 Exceptional_1 Bounded_1
  exact ⟨_, eva_108, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, exi_115⟩

private theorem valuation_subalgebra_condition_mono {E : FinitelyIndexedField} {O : ValuationSubring E.K} {L L' : Set E.K} {g g' : ℕ} {ι : Type}
    {ξ : ι → E.K} {R : Subalgebra ℚ E.K} (h : valuation_subalgebra_condition E O L g ξ R) (hL : L' ⊆ L) (hg : g' ≤ g) :
    valuation_subalgebra_condition E O L' g' ξ R :=
  ⟨h.1, h.2.1, fun s hs log_height_le_of_size_bound hO => h.2.2.1 s (hL hs) (alg_111 log_height_le_of_size_bound hg) hO, fun D hD =>
    ⟨(h.2.2.2 D hD).1, fun s hs log_height_le_of_size_bound => (h.2.2.2 D hD).2 s (hL hs) (alg_111 log_height_le_of_size_bound hg)⟩⟩

private theorem valuation_subalgebra_condition_bot {E : FinitelyIndexedField} {O : ValuationSubring E.K} (hq : ∀ q : ℚ, (q : E.K) ∈ O) {L : Set E.K}
    (hL : L ⊆ (⊥ : Subalgebra ℚ E.K)) (g : ℕ) {ι : Type} (ξ : ι → E.K) : valuation_subalgebra_condition E O L g ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ E.K E.K) (r : E.K), r ∈ (⊥ : Subalgebra ℚ E.K) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ _ => hL hs, fun D _ =>
    ⟨fun r hr => ?_, fun s hs _ => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (hL hs), zero_div]
    exact isIntegral_zero

private theorem empty_generators_subset_bot {K : Type} [Field K] [CharZero K] (c : Fin 0 → K) :
    (gen c : Set K) ⊆ (⊥ : Subalgebra ℚ K) := by
  intro x hx
  rw [SetLike.mem_coe, gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hx
  exact Algebra.mem_bot.mpr hx

private theorem algebraic_set_eq_of_range_eq {K γ : Type} [Field K] [CharZero K] (c : γ → K) (S : Set K)
    (h : Set.range c = S) : {x | IsAlgebraic (gen c) x} = {x : K | IsAlgebraic (Algebra.adjoin ℚ S) x} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← h]
  exact IntermediateField.isAlgebraic_adjoin_iff

private theorem algebraic_adjoin_mono_1 {K : Type} [Field K] [CharZero K] {S T : Set K}
    (h : ∀ x ∈ S, IsAlgebraic (Algebra.adjoin ℚ T) x) {a : K} (ha : IsAlgebraic (Algebra.adjoin ℚ S) a) :
    IsAlgebraic (Algebra.adjoin ℚ T) a :=
  ha.adjoin_of_forall_isAlgebraic fun x hx => h x hx.1

private theorem algebraic_family_intermediate_field_bound {K : Type} [Field K] [CharZero K] {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin ℚ S)

private theorem is_algebraic_of_subset {K : Type} [Field K] [CharZero K] {S T : Set K} (h : S ⊆ T) {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ S) x) : IsAlgebraic (Algebra.adjoin ℚ T) x :=
  hx.tower_top_of_subalgebra_le (Algebra.adjoin_mono h)

private theorem prime_window_dominates_doubling {G : ℕ → ℕ} (h : Num_100 G) (b : ℕ) : 2 * b ≤ G b :=
  calc 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

theorem number_field_valuation_extension_2 : number_field_local_condition_10 := by
  intro G G' blo_104 _ hA hS E _ O g hq hy hcard
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card E.τ = n := ⟨_, rfl⟩
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (by omega : b ≤ 2 * b).trans (prime_window_dominates_doubling blo_104.1 b)
  have hmono : Monotone fun m => G^[m] g := fun _ _ h => Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family h g
  have has_independent_restrictions : ∀ m, g ≤ G^[m] g := fun m => Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family m g
  have hP : ∀ s : Finset E.τ, ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K),
      AlgebraicIndependent ℚ ξ ∧ (∀ j, IsAlgebraic (Algebra.adjoin ℚ (E.y '' s)) (ξ j)) ∧
      (∀ i ∈ s, IsAlgebraic (Algebra.adjoin ℚ (Set.range ξ)) (E.y i)) ∧
      (∀ j, Alg_102 (G^[2 * n] g) E.y (ξ j)) ∧
      valuation_subalgebra_condition E O {x | IsAlgebraic (Algebra.adjoin ℚ (E.y '' s)) x} (G^[2 * (n - s.card)] g) ξ R := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨R, hR⟩ := hA E O (G^[2 * n] g) (Fin 0) (Fin 0) Fin.elim0 Fin.elim0 ⊥ hq
        ⟨hcard.trans (has_independent_restrictions _), by simp, fun l => l.elim0⟩ (valuation_subalgebra_condition_bot hq (empty_generators_subset_bot _) _ _)
      rw [algebraic_set_eq_of_range_eq _ (E.y '' ((∅ : Finset E.τ) : Set E.τ)) (by simp)] at hR
      refine ⟨Fin 0, inferInstance, Fin.elim0, R, algebraicIndependent_empty_type, fun j => j.elim0,
        by simp, fun j => j.elim0, ?_⟩
      rw [Finset.card_empty, Nat.sub_zero]
      exact hR
    | insert a s ha ih =>
      obtain ⟨ι, _, ξ, R, hind, hξ, h_loc_8166, log_height_le_of_size_bound, hR⟩ := ih
      have hcs : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hle : (insert a s).card ≤ n := hn ▸ Finset.card_le_univ _
      obtain ⟨k, hk⟩ : ∃ k, n - (insert a s).card = k := ⟨_, rfl⟩
      have hk' : n - s.card = k + 1 := by omega
      have analytic_bound_of_normalizer_reduction : k + 1 ≤ n := by omega
      have hg1 : 1 ≤ g := by omega
      rw [hk'] at hR
      have e2 : G^[2 * (k + 1)] g = G (G^[2 * k + 1] g) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply']
      have e1 : G^[2 * k + 1] g = G (G^[2 * k] g) := Function.iterate_succ_apply' _ _ _
      let c : Option s → E.K := fun o => o.elim (E.y a) fun i => E.y i
      have hrs : Set.range (c ∘ some) = E.y '' (s : Set E.τ) := by
        ext x
        simp [c]
      have hrc : Set.range c = E.y '' ((insert a s : Finset E.τ) : Set E.τ) := by
        ext x
        simp [c, Option.exists]
        exact or_congr_left eq_comm
      have extended_function_family : ∀ m, g ≤ m → E.Inv_100 m c := by
        intro m hm
        refine ⟨hcard.trans hm, ?_, fun l => ?_⟩
        · simp only [Fintype.card_option, Fintype.card_coe]
          omega
        · cases l with
          | none => exact alg_106 E.y a (hg1.trans hm)
          | some i => exact alg_106 E.y i (hg1.trans hm)
      have global_bound_of_local_estimates : Transcendental (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) (E.y a) :=
        E.indep.transcendental_adjoin (by simpa using ha)
      have trace_bound_of_entry_bounds : Transcendental (gen (c ∘ some)) (c none) := by
        have : Transcendental (Algebra.adjoin ℚ (Set.range (c ∘ some))) (c none) := by
          rw [hrs]
          exact global_bound_of_local_estimates
        exact IntermediateField.transcendental_adjoin_iff.mpr this
      have hR1 : valuation_subalgebra_condition E O {x | IsAlgebraic (gen (c ∘ some)) x} (G (G^[2 * k + 1] g)) ξ R := by
        rw [algebraic_set_eq_of_range_eq _ _ hrs, ← e2]
        exact hR
      obtain ⟨α, R', hα, h_arg_13931, hR'⟩ := hS E O (G^[2 * k + 1] g) s ι c ξ R hq (extended_function_family _ (has_independent_restrictions _)) trace_bound_of_entry_bounds hR1
      obtain ⟨R'', hR''⟩ := hA E O (G^[2 * k] g) (Option s) (Option ι) c _ R' hq (extended_function_family _ (has_independent_restrictions _))
        (by rw [← e1]; exact hR')
      have hα' : IsAlgebraic (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) α := by
        rw [← hrs]
        exact IntermediateField.isAlgebraic_adjoin_iff.mp hα
      have h_loc_21735 : Alg_102 (G^[2 * (k + 1)] g) E.y (E.y a - α) := e2 ▸ h_arg_13931
      have hR'' : valuation_subalgebra_condition E O {x | IsAlgebraic (gen c) x} (G^[2 * k] g)
          (fun o : Option ι => o.elim (E.y a - α) ξ) R'' := hR''
      have hsub : E.y '' (s : Set E.τ) ⊆ E.y '' ((insert a s : Finset E.τ) : Set E.τ) :=
        Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hya : E.y a ∈ E.y '' ((insert a s : Finset E.τ) : Set E.τ) := ⟨a, by simp, rfl⟩
      have log_height_add_le_of_finrank_le : ∀ T : Set E.K, E.y a - α ∈ T → α ∈ T → E.y a ∈ Algebra.adjoin ℚ T := fun T h1 h2 => by
        simpa using add_mem (Algebra.subset_adjoin h1) (Algebra.subset_adjoin h2)
      refine ⟨Option ι, inferInstance, fun o => o.elim (E.y a - α) ξ, R'', ?_, ?_, ?_, ?_, ?_⟩
      · refine AlgebraicIndependent.option_iff.mpr ⟨hind, fun halg => global_bound_of_local_estimates ?_⟩
        have h1 : IsAlgebraic (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) (E.y a - α) :=
          algebraic_adjoin_mono_1 (by rintro _ ⟨j, rfl⟩; exact hξ j) halg
        refine algebraic_adjoin_mono_1 (S := {E.y a - α, α}) ?_ (algebraic_family_intermediate_field_bound (log_height_add_le_of_finrank_le _ (by simp) (by simp)))
        rintro x (rfl | rfl)
        · exact h1
        · exact hα'
      · rintro (_ | j)
        · refine algebraic_adjoin_mono_1 (S := {E.y a, α}) ?_
            (algebraic_family_intermediate_field_bound (sub_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))))
          rintro x (rfl | rfl)
          · exact algebraic_family_intermediate_field_bound (Algebra.subset_adjoin hya)
          · exact is_algebraic_of_subset hsub hα'
        · exact is_algebraic_of_subset hsub (hξ j)
      · have h_subset_101 : Set.range ξ ⊆ Set.range fun o : Option ι => o.elim (E.y a - α) ξ := by
          rintro _ ⟨j, rfl⟩
          exact ⟨some j, rfl⟩
        have hs' : ∀ i ∈ s, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun o : Option ι => o.elim (E.y a - α) ξ))
            (E.y i) := fun i hi => is_algebraic_of_subset h_subset_101 (h_loc_8166 i hi)
        have h_loc_12410 := algebraic_adjoin_mono_1 (by rintro _ ⟨i, hi, rfl⟩; exact hs' i hi) hα'
        intro i hi
        rcases Finset.mem_insert.mp hi with h | hi
        · rw [h]
          refine algebraic_adjoin_mono_1 (S := {E.y a - α, α}) ?_ (algebraic_family_intermediate_field_bound (log_height_add_le_of_finrank_le _ (by simp) (by simp)))
          rintro x (rfl | rfl)
          · exact algebraic_family_intermediate_field_bound (Algebra.subset_adjoin ⟨none, rfl⟩)
          · exact h_loc_12410
        · exact hs' i hi
      · rintro (_ | j)
        · exact alg_111 h_loc_21735 (hmono (by omega))
        · exact log_height_le_of_size_bound j
      · rw [hk, ← algebraic_set_eq_of_range_eq c _ hrc]
        exact hR''
  obtain ⟨ι, hι, ξ, R, hind, -, h_loc_8166, log_height_le_of_size_bound, hR⟩ := hP Finset.univ
  have hbound : G^[2 * n] g ≤ G' g := by
    have hj := blo_104.2 g
    rw [Function.iterate_one] at hj
    refine (hmono ?_).trans hj
    calc 2 * n ≤ G g := (by omega : 2 * n ≤ 2 * g).trans (prime_window_dominates_doubling blo_104.1 g)
      _ = G^[1] g := rfl
      _ ≤ G^[99] g := hmono (by norm_num)
  have house_zero_2 : n - (Finset.univ : Finset E.τ).card = 0 := by simp [Finset.card_univ, hn]
  rw [house_zero_2, mul_zero, Function.iterate_zero, id] at hR
  refine ⟨ι, hι, ξ, R, ?_, fun j => alg_111 (log_height_le_of_size_bound j) hbound, valuation_subalgebra_condition_mono hR (fun x _ => ?_) le_rfl⟩
  · refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, ⟨fun x => ?_⟩⟩
    refine algebraic_adjoin_mono_1 (S := Set.range E.y) ?_ (hy.isAlgebraic.isAlgebraic x)
    rintro _ ⟨i, rfl⟩
    exact h_loc_8166 i (Finset.mem_univ i)
  · have hu : E.y '' ((Finset.univ : Finset E.τ) : Set E.τ) = Set.range E.y := by
      ext
      simp
    show IsAlgebraic (Algebra.adjoin ℚ (E.y '' ((Finset.univ : Finset E.τ) : Set E.τ))) x
    rw [hu]
    exact hy.isAlgebraic.isAlgebraic x

end w_arith.log_derivative_unit_det_criterion
