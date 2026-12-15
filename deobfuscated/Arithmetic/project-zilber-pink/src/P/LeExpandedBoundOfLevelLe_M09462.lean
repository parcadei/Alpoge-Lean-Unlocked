import P.PowerSeriesEvaluationCondition_M24435
import P.IsDependentOverSetMono_M79974

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AckermannBounds_1
open MvPolynomial

theorem le_expanded_bound_of_level_le (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem valuation_bound_mono_3 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem iterate_bound_add (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem zero_free_polydisc_rename {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : ZeroFreePolydisc R P) :
    ZeroFreePolydisc R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact zero_is_dependent (projective_scaling_pos (h.2 0))⟩
theorem equiv_snd_1 {K α β : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] {T : EvenAutomorphicFunctionConditions K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (WeightedAutomorphyFactor.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : WeightedAutomorphyFactor.ι K β → WeightedAutomorphyFactor.ι K α ⊕ WeightedAutomorphyFactor.ι K β) (WeightedAutomorphyFactor.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (zero_free_polydisc_rename Sum.inr_injective p) (zero_free_polydisc_rename Sum.inr_injective q)
theorem coordinate_eq_of_dependence {σ : Type} [Fintype σ] {R : ℕ} {w w' : period_point_functional.W} {a a' : σ → ℂ} (h : Eqv period_point_functional R w a w' a') {c : ℂ} (k : is_dependent_over_set R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := WeightedAutomorphyFactor.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (zero_free_polydisc_variable (projective_scaling_pos k) _) (zero_free_polydisc_const k)).1
    (((eval_X (f := WeightedAutomorphyFactor.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem exists_dual_coordinate_matrix (exists_bounded_analytic_order : K.power_series_valuation_extension_principle) (definable_coordinate_bounds : K.local_valuation_condition_9) : K.span_of_bounded_automorphy := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, smooth_transition_chain_rule ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, distinguished_value_2⟩ := (exists_bounded_analytic_order Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (equiv_snd_1 q) h.1,
      coordinate_eq_of_dependence (equiv_snd_1 q) (by simpa using exists_int_eq_coordinate (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => coordinate_eq_of_dependence (equiv_snd_1 q) (zero_is_dependent r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have h_le_4472 : ∀ j, x j = 0 → y j = 0 := h_le_4472
  have h_loc_9460 : dependent_automorphy_entries ℂ (A 5 R) y := fun j => is_dependent_over_set_mono_1 (definable_coordinate_bounds.1 Unit (σ → ℂ) (A 2 R) (le_trans b (le_expanded_bound_of_level_le 2 R)) (n0 _) (n1.trans (le_expanded_bound_of_level_le 2 R)) () y
    (fun j => Empty.elim j) distinguished_value_2 j) ((iterate_bound_add 1 2 R).trans_le (valuation_bound_mono_3 (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ mixed_anticommutator_eq_scaled_delta)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨mixed_anticommutator_eq_scaled_delta, h_loc_9460⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, h_le_4472 j c])

end PolynomialMethods.AckermannBounds_1
