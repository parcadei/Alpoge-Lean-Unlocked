module

public import P.ExistsMapOfAevalEqZeroIff_M88323

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem shift_sum_elim_add (T : Inv_100 B Z W V X) (y : V → P) (n m : ℕ) :
    labelled_configuration_relation (siegel_family_prod (T.exists_uniform_valuation_bound_of_is_algebraic n) (T.exists_uniform_valuation_bound_of_is_algebraic m)) (Sum.elim y y) (T.exists_uniform_valuation_bound_of_is_algebraic (n + m)) y :=
  (labelled_configuration_prod ..).trans <| labelled_configuration_relation.square_corner_bounds_reindex (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [Inv_100.exists_bounded_integer_kernel_generators, exists_bounded_integer_kernel_generators, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem labelled_configuration_relation_refl (T : Inv_100 B Z W V X) (y : V → P) : labelled_configuration_relation T y (T.exists_uniform_valuation_bound_of_is_algebraic 1) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (SignExponentEncoding.matrix_bound_of_split_map (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [Inv_100.exists_uniform_valuation_bound_of_is_algebraic]

theorem siegel_pow_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 :=
  family_product_ne_zero (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : MonotoneTensorFunctional P₀} (hne_106 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hne_106 hG

theorem weighted_configuration_estimate {J : Type} [Fintype J] (p₀ : P₀) {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → rational_label_condition y φ → weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ) ≠ 0 →
      F.val (is_term_eval_section (weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ)) (padic_complex_valuation_partial_deriv p₀ y)) ≤ n * s) :
    ∃ ψ : LabelledConfigurationFunctional (P₀ ⊕ J) B G, ψ.edge_embedding_compatible F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → ProbabilityAction (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.exists_uniform_valuation_bound_of_is_algebraic n, y⟩, n * s)
  have b : MultiplicativeMajorantFamily F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, siegel_pow_ne_zero h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, shift_sum_elim_add T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : labelled_configuration_relation (T.exists_uniform_valuation_bound_of_is_algebraic 0) y (scalar_of_preserves_annihilator B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [Inv_100.exists_uniform_valuation_bound_of_is_algebraic, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function]
        obtain ⟨u, θ, φ, -, -, hle⟩ := exists_weighted_configuration F p₀ (labelled_configuration_relation.trans H e) hR
        rw [F.number_field_polynomial_of_local_data (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, eva_108, hle⟩ := exists_weighted_configuration F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ eva_108)
  obtain ⟨ψ, hψ, hb⟩ := exists_extrema_of_bounded_zpow p₀ hne_106 hG b
  exact ⟨ψ, hψ, (value_mono_of_labelled ψ (labelled_configuration_relation_refl T y)).trans ((hb _ ⟨1, rfl⟩ (siegel_pow_ne_zero h0 1)).trans_eq (by simp [o]))⟩

omit hne_106 hG in
theorem weighted_configuration_empty (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_configuration_value (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [weighted_configuration_value, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit hne_106 hG in
theorem extended_siegel_family_product {M' : Type} [Fintype M] [Fintype M'] (T : Inv_100 B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (analytic_polynomial_bound_3 : B → Finset M) (h_arg_5410 : B → Finset M') :
    labelled_configuration_relation (siegel_family_prod ((T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3) ((T.exists_uniform_valuation_bound_of_is_algebraic m).extend_siegel_family node h_arg_5410)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.exists_uniform_valuation_bound_of_is_algebraic (n + m)).extend_siegel_family node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) (Sum.elim y pos) := by
  refine ((siegel_product_comparison ..).configuration_relation_prod_right.trans (siegel_product_comparison ..).configuration_relation_product).trans (labelled_configuration_relation.trans ?_ (siegel_prod_related_extension ..))
  refine labelled_configuration_relation.trans ?_ ((shift_sum_elim_add T y n m).configuration_relation_prod_right.trans
    ((labelled_configuration_prod ..).trans (scaled_kernel_generators node pos analytic_polynomial_bound_3 h_arg_5410).2).configuration_relation_product)
  refine labelled_configuration_relation.square_corner_bounds_reindex (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => flat_bound_of_surjective_tests (flat_bound_of_surjective_tests (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (flat_bound_of_surjective_tests (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem exists_compatible_labelled_functional [Nonempty V] {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, tensor_family_condition F (T.exists_uniform_valuation_bound_of_is_algebraic n) y node pos (n * s) r) :
    ∃ ψ : LabelledConfigurationFunctional P₀ B G, ψ.edge_embedding_compatible F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (analytic_polynomial_bound_3 : B → Finset M), ProbabilityAction (P₀ ⊕ Empty) B × ℝ := fun n M _ analytic_polynomial_bound_3 =>
    (⟨_, _, _, _, (T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3, y'⟩, n * s + ∑ b, r b * Real.log (analytic_polynomial_bound_3 b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {analytic_polynomial_bound_3 : B → Finset M}, (∀ b, (analytic_polynomial_bound_3 b).Nonempty) →
      (T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3 ≠ 0 := fun n M _ analytic_polynomial_bound_3 hM =>
    (siegel_prod_related_extension _ node analytic_polynomial_bound_3 y').local_factor_congruence (siegel_family_prod_ne_zero (siegel_pow_ne_zero h0 n) (scaled_pair_sum_ne_zero node hM))
  have b : MultiplicativeMajorantFamily F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (analytic_polynomial_bound_3 : B → Finset M),
      (∀ b, (analytic_polynomial_bound_3 b).Nonempty) ∧ w = o n M analytic_polynomial_bound_3} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, analytic_polynomial_bound_3, hM, rfl⟩ _ ⟨m, M', _, h_arg_5410, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        extended_siegel_family_product T _ node _ n m analytic_polynomial_bound_3 h_arg_5410, le_of_eq ?_⟩
      have e : ∀ b, Real.log (analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b).card = Real.log (analytic_polynomial_bound_3 b).card + Real.log (h_arg_5410 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, analytic_polynomial_bound_3, hM, rfl⟩ R hR H
      have H' : labelled_configuration_relation (Inv_100.siegel_family_of_rat_function B R.T) (Sum.inl ∘ R.y) ((T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, eva_108, hle⟩ := exists_weighted_configuration F p₀ H' hR
      rw [weighted_configuration_empty] at eva_108 hle
      exact hle.trans (h n M analytic_polynomial_bound_3 u θ eva_108)
  obtain ⟨ψ, hψ, hb⟩ := exists_extrema_of_bounded_zpow p₀ hne_106 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {analytic_polynomial_bound_3 : B → Finset M}, (∀ b, (analytic_polynomial_bound_3 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (analytic_polynomial_bound_3 b).card := fun n M _ analytic_polynomial_bound_3 hM => by
    rw [← pow, ← val_siegel_family_prod ψ (siegel_pow_ne_zero h0 n) (scaled_pair_sum_ne_zero node hM)]
    exact (value_mono_of_labelled ψ (siegel_prod_related_extension ..)).trans (hb _ ⟨n, M, _, analytic_polynomial_bound_3, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.exi_108 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (analytic_polynomial_bound_3 := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := nonneg_of_invariant_approximation ψ (scaled_pair_sum node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (analytic_polynomial_bound_3 := comparison_flags b) fun b' => ⟨false, by unfold comparison_flags; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [comparison_flags, hb]) (by simp)] at this
    rw [LabelledConfigurationFunctional.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (value_mono_of_labelled ψ (fiber_configuration_value node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [comparison_flags]))

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
