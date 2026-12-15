module

public import P.ExistsMapOfAevalEqZeroIff_M88323

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_16
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem shift_sum_elim_add (T : Inv_100 B Z W V X) (y : V → P) (n m : ℕ) :
    labelled_configuration_relation (siegel_family_prod (T.exists_uniform_valuation_bound_of_is_algebraic n) (T.exists_uniform_valuation_bound_of_is_algebraic m)) (Sum.elim y y) (T.exists_uniform_valuation_bound_of_is_algebraic (n + m)) y :=
  (labelled_configuration_prod _ _ y).trans <| labelled_configuration_relation.square_corner_bounds_reindex (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [Inv_100.exists_bounded_integer_kernel_generators, Ari_102.exists_bounded_integer_kernel_generators, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, Fin.prod_univ_add, Fin.appendEquiv]

theorem labelled_configuration_relation_refl (T : Inv_100 B Z W V X) (y : V → P) : labelled_configuration_relation T y (T.exists_uniform_valuation_bound_of_is_algebraic 1) y :=
  labelled_configuration_relation.square_corner_bounds_reindex (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [Inv_100.exists_uniform_valuation_bound_of_is_algebraic]

theorem siegel_pow_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := family_ne_zero_iff.1 h0
  exact family_ne_zero_iff.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [Inv_100.exists_uniform_valuation_bound_of_is_algebraic] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : MonotoneTensorFunctional P₀} (hne_106 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hne_106 hG

theorem weighted_configuration_estimate {J : Type} [Fintype J] (p₀ : P₀) {T : Inv_100 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → rational_label_condition y φ → weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ) ≠ 0 →
      F.val (is_term_eval_section (weighted_configuration_value y φ ((T.exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ)) (padic_complex_valuation_partial_deriv p₀ y)) ≤ n * s) :
    ∃ ψ : LabelledConfigurationFunctional (P₀ ⊕ J) B G, ψ.edge_embedding_compatible F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (ProbabilityAction (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.exists_uniform_valuation_bound_of_is_algebraic n, y⟩, n * s)
  have hB : MultiplicativeMajorantFamily F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, siegel_pow_ne_zero h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, shift_sum_elim_add T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : labelled_configuration_relation (T.exists_uniform_valuation_bound_of_is_algebraic 0) y (scalar_of_preserves_annihilator B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          labelled_configuration_relation.square_corner_bounds_reindex (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [Inv_100.exists_uniform_valuation_bound_of_is_algebraic, scalar_of_preserves_annihilator, Inv_100.siegel_family_of_rat_function]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := exists_weighted_configuration F p₀ (labelled_configuration_relation.trans hle h1) hR
        exact hR'.trans ((F.number_field_polynomial_of_local_data _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, eva_108, hR'⟩ := exists_weighted_configuration F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ eva_108)
  obtain ⟨ψ, hψ, hb⟩ := exists_extrema_of_bounded_zpow p₀ hne_106 hG hB
  exact ⟨ψ, hψ, (value_mono_of_labelled ψ (labelled_configuration_relation_refl T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (siegel_pow_ne_zero h0 1))⟩

omit hne_106 hG in
theorem weighted_configuration_empty (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_configuration_value (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [weighted_configuration_value, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit hne_106 hG in
theorem extended_siegel_family_product {M' : Type} [Fintype M] [Fintype M'] (T : Inv_100 B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (analytic_polynomial_bound_3 : B → Finset M) (h_arg_5410 : B → Finset M') :
    labelled_configuration_relation (siegel_family_prod ((T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3) ((T.exists_uniform_valuation_bound_of_is_algebraic m).extend_siegel_family node h_arg_5410))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.exists_uniform_valuation_bound_of_is_algebraic (n + m)).extend_siegel_family node fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b) (Sum.elim y pos) := by
  refine (((siegel_product_comparison _ node analytic_polynomial_bound_3 _).configuration_relation_prod_right.trans
    (siegel_product_comparison _ node h_arg_5410 _).configuration_relation_product).trans
    (labelled_configuration_relation.square_corner_bounds_reindex (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => flat_bound_of_surjective_tests (flat_bound_of_surjective_tests (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (flat_bound_of_surjective_tests (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((shift_sum_elim_add T y n m).configuration_relation_prod_right.trans
      ((((labelled_configuration_prod _ _ pos).trans (scaled_kernel_generators node pos analytic_polynomial_bound_3 h_arg_5410).2).configuration_relation_product).trans
        (siegel_prod_related_extension _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [siegel_family_prod, sum_bilinear_columns_mul_transpose, sum_family_inl, sum_family_inr, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem exists_compatible_labelled_functional [Nonempty V] {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, tensor_family_condition F (T.exists_uniform_valuation_bound_of_is_algebraic n) y node pos (n * s) r) :
    ∃ ψ : LabelledConfigurationFunctional P₀ B G, ψ.edge_embedding_compatible F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have eva_108 : ∀ n (M : Type) [Fintype M] (analytic_polynomial_bound_3 : B → Finset M), (∀ b, (analytic_polynomial_bound_3 b).Nonempty) →
      (T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3 ≠ 0 := fun n M _ analytic_polynomial_bound_3 hM =>
    (siegel_prod_related_extension _ _ _ (Sum.elim y pos)).local_factor_congruence
      (siegel_family_prod_ne_zero (siegel_pow_ne_zero h0 n) (scaled_pair_sum_ne_zero node hM))
  let 𝒲 : Set (ProbabilityAction (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (analytic_polynomial_bound_3 : B → Finset M), (∀ b, (analytic_polynomial_bound_3 b).Nonempty) ∧ w = (⟨_, _, _, _, (T.exists_uniform_valuation_bound_of_is_algebraic n).extend_siegel_family node analytic_polynomial_bound_3,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (analytic_polynomial_bound_3 b).card)}
  have hB : MultiplicativeMajorantFamily F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      eva_108 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, analytic_polynomial_bound_3, hM, rfl⟩ _ ⟨m, M', _, h_arg_5410, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b,
        fun b => (hM b).product (hM' b), rfl⟩, extended_siegel_family_product T _ node _ n m analytic_polynomial_bound_3 h_arg_5410, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (analytic_polynomial_bound_3 b ×ˢ h_arg_5410 b).card =
          Real.log (analytic_polynomial_bound_3 b).card + Real.log (h_arg_5410 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, analytic_polynomial_bound_3, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := exists_weighted_configuration F p₀ hle hR
      rw [weighted_configuration_empty] at hne' hR'
      exact hR'.trans (h n M analytic_polynomial_bound_3 u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := exists_extrema_of_bounded_zpow p₀ hne_106 hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (analytic_polynomial_bound_3 : B → Finset M), (∀ b, (analytic_polynomial_bound_3 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (scaled_pair_sum node analytic_polynomial_bound_3) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (analytic_polynomial_bound_3 b).card := by
    intro n M _ analytic_polynomial_bound_3 hM
    have := hb _ ⟨n, M, inferInstance, analytic_polynomial_bound_3, hM, rfl⟩ (eva_108 n M analytic_polynomial_bound_3 hM)
    rwa [binary_monomial_row_succ ψ (siegel_product_comparison _ _ _ _) (siegel_prod_related_extension _ _ _ _),
      val_siegel_family_prod ψ (siegel_pow_ne_zero h0 n) (scaled_pair_sum_ne_zero node hM), pow ψ] at this
  refine ⟨ψ.exi_108 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (nonneg_of_invariant_approximation ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (comparison_flags b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [comparison_flags, hb']]
      simp [comparison_flags]
    have := key 0 Bool (comparison_flags b) fun b' => by by_cases hb : b' = b <;> simp [comparison_flags, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [LabelledConfigurationFunctional.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (value_mono_of_labelled ψ (fiber_configuration_value node _ b)).trans this

end Ari_102.FiniteConfigurations.FiniteEnumeration_16
