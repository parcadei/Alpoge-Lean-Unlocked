module

public import P.DetScaledEvaluationsEqSmul_M02548
public import P.ExistsRootReflectionMatrix_M57481

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ local_congruence_of_intertwining km σ₁ h_arg_12568 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : FiniteEvaluationScheme l} {integral_family_condition_2 : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev siegel_representation_condition (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (D₀ local_congruence_of_intertwining z : ℕ) [Fact (2 ≤ z)] (P : IndexedFrame) (p : MonomialParameters) (km σ₁ h_arg_12568 : ℕ)
    {RationalMatrixFamilyBounds : Type} [Fintype RationalMatrixFamilyBounds] (f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : PeriodDomainRepresentation :=
  ⟨finite_evaluation_model h D₀ local_congruence_of_intertwining, RationalMatrixFamilyBounds, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_arg_12568, f⟩

def Non_101.frobenius_descent_of_stable {A : Type} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (arg : C → A → modular_matrix_space T × (Pl ⊕ U))
    (φ : C → (A → F) → DifferentialHeightData) (t₀ : A) : Non_101 C A Pl U → Bool → (Option A → BoundedLatticePairs l) → DifferentialHeightData
  | .inl c, false => fun a => algebraic_independent_of_adjoin_eq_top (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma Non_101.evaluation_frame_reindex {A : Type} [Fintype A] (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T)
    (arg : C → A → modular_matrix_space T × (Pl ⊕ U)) (φ : C → (A → F) → DifferentialHeightData) (t₀ : A)
    (a : Non_101 C A Pl U × modular_matrix_space T' → Option A → BoundedLatticePairs l) :
    ∏ v, ∏ b, Non_101.frobenius_descent_of_stable ε arg φ t₀ v.1 b (a v) =
      algebraic_independent_of_adjoin_eq_top (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, Non_101.frobenius_descent_of_stable, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prod_indicator_eq_indicator_forall]
  rw [mul_comm]
  exact congrArg₂ _ (indicator_congr ⟨fun h c t g => h g (c, t), fun h g matrix_reduction_of_auxiliary_bounds => h matrix_reduction_of_auxiliary_bounds.1 matrix_reduction_of_auxiliary_bounds.2 g⟩) rfl

lemma card_conjugate_integral_order : card (@ConjugateIntegralOrder integral_family_condition_2) = integral_family_condition_2.a + 3 := by
  simp [ConjugateIntegralOrder, add_comm]

lemma evaluation_scheme_bound (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (hm : 2 * 2 ^ l ≤ local_congruence_of_intertwining) (ha : integral_family_condition_2.a + 3 ≤ z) {P : IndexedFrame} {p : MonomialParameters}
    (hV : integral_family_condition_2.AffineRelationSystem D₀ 0 P.i₀) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (arg : C → @ConjugateIntegralOrder integral_family_condition_2 → modular_matrix_space T × (Pl ⊕ U))
    (rel : C → @padic_presentation_condition integral_family_condition_2) {f : (modular_matrix_space T → Pl → F) → DifferentialHeightData}
    (hf : ∀ x, f x = ∑ u : modular_matrix_space T → U → F, ∏ g, ∏ c, @padic_presentation_condition.ev integral_family_condition_2 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U)} {ρ : Equiv.Perm (@ConjugateIntegralOrder integral_family_condition_2)}
    (s1 : ∀ p, Non_101.exists_bounded_monomial_representation arg (σ p) = Non_101.exists_bounded_monomial_representation arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, Non_101.exists_bounded_monomial_representation arg q = Non_101.exists_bounded_monomial_representation arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (PairedRepresentationBounds : (Empty → F) → Prop)
    {f' : (Pl × modular_matrix_space T' → BoundedLatticePairs l) → DifferentialHeightData}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    RationalBoxApproximation (siegel_representation_condition h D₀ local_congruence_of_intertwining z P p km σ₁ h_arg_12568 f') 0 (card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') * (integral_family_condition_2.a + 6))
      PairedRepresentationBounds (fun _ => f')
      fun _ (a : Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T' → Option (@ConjugateIntegralOrder integral_family_condition_2) → BoundedLatticePairs l) =>
        algebraic_independent_of_adjoin_eq_top ((∀ p g, a (p, g) none = a (σ p, g + (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (Non_101.eventually_exists_algebraic_model ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => Non_101.optional_place_transition v i,
    fun v b _ => Non_101.frobenius_descent_of_stable ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [BlockMatrixModel.hom_100, card_conjugate_integral_order]; omega, by simp [BlockMatrixModel.hom_100]; omega,
    fun _ _ => (Pol_101.const _).mono (by simp [BlockMatrixModel.hom_100]) zero_le',
    fun _ _ => (Pol_101.const _).mono (by simp [BlockMatrixModel.hom_100]) zero_le',
    ?_, ?_, fun _ o => Non_101.exists_optional_place_preimage o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact evaluation_height_condition_2.eq h _ _
    · dsimp only [Non_101.frobenius_descent_of_stable]
      split_ifs
      · exact evaluation_height_condition_2.factorial_mem_prime_of_log_norm_bound h hV hm (rel c.1) some _
      · exact evaluation_height_condition_2.tendsto_of_flat_valuation_transfer
    all_goals exact evaluation_height_condition_2.tendsto_of_flat_valuation_transfer
  · intro κ _
    refine (sum_le_card_nsmul _ _ (integral_family_condition_2.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold o097893
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, card_conjugate_integral_order]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (Non_101.prod_frame_reindex ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      Non_101.invariant_fiber_criterion ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, Non_101.evaluation_frame_reindex, ← mul_assoc, indicator_mul_indicator, mul_right_comm, indicator_mul_indicator]
    exact congrArg (· * _) (indicator_congr ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma card_evaluation_frames_le {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (Non_101 C A Pl U) ≤ 2 * card A * y := by
  simp only [Non_101, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem affine_relation_of_decomposition (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (hm : 2 * 2 ^ l ≤ local_congruence_of_intertwining) (ha : integral_family_condition_2.a + 3 ≤ z) {P : IndexedFrame} {p : MonomialParameters}
    (hV : integral_family_condition_2.AffineRelationSystem D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (modular_matrix_space T → Pl → F) → DifferentialHeightData} (hf : @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T'))) :
    ClosedProjectiveEmbedding (siegel_representation_condition h D₀ local_congruence_of_intertwining z P p km σ₁ h_arg_12568 fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (integral_family_condition_2.a + 3) (2 * (integral_family_condition_2.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := constant_on_fibers_of_invariant (Non_101.exists_bounded_monomial_representation (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := exists_unique_controlled_labelling (@ConjugateIntegralOrder integral_family_condition_2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (integral_family_condition_2.a + 3) ≃ @ConjugateIntegralOrder integral_family_condition_2 := (Fintype.equivFinOfCardEq card_conjugate_integral_order).symm
  have hX : card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U) ≤ 2 * (integral_family_condition_2.a + 3) * y := by
    have := card_evaluation_frames_le (A := @ConjugateIntegralOrder integral_family_condition_2) (by rw [card_conjugate_integral_order]; omega) hy hP hU hC
    rwa [card_conjugate_integral_order] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (Non_101.eventually_exists_algebraic_model ρ) σ)
    fun p => Equiv.addRight (cond b 0 (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p)))
  let cell : Bool → Fin z → Option (@ConjugateIntegralOrder integral_family_condition_2) := fun b j =>
    cond b (if hj : j.1 < integral_family_condition_2.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') * (integral_family_condition_2.a + 3) ≤
      2 * ((integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (modular_matrix_space T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') * ((integral_family_condition_2.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => equivariant_iff_skew_translation.2 ⟨_,
      fun p => cond (β k) 0 (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@ConjugateIntegralOrder integral_family_condition_2), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (integral_family_condition_2.a + 3) 1, nofun, _, by simp, finite_matrix_family_condition.exists_root_reflection_matrix _, ?_,
      fun _ _ => fin_orthonormal_basis.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((evaluation_scheme_bound h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => indicator_congr ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [valuation_bound_polynomial_eval, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [valuation_bound_polynomial_eval, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [valuation_bound_polynomial_eval, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [valuation_bound_polynomial_eval, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (integral_family_condition_2.a + 3) 1 ≤ integral_family_condition_2.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
