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

variable {l T T' z D₀ local_congruence_of_intertwining km σ₁ h_arg_12568 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : FiniteEvaluationScheme l} {integral_family_condition_2 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev siegel_representation_condition (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (D₀ local_congruence_of_intertwining z : ℕ) [Fact (2 ≤ z)] (P : IndexedFrame) (p : MonomialParameters) (km σ₁ h_arg_12568 : ℕ) {RationalMatrixFamilyBounds : Type}
    [Fintype RationalMatrixFamilyBounds] (f : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData) : PeriodDomainRepresentation :=
  ⟨finite_evaluation_model h D₀ local_congruence_of_intertwining, RationalMatrixFamilyBounds, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_arg_12568, f⟩

def Non_101.frobenius_descent_of_stable {A : Type} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (arg : C → A → modular_matrix_space T × (Pl ⊕ U)) (φ : C → (A → F) → DifferentialHeightData)
    (t₀ : A) : Non_101 C A Pl U → Bool → (Option A → BoundedLatticePairs l) → DifferentialHeightData
  | .inl c, false => fun a => algebraic_independent_of_adjoin_eq_top (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma Non_101.evaluation_frame_reindex {A : Type} [Fintype A] (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (arg : C → A → modular_matrix_space T × (Pl ⊕ U))
    (φ : C → (A → F) → DifferentialHeightData) (t₀ : A) (a : Non_101 C A Pl U × modular_matrix_space T' → Option A → BoundedLatticePairs l) :
    ∏ v, ∏ b, Non_101.frobenius_descent_of_stable ε arg φ t₀ v.1 b (a v) = algebraic_independent_of_adjoin_eq_top (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, Non_101.frobenius_descent_of_stable, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_indicator_eq_indicator_forall]
  rw [mul_comm]
  exact congrArg (· * _) (indicator_congr ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_conjugate_integral_order : card (@ConjugateIntegralOrder integral_family_condition_2) = integral_family_condition_2.a + 3 := by simp [add_comm]

lemma evaluation_scheme_bound (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (hm : 2 * 2 ^ l ≤ local_congruence_of_intertwining) (ha : integral_family_condition_2.a + 3 ≤ z) {P : IndexedFrame} {p : MonomialParameters}
    (hV : integral_family_condition_2.AffineRelationSystem D₀ 0 P.i₀) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (arg : C → @ConjugateIntegralOrder integral_family_condition_2 → modular_matrix_space T × (Pl ⊕ U))
    (rel : C → @padic_presentation_condition integral_family_condition_2) {f : (modular_matrix_space T → Pl → F) → DifferentialHeightData}
    (hf : ∀ x, f x = ∑ u : modular_matrix_space T → U → F, ∏ g, ∏ c, @padic_presentation_condition.ev integral_family_condition_2 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U)} {ρ : Equiv.Perm (@ConjugateIntegralOrder integral_family_condition_2)} (s1 : ∀ p, Non_101.exists_bounded_monomial_representation arg (σ p) = Non_101.exists_bounded_monomial_representation arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, Non_101.exists_bounded_monomial_representation arg q = Non_101.exists_bounded_monomial_representation arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (PairedRepresentationBounds : (Empty → F) → Prop)
    {f' : (Pl × modular_matrix_space T' → BoundedLatticePairs l) → DifferentialHeightData} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    RationalBoxApproximation (siegel_representation_condition h D₀ local_congruence_of_intertwining z P p km σ₁ h_arg_12568 f') 0 (card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') * (integral_family_condition_2.a + 6)) PairedRepresentationBounds (fun _ => f')
      fun _ (a : Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T' → Option (@ConjugateIntegralOrder integral_family_condition_2) → BoundedLatticePairs l) =>
        algebraic_independent_of_adjoin_eq_top ((∀ p g, a (p, g) none = a (σ p, g + (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (Non_101.eventually_exists_algebraic_model ρ p, g) (some r)) := by
  have determinant_product_equations_of_fintype := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => Non_101.optional_place_transition v i, fun v b _ => Non_101.frobenius_descent_of_stable ε arg (fun c => @padic_presentation_condition.ev integral_family_condition_2 (rel c))
    (.inl 0) v.1 b, by simp [BlockMatrixModel.hom_100]; omega, by simp [BlockMatrixModel.hom_100]; omega,
    fun _ _ => (Pol_101.const _).mono (by simp [BlockMatrixModel.hom_100]) zero_le, fun _ _ => (Pol_101.const _).mono (by simp [BlockMatrixModel.hom_100]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => Non_101.exists_optional_place_preimage o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact evaluation_height_condition_2.eq h ..
    · simp only [Non_101.frobenius_descent_of_stable]
      split_ifs
      exacts [evaluation_height_condition_2.factorial_mem_prime_of_log_norm_bound h hV hm (rel c.1) some _, evaluation_height_condition_2.tendsto_of_flat_valuation_transfer]
    all_goals exact evaluation_height_condition_2.tendsto_of_flat_valuation_transfer
  · refine (sum_le_card_nsmul _ _ (card (Option (@ConjugateIntegralOrder integral_family_condition_2)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_conjugate_integral_order, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← Non_101.prod_frame_reindex ε arg x (fun c => @padic_presentation_condition.ev integral_family_condition_2 (rel c)) (.inl 0)]
    refine (Non_101.invariant_fiber_criterion ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @padic_presentation_condition.ev integral_family_condition_2 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, Non_101.evaluation_frame_reindex, ← mul_assoc, mul_right_comm, indicator_mul_indicator, indicator_mul_indicator]
    exact congrArg (· * _) (indicator_congr ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_evaluation_frames_le {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (Non_101 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem affine_relation_of_decomposition (h : satisfies_evaluation_scheme 𝓜 integral_family_condition_2) (hm : 2 * 2 ^ l ≤ local_congruence_of_intertwining) (ha : integral_family_condition_2.a + 3 ≤ z) {P : IndexedFrame} {p : MonomialParameters}
    (hV : integral_family_condition_2.AffineRelationSystem D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (modular_matrix_space T → Pl → F) → DifferentialHeightData} (hf : @has_prescribed_valuation_exponents integral_family_condition_2 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((integral_family_condition_2.a + 3) ^ 2 * y * 2 ^ T'))) :
    ClosedProjectiveEmbedding (siegel_representation_condition h D₀ local_congruence_of_intertwining z P p km σ₁ h_arg_12568 fun x : Pl × modular_matrix_space T' → BoundedLatticePairs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (integral_family_condition_2.a + 3) (2 * (integral_family_condition_2.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := constant_on_fibers_of_invariant (Non_101.exists_bounded_monomial_representation arg)
  obtain ⟨ρ, r2⟩ := exists_unique_controlled_labelling (@ConjugateIntegralOrder integral_family_condition_2)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = integral_family_condition_2.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @ConjugateIntegralOrder integral_family_condition_2 := (Fintype.equivFinOfCardEq (card_conjugate_integral_order.trans hα.symm)).symm
  have hY : card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U) ≤ 2 * α * y := by
    simpa only [card_conjugate_integral_order, hα] using card_evaluation_frames_le (A := @ConjugateIntegralOrder integral_family_condition_2) (card_conjugate_integral_order ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := evaluation_scheme_bound (km := km) (σ₁ := σ₁) (h_arg_12568 := h_arg_12568) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (Num_100 σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') = measure_element at hX hS
  have hB' : card D * (measure_element * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have finsupp_identity : 4 * (measure_element * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (Non_101 C (@ConjugateIntegralOrder integral_family_condition_2) Pl U × modular_matrix_space T') := fun b => Equiv.prodShear (cond b (Non_101.eventually_exists_algebraic_model ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p)))
  let cell : Bool → Fin z → Option (@ConjugateIntegralOrder integral_family_condition_2) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (measure_element * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    equivariant_iff_skew_translation.2 ⟨_, fun p => cond (β k) 0 (Non_101.exists_common_exceptional_integer ε arg p - Non_101.exists_common_exceptional_integer ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@ConjugateIntegralOrder integral_family_condition_2), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, finite_matrix_family_condition.exists_root_reflection_matrix _, (hS.mono le_rfl ?_).congr fun ω a => indicator_congr ?_, fun _ _ => fin_orthonormal_basis.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (measure_element * integral_family_condition_2.a)]
  · nlinarith [Nat.zero_le (measure_element * integral_family_condition_2.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (measure_element * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
