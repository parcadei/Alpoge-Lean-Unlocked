import P.OrthogonalTripotentDecomposition_M32657
import P.ContDiffAtSmulFderivApply_M99259
import P.BoundedAevalOfCommonDenominator_M69567
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints_1.FiniteFieldIndexing.Y
open MvPolynomial IntermediateField Set GT IntegralPolynomialRelations_3 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1 Function
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open E291425 (base_field)
open Fintype (card)
variable {K σ : Type} [Field K] [Fintype σ] {w : σ → K} {g n : ℕ}

theorem fg_adjoin_and_is_transcendence_basis {ι : Type} (y : ι → K) [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (j : E →+* K) (x : ι → E), j ∘ x = y ∧ adjoin ℚ (range x) = ⊤ := by
  let E := Subfield.closure (range y)
  let x : ι → E := fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, E.subtype, x, rfl, top_le_iff.1 fun a _ => ?_⟩
  obtain ⟨b, m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (range x)).toSubfield.map E.subtype)).2
    (range_subset_iff.2 fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ m
theorem exists_integer_basis_of_coeff_bound {k ι : Type} [Field k] [Algebra k K] [Finite ι] {y : ι → K} (top : adjoin k (range y) = ⊤) :
    ∃ (r : ℕ) (φ : Fin r → ι), IsTranscendenceBasis k (y ∘ φ) := by
  have := isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range y))⟩
  obtain ⟨T, hT, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset hT).to_subtype
  choose φ hφ using fun i => hT ((Finite.equivFin T).symm i).2
  exact ⟨_, φ, (funext hφ : y ∘ φ = (↑) ∘ (Finite.equivFin T).symm) ▸ (isTranscendenceBasis_equiv _).2 b⟩
theorem evaluation_rational_cast {A B ι : Type} [Field A] [CharZero A] [Field B] [CharZero B] (j : A →+* B) (x : ι → A) (P : MvPolynomial ι ℚ) :
    aeval (j ∘ x) P = 0 ↔ aeval x P = 0 := by
  rw [show aeval (j ∘ x) P = j (aeval x P) from (comp_aeval_apply x j.toRatAlgHom P).symm, map_eq_zero]

variable [Algebra base_field K]
theorem exists_char_zero_realization (ids : independent_tuple_expression_bounds) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (s : RelativelyClosedPullbackField g w) (top : adjoin base_field (range w) = ⊤) (gt : GeneralType_1 base_field K) (e : Fin (card σ) ≃ σ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin n → Fin (card σ)) (j : E →+* K), j ∘ x = w ∘ e ∧
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, Alg_102 (U 40 (g + g)) (x ∘ T) (x b)) ∧ GeneralType_1 ℚ E ∧
      IsTranscendenceBasis base_field (w ∘ e ∘ T) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  obtain ⟨E, _, _, j, x, hx, exists_nonarchimedean_product_approximation⟩ := fg_adjoin_and_is_transcendence_basis (w ∘ e)
  obtain ⟨n, T, b⟩ := exists_integer_basis_of_coeff_bound (y := w ∘ e) (by rwa [e.surjective.range_comp])
  have le := Fintype.card_le_of_injective T (Injective.of_comp b.1.injective)
  rw [Fintype.card_fin (card σ)] at le
  have sz : ∀ b, Alg_102 (U 40 (g + g)) (x ∘ T) (x b) := fun l => by
    obtain ⟨H, h0, h1, h2⟩ := ((ids K σ (Fin n) (g + g) (add_le_add s.1 (le.trans s.1)) w _ b.1).2.2 (s.mono le_self_add)
      (range_comp_subset_range (e ∘ T) w) (e l) (mem_algebraicClosure_iff.2 (b.isAlgebraic_field.isAlgebraic _))).2
    refine ⟨H, h0, h1, (map_eq_zero j).1 ((comp_aeval_apply _ j.toIntAlgHom H).trans (Eq.trans ?_ h2))⟩
    congr 2
    ext o
    cases o
    exacts [congrFun hx _, congrFun hx _]
  have i : AlgebraicIndependent ℚ (x ∘ T) := .of_comp j.toRatAlgHom (by
    rw [show j.toRatAlgHom ∘ x ∘ T = (w ∘ e) ∘ T from congrArg (· ∘ T) hx]
    exact b.1.restrictScalars (algebraMap ℚ base_field).injective)
  have tb : IsTranscendenceBasis ℚ (x ∘ T) := i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin ℚ (range (x ∘ T))) E).restrictScalars ℚ)).2
      (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (of_not_not fun c => ?_))) (exists_nonarchimedean_product_approximation.ge trivial))⟩)
  · refine ⟨E, _, inferInstance, n, x, T, j, hx, exists_nonarchimedean_product_approximation, tb, sz, exi_145 ℚ base_field K E j.toRatAlgHom (show FG ⊤ from exists_nonarchimedean_product_approximation ▸ fg_adjoin_of_finite (finite_range x))
      ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨x (e.symm l), by simpa using congrFun hx (e.symm l)⟩))),
        b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg⟩ gt, b⟩
  · obtain ⟨H, h0, -, h2⟩ := sz l
    exact h0 ((((i.option_iff_transcendental _).2 c).restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h2)

theorem lifted_constraint_subspace (ids : independent_tuple_expression_bounds) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (s : RelativelyClosedPullbackField g w) (gt : GeneralType_1 base_field (adjoin base_field (range w))) (nb : adjoin base_field (range w) ≠ ⊥)
    (e : Fin (card σ) ≃ σ) : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin (n + 1) → Fin (card σ)),
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, Alg_102 (U 40 (g + g)) (x ∘ T) (x b)) ∧ GeneralType_1 ℚ E ∧
      AlgebraicIndependent base_field (w ∘ e ∘ T) ∧ ∀ y : σ → base_field, eval_eq_zero_of_mapped_theta_vanishing base_field w ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y → ∀ (F : Type) [Field F] [CharZero F] (φ : F →+* base_field)
        (y' : Fin (card σ) → F), φ ∘ y' = y ∘ e → eval_eq_zero_of_mapped_theta_vanishing ℚ x ≤ eval_eq_zero_of_mapped_theta_vanishing ℚ y' := by
  let A := adjoin base_field (range w)
  let u : σ → A := fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin base_field (range u) = ⊤ := lift_injective A (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have id : eval_eq_zero_of_mapped_theta_vanishing base_field u = eval_eq_zero_of_mapped_theta_vanishing base_field w := Ideal.ext fun P => (map_eq_zero_iff A.val Subtype.val_injective).symm.trans
    (Eq.congr_left (comp_aeval_apply u A.val P))
  obtain ⟨E, _, _, n, x, T, j, hx, a1, a2, a3, le_one_sub_inv_mul, b⟩ := exists_char_zero_realization ids exi_145 (w := u) ⟨s.1, id ▸ s.2⟩ top gt e
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap base_field A).injective
  cases n with
  | zero =>
    have := b.isEmpty_iff_isAlgebraic.1 inferInstance
    refine (nb (eq_bot_iff.2 fun a m => ?_)).elim
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := base_field) (K := A)).2 ⟨a, m⟩
    exact IntermediateField.mem_bot.2 ⟨c, congrArg Subtype.val e⟩
  | succ n =>
    refine ⟨E, _, inferInstance, n, x, T, a1, a2, a3, le_one_sub_inv_mul, b.1.map' (f := A.val) Subtype.val_injective, fun y h F _ _ φ y' e' P p => ?_⟩
    have := (id.trans_le h) (x := rename e (map (algebraMap ℚ base_field) P)) (by
      change aeval u _ = 0
      rw [aeval_rename, aeval_map_algebraMap, ← hx]
      exact (evaluation_rational_cast j x P).2 p)
    change aeval y _ = 0 at this
    rw [aeval_rename, aeval_map_algebraMap, ← e'] at this
    exact (evaluation_rational_cast φ y' P).1 this

theorem tendsto_of_flat_valuation_transfer (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (h_arg_10645 : number_field_place_condition_2) {f : Fin (n + 1) → σ} (i : AlgebraicIndependent base_field (w ∘ f)) (c : card σ ≤ g) :
    ∃ P ∉ eval_eq_zero_of_mapped_theta_vanishing base_field w, ZeroFreePolydisc (U 4 g) P ∧ ∀ y : σ → base_field, (Exceptional_1 g (y ∘ f) ∨ NormalizedWeightCoordinates (U 1 g) (y (f 0))) → eval y P = 0 := by
  have evr_100 : g + 65536 ≤ U 1 g := add_le_succ_growth 0 g
  have blm_100 : g + 65536 ≤ U 2 g := add_le_succ_growth 1 g
  have group_action_of_lie_data := Injective.of_comp i.injective
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ((h_arg_10645 K σ Empty (U 2 g) (by simp; omega)).2.2.1 (eval_eq_zero_of_mapped_theta_vanishing base_field w) (RingHom.ker_isPrime _)).1
  refine ⟨P, p1, p2.mono (period_block_projection le_rfl), fun y h => ?_⟩
  suffices ∃ Q ≠ 0, ZeroFreePolydisc (U 2 g) Q ∧ aeval (y ∘ f) Q = 0 by
    obtain ⟨Q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := this
    obtain ⟨R, rfl⟩ := projection_eq_of_bracket_eq_zero (rename f Q) (fun c => q0 (i.eq_zero_of_aeval_eq_zero Q ((aeval_rename _ _ _).symm.trans c))) (bracket_quadratic_form_le.exists_polynomial_lift_with_support (by omega) group_action_of_lie_data)
    rw [map_mul, eval_rename, ← coe_aeval_eq_eval]
    exact mul_eq_zero_of_left definable_formula_exists_arrays _
  have le := (Fintype.card_le_of_injective f group_action_of_lie_data).trans c
  rcases h with ⟨H, h0, h1, h2⟩ | h
  · exact ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ base_field).injective_int)).2 h0,
      ((cont_diff_and_polynomial_of_linear_generators K _ Empty g (by simpa using le)).2.2.1 H h1).mono (by omega), by rwa [aeval_map_algebraMap]⟩
  · have := ((cont_diff_and_polynomial_of_linear_generators K (Fin (n + 1)) (Fin 2) (U 1 g) (by rw [Fintype.card_fin 2]; omega)).2.1 ![C (y (f 0)), monomial (Finsupp.single 0 1) ((-1 : ℤ) : base_field)]
      (Fin.forall_fin_two.2 ⟨zero_free_polydisc_const (by omega) h, zero_free_polydisc_monomial_1 (by omega) (rational_weight_normalization (by simp; omega)) (by simp; omega)⟩)).1
    refine ⟨_, fun c => ?_, this.mono (period_block_projection le_rfl), by simp [eval_monomial]⟩
    simpa [eval_monomial] using congrArg (MvPolynomial.eval fun _ => y (f 0) + 1) c

theorem exists_extension_matrix_data (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* base_field), Module.finrank ℚ F ≤ U 1 g ∧
    (NumberField.discr F).natAbs ≤ U 1 g ∧ (∀ a ∈ LevelFieldConditions g, ∃ b, φ b = a) ∧ ∀ b (c : ℕ), g ≤ c → Height.logHeight₁ b ≤ c → NormalizedWeightCoordinates (U 1 c) (φ b) := by
  obtain ⟨i, a, b⟩ := (exists_exponential_counting_parameters g).2.2.2.2.2.2
  refine ⟨LevelFieldConditions g, _, i, (LevelFieldConditions g).subtype, a.trans (bounded_power_estimate (le_upper_bound 0 _)), b.trans (bounded_power_estimate (le_upper_bound 0 _)), fun a m => ⟨⟨a, m⟩, rfl⟩,
    fun x c l h => ((exists_exponential_counting_parameters c).2.2.1 _ (level_field_conditions_mono l x.2) ?_).mono (bounded_power_estimate (le_upper_bound 0 _))⟩
  have e : PolynomialExtensions_1.ad_action_eq_commutator x.1 = Height.logHeight₁ x / Module.finrank ℚ (LevelFieldConditions g) := PolynomialExtensions_1.exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 ⟨LevelFieldConditions g, i.to_finiteDimensional⟩ x
  exact e.trans_le ((div_le_self (Height.zero_le_logHeight₁ x) (Nat.one_le_cast.2 Module.finrank_pos)).trans h)
end UniformPoints_1.FiniteFieldIndexing.Y
