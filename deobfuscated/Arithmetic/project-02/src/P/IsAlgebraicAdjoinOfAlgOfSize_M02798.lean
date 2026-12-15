import P.ExistsChartForParameterFiber_M53953
import P.EffectiveFormBoundMono_M13607
import P.EffectiveFormBoundMono_M60071

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound
open w_arith.V.weighted_order_bound.Moc_101 w_arith.V.EffectiveHeightBounds
open Fintype (card)

namespace exists_bounded_local_derivation_basis

open w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield.PolynomialSupport_3 (bounded_rename_of_le alg_of_size_reindex)

theorem exceptional_reindex_iff {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    Exceptional_1 e (t ∘ π) ↔ Exceptional_1 e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      bounded_rename_of_le π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      bounded_rename_of_le π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem alg_of_size_comp_equiv {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    Alg_102 e (t ∘ π) x ↔ Alg_102 e t x :=
  ⟨alg_of_size_reindex π.symm (fun p => by simp), alg_of_size_reindex π fun _ => rfl⟩

theorem is_algebraic_adjoin_of_alg_of_size {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : Alg_102 g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem algebraic_dependence_of_basis {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : AnalyticLocalSection) {g : ℕ}

theorem coordinates_is_transcendence_basis (hS : X.Pol_100 g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact is_algebraic_adjoin_of_alg_of_size hS.indep (hS.size.1 k)
    | inr l => exact is_algebraic_adjoin_of_alg_of_size hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (algebraic_dependence_of_basis ha)

theorem transcendence_basis_update_inv (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (exists_geometric_bound_of_generators X) := by
  have h2 : IsTranscendenceBasis ℚ (exists_geometric_bound_of_generators X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem top_finitely_generated_over_bot (hS : X.Pol_100 g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem fg_top_of_polynomial_reconstruction (hS : X.Pol_100 g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem derivation_eq_zero_on_bot (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem linear_independent_of_dual_derivations {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (h_loc_16134 : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', h_loc_16134] using this

theorem constant_weight_filtration_membership (hS : X.Pol_100 g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem coordinate_derivation_eq_ite (hS : X.Pol_100 g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (exists_geometric_bound_of_generators X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : exists_geometric_bound_of_generators X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [exists_geometric_bound_of_generators, AnalyticLocalSection.y]
    rw [hc, X.vertical a _ (constant_weight_filtration_membership X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : exists_geometric_bound_of_generators X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [exists_geometric_bound_of_generators, AnalyticLocalSection.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def split_coordinate_equiv_2 : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem chart_y_eq_comp (A : LocalDerivationBasis X) : A.exists_chart_for_parameter_fiber.y = X.y ∘ split_coordinate_equiv_2 X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [split_coordinate_equiv_2, coord, AnalyticLocalSection.y]

theorem generator_alg_of_size (hS : X.Pol_100 g) (p : Fin X.m ⊕ Fin X.s) : Alg_102 g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem chart_polynomial_size_bounds (A : LocalDerivationBasis X) (hS : X.Pol_100 g) : A.exists_chart_for_parameter_fiber.Pol_100 (2 * g) := by
  have hy : ∀ p, A.exists_chart_for_parameter_fiber.y p = X.y (split_coordinate_equiv_2 X p) := fun p => congrFun (chart_y_eq_comp X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [chart_y_eq_comp X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact alg_of_size_reindex _ hy (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.alg_111 (hS.size.1 k) hle)
    · exact alg_of_size_reindex _ hy (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.alg_111 (hS.size.2.1 l) hle)
  · exact alg_of_size_reindex _ hy
      (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.alg_111 (generator_alg_of_size X hS (finSumFinEquiv.symm i)) hle)

end exists_bounded_local_derivation_basis

open exists_bounded_local_derivation_basis in
theorem number_field_extension_condition_147 : number_field_extension_condition_132 := by
  intro h_arg_7602 _ vert X g hS
  have hT := coordinates_is_transcendence_basis X hS
  have hB := transcendence_basis_update_inv X hT
  obtain ⟨D, h_loc_5765, h_loc_16134⟩ := h_arg_7602 X.K ⊥ (X.m + X.s) (exists_geometric_bound_of_generators X) hB
  have h_loc_9576 : FieldExtensionData.derivation_coordinate_condition ⊥ D (exists_geometric_bound_of_generators X) := ⟨fun i => h_loc_5765 i, h_loc_16134⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (exists_geometric_bound_of_generators X j) • D j :=
    fun E => vert X.K ⊥ _ (exists_geometric_bound_of_generators X) D hB h_loc_9576 E fun x hx => derivation_eq_zero_on_bot X E hx
  let aev_100 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (linear_independent_of_dual_derivations X h_loc_16134) fun E _ => by
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have has_deriv_at_radial_eval : ∀ i, aev_100 i = D i := fun i => Basis.mk_apply _ _ _
  have h_loc_9241 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad (X.D a)]
    simp only [coordinate_derivation_eq_ite X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : LocalDerivationBasis X := ⟨aev_100, hB, top_finitely_generated_over_bot X hS, fg_top_of_polynomial_reconstruction X hS, fun i j => by rw [has_deriv_at_radial_eval]; exact h_loc_16134 i j,
    fun a => by rw [has_deriv_at_radial_eval]; exact h_loc_9241 a⟩
  refine ⟨A, chart_polynomial_size_bounds X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.exists_chart_for_parameter_fiber.y = (φ ∘ X.y) ∘ split_coordinate_equiv_2 X := by rw [chart_y_eq_comp X A]; rfl
  rw [hc]
  exact ⟨exceptional_reindex_iff _ _, alg_of_size_comp_equiv _ _⟩

end w_arith.ExtensionMatrices
