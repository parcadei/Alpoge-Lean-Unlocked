import P.MapPowAndAevalOfMapMulRight_M87365

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 Computable

namespace integral_valuation_implication

abbrev PolynomialMatrixComplexityBounds : Type := ((ℕ × List Sea_100) × List ℕ × List Sea_100) × ℕ

abbrev ChainParameterIdentities : Type := List The_100 × List (List Sea_100) × Sea_100

def coordinate_search_condition (N : ℕ) (T : List ℕ) (Q : List Sea_100) (cs : List The_100) (translation_domain_condition : List (List Sea_100)) (η : ℕ → ℂ) :
    Prop :=
  OrderedRootData N T Q η ∧ (∀ L ∈ translation_domain_condition, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.theta_value_entry_nonvanishing N T η

def search_procedure_sequence_condition (N : ℕ) (E : List Sea_100) (T : List ℕ) (Q : List Sea_100) (translation_domain_condition : List (List Sea_100)) (x : ℕ → ℂ) : Prop :=
  siegel_scale_estimate E x ∧ OrderedRootData N T Q x ∧ ∃ L ∈ translation_domain_condition, ∀ U ∈ L, ev N U x = 0

def valuation_sequence_condition_2 (σ : List ℕ × The_100 → ℕ) (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (exists_independent_subfamily_span_eq (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, coordinate_search_condition y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ DifferentialCoordinateSystem y.1.1.2.1 η) ∧
  ∀ x, ¬ (search_procedure_sequence_condition y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (exists_independent_subfamily_span_eq y.1.1.2.1 x) = 0)


instance inst_primcodable_theta_value_table : Primcodable The_100 := inferInstance

instance inst_primcodable_chain_parameter_identities : Primcodable ChainParameterIdentities := inferInstance

instance inst_primcodable_bounds_prod_identities : Primcodable (PolynomialMatrixComplexityBounds × ChainParameterIdentities) := inferInstance

variable {α : Type} [Primcodable α]

lemma ring_expr_eval_of_computable (hT : ComputableRingExprRules) {n : α → ℕ} {U : α → Sea_100} (hn : Computable n) (hU : Computable U) :
    RingExpr fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => exists_independent_subfamily_span_eq (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma ring_expr_computable_substitution (hT : ComputableRingExprRules) {T : α → List ℕ} {U : α → Sea_100} (hT' : Computable T) (hU : Computable U) :
    RingExpr fun a x => (U a).val (exists_independent_subfamily_span_eq (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => exists_independent_subfamily_span_eq (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma sequence_relation_of_ring_expr_zero (hT : ComputableRingExprRules) {φ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) :
    sequence_relation_property fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma ordered_root_predicate (hD : ComputablePredicateRules) (hV : finite_place_uniformity_condition_1) :
    uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) η => OrderedRootData y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma uniform_padic_chain_predicate (hD : ComputablePredicateRules) (hT : ComputableRingExprRules) (hV : finite_place_uniformity_condition_1) :
    uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) η => coordinate_search_condition y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have h_loc_10516 : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.2.1) (hD.any (l := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × List Sea_100 => p.2)
      (sequence_relation_of_ring_expr_zero hT (ring_expr_eval_of_computable hT (n := fun q : ((PolynomialMatrixComplexityBounds × ChainParameterIdentities) × List Sea_100) × Sea_100 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) η => ∀ c ∈ y.2.1, ¬ c.theta_value_entry_nonvanishing y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.1) (hD.comp hV.1.2
      (f := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × The_100 => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((PolynomialMatrixComplexityBounds × ChainParameterIdentities) × The_100) × ℕ => p.2) (((hN.comp fst).pair (h_loc_10516.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (ordered_root_predicate hD hV) (hD.and hU hc)

lemma chain_parameter_predicate (hD : ComputablePredicateRules) (hT : ComputableRingExprRules) (hV : finite_place_uniformity_condition_1) :
    uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) x => search_procedure_sequence_condition y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) x => siegel_scale_estimate y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : uniform_padic_predicate fun (y : PolynomialMatrixComplexityBounds × ChainParameterIdentities) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.2.1) (hD.all (l := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × List Sea_100 => p.2)
      (sequence_relation_of_ring_expr_zero hT (ring_expr_eval_of_computable hT (n := fun q : ((PolynomialMatrixComplexityBounds × ChainParameterIdentities) × List Sea_100) × Sea_100 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (ordered_root_predicate hD hV) hU)

lemma re_pred_exists_valuation_sequence (hC : bombieri_lang_height_bound_2) (h_loc_18780 : ComputablePredicateClosure) (hD : ComputablePredicateRules) (hT : ComputableRingExprRules) (hE : REPredClosure)
    (h_loc_3361 : polynomial_lifting_condition_4) (hV : finite_place_uniformity_condition_1) {σ : List ℕ × The_100 → ℕ} (hσ : Computable σ) :
    REPred fun z : PolynomialMatrixComplexityBounds => ∃ w : ChainParameterIdentities, valuation_sequence_condition_2 σ (z, w) := by
  have h_loc_10516 : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.1.2 := snd.comp fst
  have h_loc_1476 : Computable fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.1)
      (P := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × The_100 => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((h_loc_10516.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((h_loc_18780.size.comp h_loc_1476).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have h_loc_8691 : is_admissible_polynomial_family fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities =>
      y.2.2.2.val (exists_independent_subfamily_span_eq (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (h_loc_10516.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, h_le_1258⟩ := h_loc_18780.subst (p := fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities => y.2.2.2.val X) ⟨fun y => y.2.2.2, h_loc_1476, fun _ => rfl⟩
      (h_loc_18780.ite hlt' (h_loc_18780.var (f := fun p : (PolynomialMatrixComplexityBounds × ChainParameterIdentities) × ℕ => p.2) snd) (h_loc_18780.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (h_le_1258 y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (exists_independent_subfamily_span_eq (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [range_restriction_apply]
    simp
  have h3 : REPred fun y : PolynomialMatrixComplexityBounds × ChainParameterIdentities =>
      ¬ y.2.2.2.val (exists_independent_subfamily_span_eq (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (h_loc_18780.isZero h_loc_8691).not
  have h4 := (h_loc_3361 _ _ (uniform_padic_chain_predicate hD hT hV)).2 _ h_loc_10516
  have h5 := (h_loc_3361 _ _ (hD.and (chain_parameter_predicate hD hT hV) (sequence_relation_of_ring_expr_zero hT (ring_expr_computable_substitution hT h_loc_10516 h_loc_1476)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end integral_valuation_implication

end w_arith.SearchHeights_1
