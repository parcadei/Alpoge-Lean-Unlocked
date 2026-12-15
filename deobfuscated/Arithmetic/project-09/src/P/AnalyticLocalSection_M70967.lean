import P.FieldRangeLeOfRatiosGenerate_M67007

noncomputable section

namespace w_arith.SearchHeights_1.bombieri_lang_height_of_auxiliary_conditions

open MvPolynomial V.SchemeSetting_1

abbrev absolute_value_condition : Type := (ℕ × Sea_100 × List Sea_100 × List Sea_100) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def AnalyticLocalSection (a : absolute_value_condition) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem uniform_padic_analytic_section (hDL : ComputablePredicateRules) (h_mem_1944 : ComputableRingExprRules) : uniform_padic_predicate AnalyticLocalSection := by
  have hb : ComputablePred fun p : (absolute_value_condition × Sea_100) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    computable_pred_nat_lt Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have trace_bound_of_entry_bounds : RingExpr fun (p : (absolute_value_condition × Sea_100) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    eval_congr_of_eq_on_vars (h_mem_1944.ite hb (h_mem_1944.var Computable.snd) (h_mem_1944.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have wed_100 : RingExpr fun (q : absolute_value_condition × Sea_100) x => q.2.val (trunc q.1.1.1 x) :=
    eval_congr_of_eq_on_vars (h_mem_1944.val (c := Prod.snd) Computable.snd trace_bound_of_entry_bounds) fun q x => rfl
  have h0 := h_mem_1944.eq wed_100 (h_mem_1944.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : uniform_padic_predicate fun (a : absolute_value_condition) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    computable_relation_congr (hDL.all h0.1 (l := fun a : absolute_value_condition => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : uniform_padic_predicate fun (a : absolute_value_condition) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    computable_relation_congr (hDL.any h0.2 (l := fun a : absolute_value_condition => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : uniform_padic_predicate fun (a : absolute_value_condition) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    computable_relation_congr (h_mem_1944.eq (h_mem_1944.val (c := fun a : absolute_value_condition => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (h_mem_1944.var (f := fun _ : absolute_value_condition × ℕ => 0) (Computable.const 0)))
      (h_mem_1944.int (f := fun _ : absolute_value_condition => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : uniform_padic_predicate fun (a : absolute_value_condition) x => x (a.2 + 1) = 1 :=
    computable_relation_congr (h_mem_1944.eq (h_mem_1944.var (f := fun a : absolute_value_condition => a.2 + 1) (Computable.succ.comp Computable.snd))
      (h_mem_1944.int (f := fun _ : absolute_value_condition => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact computable_relation_congr (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : Sea_100} {G H : List Sea_100} {θ : ℂ}

theorem trunc_eq_head_tail {x : ℕ → ℂ} : trunc N x = field_range_le_of_ratios_generate (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [head_tail_succ, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def map_pow_and_aeval_of_map_mul_right (θ : ℂ) (N : ℕ) (c : Sea_100) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (field_range_le_of_ratios_generate (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem matrix_solution_eval (c : Sea_100) (z : Fin N → ℂ) : aeval z (map_pow_and_aeval_of_map_mul_right θ N c) = c.val (field_range_le_of_ratios_generate θ z) := by
  have h := val_map_ring_hom (aeval z).toRingHom (field_range_le_of_ratios_generate (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ field_range_le_of_ratios_generate (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = field_range_le_of_ratios_generate θ z := by
    funext i
    rw [Function.comp_apply, map_head_tail _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [map_pow_and_aeval_of_map_mul_right, ← e, ← h]
  rfl

theorem generating_point_specialization (c : Sea_100) (z : Fin N → ℂ) : c.val (field_range_le_of_ratios_generate θ z) =
    ∑ a ∈ Finset.range ((map_pow_and_aeval_of_map_mul_right θ N c).totalDegree + 1), aeval z (homogeneousComponent a (map_pow_and_aeval_of_map_mul_right θ N c)) := by
  rw [← matrix_solution_eval, ← map_sum, sum_homogeneousComponent]

theorem aeval_homogeneous_component_eq_zero_3 (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N G, c • y ∈ zerosOf_1 θ N G) {c : Sea_100} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ zerosOf_1 θ N G) (a : ℕ) : aeval z (homogeneousComponent a (map_pow_and_aeval_of_map_mul_right θ N c)) = 0 :=
  aeval_homogeneous_component_eq_zero_1 (fun s => by rw [matrix_solution_eval]; exact hG s z hz c hc) a

theorem homogeneous_zero_sets_comparison (h_loc_23519 : projective_valuation_iso_condition) (hPG : adjoin_condition_of_homogeneous_separation)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N G, c • y ∈ zerosOf_1 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N H, c • y ∈ zerosOf_1 θ N H)
    (hyp : Hyperbolic_1.height_exceptional_set_condition (zerosOf_1 θ N G \ {0}) (zerosOf_1 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AnalyticLocalSection ((N, w, G, H), b) x) (hx0 : x 0 = θ) : projective_valuation_matrix_condition (embedding_subfield (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have trace_bound_of_entry_bounds : trunc N x = field_range_le_of_ratios_generate θ y := by rw [trunc_eq_head_tail, hx0]
  obtain ⟨-, h_loc_22605, ⟨c, h_mem_1800, h_mem_2362⟩, hxb⟩ := hx
  dsimp only at h_loc_22605 h_mem_2362 h_mem_1800
  rw [trace_bound_of_entry_bounds] at h_loc_22605 h_mem_2362
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [aeval_constant_tuple]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have h_loc_24887 : y ∈ zerosOf_1 θ N G := h_loc_22605
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (map_pow_and_aeval_of_map_mul_right θ N c)) ≠ 0 := by
    by_contra eva_108
    push Not at eva_108
    exact h_mem_2362 (by rw [generating_point_specialization]; exact Finset.sum_eq_zero fun a _ => eva_108 a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (zerosOf_1 θ N G \ {0}) (zerosOf_1 θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (map_pow_and_aeval_of_map_mul_right θ N c)) hyp hxb (fun z h_loc_8439 hz => ⟨fun c' hc' => by
      show c'.val (field_range_le_of_ratios_generate θ z) = 0
      rw [generating_point_specialization]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (aeval_homogeneous_component_eq_zero_3 hG hc' h_loc_24887 a), h_loc_8439⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => aeval_homogeneous_component_eq_zero_3 hH h_mem_1800 hz e) he
  have h_loc_2541 : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      embedding_subfield (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, embedding_subfield, h_loc_2541]
  exact h_loc_23519.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem homogeneous_zero_set_computability (h_loc_23519 : projective_valuation_iso_condition) (hPG : adjoin_condition_of_homogeneous_separation) (hDL : ComputablePredicateRules) (h_mem_1944 : ComputableRingExprRules)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N G, c • y ∈ zerosOf_1 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf_1 θ N H, c • y ∈ zerosOf_1 θ N H)
    (hyp : Hyperbolic_1.height_exceptional_set_condition (zerosOf_1 θ N G \ {0}) (zerosOf_1 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AnalyticLocalSection ((N, w, G, H), b) x) : projective_valuation_matrix_condition (embedding_subfield (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := exists_disjoint_reindexing hw (by rw [aeval_constant_tuple]; exact hx.1) (by rw [aeval_constant_tuple]; exact hθ)
  have hx' : AnalyticLocalSection ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (uniform_padic_analytic_section hDL h_mem_1944)) _ x σ.toRingHom hx
  have key := homogeneous_zero_sets_comparison h_loc_23519 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : embedding_subfield (N + 1) (σ.toRingHom ∘ x) = (embedding_subfield (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [embedding_subfield, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact h_loc_23519.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (embedding_subfield (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end w_arith.SearchHeights_1.bombieri_lang_height_of_auxiliary_conditions
