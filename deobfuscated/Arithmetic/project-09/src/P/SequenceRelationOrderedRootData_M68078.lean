import P.PairedCoordinateIndices_M10208

noncomputable section

namespace w_arith.SearchHeights_1

open V.SchemeSetting_1

namespace ramification_condition_3

theorem sequence_relation_ordered_root_data (cl : ComputablePredicateClosure) (dl : ComputablePredicateRules) (tendsto_coeff_sum_smul : ComputableRingExprRules) :
    sequence_relation_property fun (a : (ℕ × List ℕ) × List Sea_100) η => OrderedRootData a.1.1 a.1.2 a.2 η := by
  have h_mem_894 : Primrec fun p : ((ℕ × List ℕ) × List Sea_100) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List Sea_100) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd h_mem_894) (Primrec.list_length.comp h_mem_894)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List Sea_100) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := sequence_relation_search_approximation cl tendsto_coeff_sum_smul hQ (tendsto_coeff_sum_smul.var Computable.snd) (ring_expr_computable_substitution tendsto_coeff_sum_smul h_mem_894)
  exact sequence_relation_congr (tendsto_coeff_sum_smul.below (tendsto_coeff_sum_smul.or (sequence_relation_of_primrec dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem sequence_relation_normalized_gap_basis (cl : ComputablePredicateClosure) (dl : ComputablePredicateRules) (tendsto_coeff_sum_smul : ComputableRingExprRules) :
    sequence_relation_property fun (a : PairedCoordinateIndices) η => a.2.theta_value_entry_nonvanishing a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : PairedCoordinateIndices => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : sequence_relation_property fun (a : PairedCoordinateIndices) x => a.2.1.val (exists_independent_subfamily_span_eq a.1.2 x) ≠ 0 :=
    sequence_relation_congr (tendsto_coeff_sum_smul.not (tendsto_coeff_sum_smul.eq (ring_expr_paired_coordinate tendsto_coeff_sum_smul) (tendsto_coeff_sum_smul.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : sequence_relation_property fun (a : PairedCoordinateIndices) x => a.2.exists_geometric_bound_of_generators a.1.1 a.1.2 x 0 = 1 :=
    sequence_relation_congr (tendsto_coeff_sum_smul.eq (ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (Primrec.id.pair (Primrec.const 0)))
      (tendsto_coeff_sum_smul.int (Computable.const 1))) fun _ _ => by simp
  have curve_point_vanishing_of_fiber_hypotheses : sequence_relation_property fun (a : PairedCoordinateIndices) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    sequence_relation_of_primrec dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have integer_ring_criterion_of_saturation : sequence_relation_property fun (a : PairedCoordinateIndices) x => ∀ j < a.2.2.1.length, a.2.exists_geometric_bound_of_generators a.1.1 a.1.2 x j ≠ 0 ∧
      is_search_approximation (a.2.2.2.1.getD j []) (a.2.exists_geometric_bound_of_generators a.1.1 a.1.2 x j) (exists_independent_subfamily_span_eq a.1.2 x) := by
    have r1 : sequence_relation_property fun (p : PairedCoordinateIndices × ℕ) x => p.1.2.exists_geometric_bound_of_generators p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      sequence_relation_congr (tendsto_coeff_sum_smul.not (tendsto_coeff_sum_smul.eq (computable_paired_coordinates tendsto_coeff_sum_smul) (tendsto_coeff_sum_smul.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : PairedCoordinateIndices × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : sequence_relation_property fun (p : PairedCoordinateIndices × ℕ) x =>
        is_search_approximation (p.1.2.2.2.1.getD p.2 []) (p.1.2.exists_geometric_bound_of_generators p.1.1.1 p.1.1.2 x p.2) (exists_independent_subfamily_span_eq p.1.1.2 x) :=
      sequence_relation_search_approximation cl tendsto_coeff_sum_smul hQ (computable_paired_coordinates tendsto_coeff_sum_smul)
        (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_indexed_evaluation tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (tendsto_coeff_sum_smul.below (tendsto_coeff_sum_smul.and r1 r2) hlen.to_comp).1
  have curve_point_bound_of_auxiliary_bounds : sequence_relation_property fun (a : PairedCoordinateIndices) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.exists_geometric_bound_of_generators a.1.1 a.1.2 x j := by
    have s : sequence_relation_property fun (q : (PairedCoordinateIndices × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.exists_geometric_bound_of_generators q.1.1.1.1 q.1.1.1.2 x q.2 :=
      tendsto_coeff_sum_smul.eq (tendsto_coeff_sum_smul.var (Primrec.snd.comp Primrec.fst).to_comp)
        (ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : sequence_relation_property fun (p : PairedCoordinateIndices × ℕ) x => x p.2 = 0 :=
      sequence_relation_congr (tendsto_coeff_sum_smul.eq (tendsto_coeff_sum_smul.var Computable.snd) (tendsto_coeff_sum_smul.int (Computable.const 0))) fun _ _ => by simp
    exact (tendsto_coeff_sum_smul.below (tendsto_coeff_sum_smul.or z (tendsto_coeff_sum_smul.below s (hlen.comp Primrec.fst).to_comp).2) primrec_paired_first.to_comp).1
  have valuation_extension_of_approximation : sequence_relation_property fun (a : PairedCoordinateIndices) x => ∀ l < a.1.2.length, is_search_approximation (a.2.2.2.2.2.2.1.getD l [])
      (exists_independent_subfamily_span_eq a.1.2 x l) (exists_independent_subfamily_span_eq (List.range a.1.2.length) fun i =>
        a.2.gram_form_eq_quadratic_of_sum a.1.1 a.1.2 x (i + 1) / a.2.gram_form_eq_quadratic_of_sum a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : PairedCoordinateIndices × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : RingExpr fun (q : (PairedCoordinateIndices × ℕ) × ℕ) x =>
        q.1.1.2.gram_form_eq_quadratic_of_sum q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.gram_form_eq_quadratic_of_sum q.1.1.1.1 q.1.1.1.2 x 0 :=
      tendsto_coeff_sum_smul.div (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_gram_form tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_gram_form tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := tendsto_coeff_sum_smul.pick (T := fun p : PairedCoordinateIndices × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (primrec_fst_snd.comp Primrec.fst))).to_comp hψ
    exact (tendsto_coeff_sum_smul.below (sequence_relation_search_approximation cl tendsto_coeff_sum_smul hQ (ring_expr_indexed_evaluation tendsto_coeff_sum_smul) hpk)
      (Primrec.list_length.comp primrec_fst_snd).to_comp).1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Primrec fun ν : (PairedCoordinateIndices × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (PairedCoordinateIndices × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp parabolic_lie_automorphism_exp_of_nilpotent_ad (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : RingExpr fun (ν : (PairedCoordinateIndices × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    eval_congr_of_eq_on_vars (ring_expr_nat_cast tendsto_coeff_sum_smul (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((PairedCoordinateIndices × ℕ) × ℕ) × (Sea_100 × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((PairedCoordinateIndices × ℕ) × ℕ) × (Sea_100 × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have com_102 := tendsto_coeff_sum_smul.val (Primrec.fst.comp (Primrec.snd (α := (PairedCoordinateIndices × ℕ) × ℕ) (β := Sea_100 × List (List ℕ)))).to_comp
    (tendsto_coeff_sum_smul.div (ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (ha.pair Primrec.snd)) (ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (ha.pair hb)))
  have hrange : Primrec fun w : ((PairedCoordinateIndices × ℕ) × ℕ) × (Sea_100 × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have height_bound_prod := tendsto_coeff_sum_smul.prod (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_derivation_coefficient_det cl tendsto_coeff_sum_smul) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := tendsto_coeff_sum_smul.sum (tendsto_coeff_sum_smul.mul com_102 height_bound_prod) (Primrec.snd.comp he).to_comp
  have polynomial_reduction_of_finite_count := (tendsto_coeff_sum_smul.below (tendsto_coeff_sum_smul.below (tendsto_coeff_sum_smul.eq (tendsto_coeff_sum_smul.mul hL (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_gram_form tendsto_coeff_sum_smul) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp primrec_fst_snd)).to_comp).1
  exact sequence_relation_congr (tendsto_coeff_sum_smul.and c1 (tendsto_coeff_sum_smul.and c2 (tendsto_coeff_sum_smul.and curve_point_vanishing_of_fiber_hypotheses (tendsto_coeff_sum_smul.and integer_ring_criterion_of_saturation (tendsto_coeff_sum_smul.and curve_point_bound_of_auxiliary_bounds (tendsto_coeff_sum_smul.and valuation_extension_of_approximation polynomial_reduction_of_finite_count))))))
    fun _ _ => Iff.rfl

end ramification_condition_3

theorem ramification_condition_holds : ramification_condition_3 := fun cl dl tendsto_coeff_sum_smul =>
  ⟨ramification_condition_3.sequence_relation_normalized_gap_basis cl dl tendsto_coeff_sum_smul, ramification_condition_3.sequence_relation_ordered_root_data cl dl tendsto_coeff_sum_smul⟩

end w_arith.SearchHeights_1
