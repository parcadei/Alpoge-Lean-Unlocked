import P.ComputableRelationCongr_M98992

noncomputable section

namespace w_arith.SearchHeights_1.ramification_condition_3

open V.SchemeSetting_1

abbrev PairedCoordinateIndices : Type := (ℕ × List ℕ) × The_100

theorem primrec_paired_first : Primrec fun a : PairedCoordinateIndices => a.1.1 := Primrec.fst.comp Primrec.fst

theorem primrec_fst_snd : Primrec fun a : PairedCoordinateIndices => a.1.2 := Primrec.snd.comp Primrec.fst

theorem ring_expr_indexed_evaluation (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (p : PairedCoordinateIndices × ℕ) x => exists_independent_subfamily_span_eq p.1.1.2 x p.2 :=
  ring_expr_computable_substitution tendsto_coeff_sum_smul primrec_fst_snd

theorem ring_expr_paired_coordinate (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (a : PairedCoordinateIndices) x => a.2.1.val (exists_independent_subfamily_span_eq a.1.2 x) :=
  tendsto_coeff_sum_smul.val (Primrec.fst.comp Primrec.snd).to_comp (ring_expr_indexed_evaluation tendsto_coeff_sum_smul)

theorem computable_paired_coordinates (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (p : PairedCoordinateIndices × ℕ) x => p.1.2.exists_geometric_bound_of_generators p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : RingExpr fun (p : PairedCoordinateIndices × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (exists_independent_subfamily_span_eq p.1.1.2 x) :=
    eval_congr_of_eq_on_vars (tendsto_coeff_sum_smul.div (tendsto_coeff_sum_smul.int (Computable.const 1)) (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_paired_coordinate tendsto_coeff_sum_smul) Primrec.fst)) fun _ _ => by simp
  have h2 : RingExpr fun (p : (PairedCoordinateIndices × ℕ) × ℕ) x => exists_independent_subfamily_span_eq (List.range p.1.1.1.1) x p.2 :=
    ring_expr_computable_substitution tendsto_coeff_sum_smul (Primrec.list_range.comp (primrec_paired_first.comp Primrec.fst))
  have hc : Primrec fun p : PairedCoordinateIndices × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact eval_congr_of_eq_on_vars (tendsto_coeff_sum_smul.val hc.to_comp (tendsto_coeff_sum_smul.cons h1 h2)) fun _ _ => rfl

theorem ring_expr_fiber_sum (cl : ComputablePredicateClosure) (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (p : PairedCoordinateIndices × ℕ × ℕ) x => p.1.2.finsum_over_fiber_eq_base_add_ite p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have wed_100 : RingExpr fun (q : (PairedCoordinateIndices × ℕ × ℕ) × ℕ) x =>
      bound_of_adjoint_spectral_condition (q.1.1.2.exists_geometric_bound_of_generators q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => exists_independent_subfamily_span_eq q.1.1.1.2 x i) q.2 :=
    tendsto_coeff_sum_smul.cons (ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_indexed_evaluation tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : PairedCoordinateIndices × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact eval_congr_of_eq_on_vars (tendsto_coeff_sum_smul.sub (tendsto_coeff_sum_smul.int (Computable.const 0)) (tendsto_coeff_sum_smul.div (tendsto_coeff_sum_smul.val d1 wed_100) (tendsto_coeff_sum_smul.val d0 wed_100)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem ring_expr_gram_form (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (p : PairedCoordinateIndices × ℕ) x => p.1.2.gram_form_eq_quadratic_of_sum p.1.1.1 p.1.1.2 x p.2 := by
  have hj : RingExpr fun (q : (PairedCoordinateIndices × ℕ) × ℕ) x => q.1.1.2.exists_geometric_bound_of_generators q.1.1.1.1 q.1.1.1.2 x q.2 :=
    ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : PairedCoordinateIndices × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact eval_congr_of_eq_on_vars (tendsto_coeff_sum_smul.div (tendsto_coeff_sum_smul.val (Primrec.fst.comp hf).to_comp hj) (tendsto_coeff_sum_smul.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem ring_expr_derivation_coefficient_det (cl : ComputablePredicateClosure) (tendsto_coeff_sum_smul : ComputableRingExprRules) : RingExpr fun (p : PairedCoordinateIndices × ℕ × List ℕ) x => p.1.2.row_100 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (PairedCoordinateIndices × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (PairedCoordinateIndices × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (PairedCoordinateIndices × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (PairedCoordinateIndices × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have h_loc_6023 := ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_fiber_sum cl tendsto_coeff_sum_smul) (ha.pair (hl.pair hI))
  have bilinear_mem_shifted_stage := ring_expr_comp_primrec tendsto_coeff_sum_smul (ring_expr_fiber_sum cl tendsto_coeff_sum_smul) (ha.pair (hl.pair hb))
  have pre_100 := ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (ha.pair hI)
  have coordinate_transform := ring_expr_comp_primrec tendsto_coeff_sum_smul (computable_paired_coordinates tendsto_coeff_sum_smul) (ha.pair hb)
  have h_loc_576 := tendsto_coeff_sum_smul.div (tendsto_coeff_sum_smul.sub (tendsto_coeff_sum_smul.mul h_loc_6023 coordinate_transform) (tendsto_coeff_sum_smul.mul pre_100 bilinear_mem_shifted_stage)) (tendsto_coeff_sum_smul.pow coordinate_transform (Computable.const 2))
  exact eval_congr_of_eq_on_vars (tendsto_coeff_sum_smul.det (Primrec.list_length.comp (primrec_fst_snd.comp Primrec.fst)).to_comp h_loc_576) fun _ _ => rfl

end w_arith.SearchHeights_1.ramification_condition_3
