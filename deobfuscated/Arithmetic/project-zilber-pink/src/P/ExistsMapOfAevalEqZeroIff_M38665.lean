import P.PrimeTransformCondition_M19091
import P.BlockMatrixCommutatorEq_M17472
import P.ExistsMapOfAevalEqZeroIff_M61270

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticLinearRelations.IntegerMatrix
open finite_scale_index Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT finite_scale_index.indexed_polynomial_row.R
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) (lin : prime_finset_condition_6.intermediate_field_elimination_condition_1 F)
include g lin

theorem valuation_bound_of_derivation_stability {σ : Type} [Fintype σ] {n R : ℕ} (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) (l : n ≤ R) {M : Matrix σ (Fin n) ℚ} (a : prime_finset_condition_6.WeightedIrreducibilityBounds R M)
    {W : RootCorootAxioms n} (w : prime_finset_condition_6.InvariantLieSubalgebra R W) (i : ∀ x ∈ W, M *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix (Fin n) σ ℚ, prime_finset_condition_6.WeightedIrreducibilityBounds (F (F R)) B ∧ ∀ x ∈ W, B *ᵥ M *ᵥ x = x := by
  classical
  obtain ⟨f, hf⟩ := (M.mulVecLin.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x u => Subtype.ext (i x x.2 u))
  have k : ∀ (y : σ → ℚ) (x : complex_coordinate_condition n ℚ) (r : ℚ), ((fun p => ((M *ᵥ x) p : ℂ)) ⬝ᵥ fun p => (y p : ℂ)) = r ↔ y ⬝ᵥ M *ᵥ x = r := fun y x r => by
    rw [dotProduct_comm y]
    simp only [dotProduct]
    norm_cast
  choose y e s using fun j => (lin (F R) σ {x // x ∈ W ∧ prime_finset_condition_6.valuation_tuple_equivalent R x} (of fun x p => ((M *ᵥ x.1) p : ℂ)) (fun x => (x.1 j : ℂ)) ⊥ (prime_finset_condition_6.definable_vector_combination g b)
    (c.trans (prime_finset_condition_6.diagonal_exponent_le_add_one g R)) (fun x p => prime_finset_condition_6.dependent_map (Rat.castHom ℂ) (prime_finset_condition_6.valuation_tuple_equivalent_mul_vec g b ((Fintype.card_fin n).trans_le l) a x.2.2 p))
    fun x => prime_finset_condition_6.dependent_map (Rat.castHom ℂ) (x.2.2.mono (prime_finset_condition_6.diagonal_exponent_le_add_one g R) j)).2 (LinearMap.toMatrix' (W.subtype.comp f) j) (funext fun x =>
      (k _ _ _).2 (congrFun ((LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x.1, x.2.1⟩))) j))
  exact ⟨of y, s, fun x m => LinearMap.eqOn_span (f := (of y).mulVecLin.comp M.mulVecLin) (g := .id)
    (fun x u => funext fun j => (k _ _ _).1 (congrFun (e j) ⟨x, u⟩)) (w m)⟩

theorem exists_map_of_aeval_eq_zero_iff (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : finite_scale_index.F.lie_normalizer_reduction_2) (sp : tagged_matrix_inverse_separation_condition) (on : Sym_100.local_automorphism_compatibility_criterion) (dec : prime_finset_condition_6.bounded_projection_section_decomposition F) (matrix_subspace_decomposition : prime_finset_condition_6.exists_bounded_embedding_with_ideal_bounds F) (is_semisimple_ad_of_commuting : prime_finset_condition_6.rel_101 F) :
    prime_matrix_hypothesis (mem_succ_of_bounded_iteration F) := fun D R s => by
  classical
  obtain ⟨m, exi_136, H, π, _, d1, -, d2⟩ := dec D R s
  let p := fun j => ∃ g m, Nonempty (Sym_100.SeparatingFormFamily (H j).L (H j).y₀ g m)
  choose E ι _ _ e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff using fun j : {j // ¬ p j} => matrix_subspace_decomposition (H j) _ (d1 j).1 (d1 j).2.1 j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  have hm := fun j => (d1 j).2.2.2.2.1
  have c : Fintype.card {j // ¬ p j} ≤ R := (Fintype.card_subtype_le _).trans ((Fintype.card_fin m).trans_le (exi_136.trans s.2.1.1))
  have a : ∀ j, prime_finset_condition_6.WeightedIrreducibilityBounds (F^[3] R) (ι j * π j) := fun j => prime_finset_condition_6.weighted_bounds_mul g (prime_finset_condition_6.contains_special_linear_iterate g s.1 2) ((Fintype.card_fin _).trans_le
    ((d1 j).1.2.1.1.trans (prime_finset_condition_6.up g R 1 2))) (finite_prime_condition_of_max_valuation_diff j) (prime_finset_condition_6.WeightedIrreducibilityBounds.mono (prime_finset_condition_6.up g R 1 2) (d1 j).2.2.1)
  obtain ⟨B, evr_100, blm_100⟩ := valuation_bound_of_derivation_stability g lin (σ := Σ j, Fin (E j).n) (prime_finset_condition_6.contains_special_linear_iterate g s.1 3) (Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _
    (F^[2] R) fun j _ => (Fintype.card_fin _).trans_le ((e1 j).2.2.elim fun _ h => h.1.1.2.1.1)).trans ((AckermannBounds_1.mat_101 (c.trans (prime_finset_condition_6.up g R 0 2))
      le_rfl).trans (prime_finset_condition_6.graded_fraction_bound_2 g (prime_finset_condition_6.contains_special_linear_iterate g s.1 2) (k := 1))))) (s.2.1.1.trans (prime_finset_condition_6.up g R 0 3)) (M := of fun q => (ι q.1 * π q.1) q.2) (fun q => a q.1 q.2)
    (W := V ⊓ ⨅ j : {j // p j}, LinearMap.ker (π j).mulVecLin) (prime_finset_condition_6.InvariantLieSubalgebra.mono (prime_finset_condition_6.up g R 1 3) ((is_semisimple_ad_of_commuting D R _ ⊥ ⟨s.1, s.2.1⟩).2.1 fun x y u => ⟨by
      obtain ⟨v, h, w, k, rfl⟩ := Submodule.mem_sup.1 (v1.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap w, mem_matrix_centralizer_iff.1 k y u.1, neg_zero, add_zero]
      exact (v3 _ (mem_connectedComponentIn D.mem)).1.1.2.1 v h y u.1, (Submodule.mem_iInf _).2 fun j => show π j *ᵥ _ = 0 by
        rw [mulVec_mulVec, (hm j).1, ← mulVec_mulVec, show π j *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 j, mulVec_zero]⟩))
    fun a h u => v1.disjoint.le_bot ⟨h.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 h.2 ⟨j, c⟩) fun c =>
      (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
        ((finrank_fin_fun ℚ).trans (spe_100 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a (ι ⟨j, c⟩) (π j)).trans
          (funext fun i => congrFun u ⟨⟨j, c⟩, i⟩)))⟩
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => of fun i l => B i ⟨j, l⟩, c.trans (prime_finset_condition_6.up g R 0 99), fun j =>
    ⟨homogenize_mul_2 (hm j) ⟨(spe_100 j).2.2.1, (spe_100 j).2.2.2.1⟩, (e2 j).mono (prime_finset_condition_6.up g R 2 99), (a j).mono (prime_finset_condition_6.up g R 3 99), fun i l => evr_100.mono (prime_finset_condition_6.up g R 5 99) i ⟨j, l⟩, _,
      (e1 j).mono (prime_finset_condition_6.up g R 2 99), fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex exi_136 a u => Eq.trans (funext fun i =>
        (Finset.sum_apply _ _ _).trans (Fintype.sum_sigma fun q : Σ j, Fin (E j).n => B i q * ((ι q.1 * π q.1) *ᵥ a) q.2).symm)
      (blm_100 a ⟨(v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j => (eval_zero_or_eventually_ne_zero count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp (hm j) exi_136).resolve_left (fun i => ?_) a u⟩)⟩
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := frame_comparison_mul_vec (U := U) (hm j) ex.1.1.1
  exact (embedded_point_iff_unique_periodic_preimage.1 ex).2.2 U le_rfl exi_136.1.2 ex.1 (w.base_point_free_of_frame_comparison (U' := ⊤) i (fun _ _ => trivial) (base_point_free_of_quotient_relation on c w.1))

end PolynomialMethods.ArithmeticLinearRelations.IntegerMatrix
