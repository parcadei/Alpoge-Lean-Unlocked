import P.PolynomialExpressionBoundMapOfMonomial_M15281
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open Projectivization (mk)
theorem split {G : GeneratedDegreeBound base_field 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : GeneratedDegreeBound base_field 1, G'.IsHomogeneous d ∧ G = polynomial_expression_bound_map_of_monomials t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial base_field) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [polynomial_expression_bound_map_of_monomials]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [polynomial_expression_bound_map_of_monomials]
theorem projective_line_zero_count (d : ℕ) : ∀ {G : GeneratedDegreeBound base_field 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset scaled_corrections_mem_valuation_subring, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ parameter_pair_condition G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : scaled_corrections_mem_valuation_subring, eval x.rep (polynomial_expression_bound_map_of_monomials t) = 0 ↔ x = mk base_field t t0 := fun x => by rw [graded_frame_matrix_comparison t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk base_field t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (parameter_pair_mul_iff.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (parameter_pair_mul_iff.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : AlgebraicCoordinates_1.DifferentialLieComparison base_field 1 e)
def exists_map_of_cone_preserving (a : scaled_corrections_mem_valuation_subring) : scaled_corrections_mem_valuation_subring := mk base_field _ (Ψ.arithmetic_action_ne_zero a.rep_nonzero)
theorem exists_smul_action_rep (a : scaled_corrections_mem_valuation_subring) : ∃ c : base_field, c ≠ 0 ∧ (exists_map_of_cone_preserving Ψ a).rep = c • Ψ.arithmeticAction_1 a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep base_field _ (Ψ.arithmetic_action_ne_zero a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure BranchedFiberData (g : scaled_corrections_mem_valuation_subring → scaled_corrections_mem_valuation_subring) (e : ℕ) (ValuationPullbackBounds : Finset scaled_corrections_mem_valuation_subring) (ControlledFiberMap : scaled_corrections_mem_valuation_subring → Finset scaled_corrections_mem_valuation_subring) : Prop where
  cr : ValuationPullbackBounds.card ≤ 2 * e
  mem : ∀ a b, a ∈ ControlledFiberMap b ↔ g a = b
  le : ∀ b, (ControlledFiberMap b).card ≤ e
  ne : ∀ b, (ControlledFiberMap b).Nonempty
  eq : ∀ b ∉ ValuationPullbackBounds.image g, (ControlledFiberMap b).card = e
theorem exists_branched_fibers_and_pullback (e0 : 0 < e) : ∃ ValuationPullbackBounds ControlledFiberMap, BranchedFiberData (exists_map_of_cone_preserving Ψ) e ValuationPullbackBounds ControlledFiberMap ∧ ∀ (G : GeneratedDegreeBound base_field 1) d, G.IsHomogeneous d → ∀ a,
    (parameter_pair_condition G (exists_map_of_cone_preserving Ψ a).rep → parameter_pair_condition (bind₁ Ψ.F G) a.rep) ∧ (a ∉ ValuationPullbackBounds → parameter_pair_condition (bind₁ Ψ.F G) a.rep → parameter_pair_condition G (exists_map_of_cone_preserving Ψ a).rep) := by
  obtain ⟨ValuationPullbackBounds, c1, c2, -⟩ := projective_line_zero_count _ (toD Ψ e0).section_derivative_matrix_homogeneous (toD Ψ e0).section_derivative_matrix_ne_zero
  have k : ∀ (G : GeneratedDegreeBound base_field 1) d, G.IsHomogeneous d → ∀ a,
      (parameter_pair_condition G (exists_map_of_cone_preserving Ψ a).rep → parameter_pair_condition (bind₁ Ψ.F G) a.rep) ∧ (a ∉ ValuationPullbackBounds → parameter_pair_condition (bind₁ Ψ.F G) a.rep → parameter_pair_condition G (exists_map_of_cone_preserving Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := exists_smul_action_rep Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.arithmeticAction_1 a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).pderiv_pull G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.eval_bind_eq_eval_action _ _))
    rw [e, parameter_pair_smul_iff h c0]
    simp only [parameter_pair_condition, p, Ψ.eval_bind_eq_eval_action]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose ControlledFiberMap f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using fun b : scaled_corrections_mem_valuation_subring => projective_line_zero_count _ ((linear_generator_homogeneous b.rep).aeval _ Ψ.hom) (Ψ.bind_ne_zero_of_ne_zero e0 fun z =>
    not_parameter_pair_of_ne_zero (u := 0) b.rep_nonzero (by simp [z, parameter_pair_condition]))
  have m : ∀ a b, a ∈ ControlledFiberMap b ↔ exists_map_of_cone_preserving Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (polynomial_expression_bound_map_of_monomials b.rep)) = _ from Ψ.eval_bind_eq_eval_action _ _, graded_frame_matrix_comparison b.rep_nonzero (Ψ.arithmetic_action_ne_zero a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨ValuationPullbackBounds, ControlledFiberMap, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => map_ring_bifiltration_exp_mul_exp b (by omega),
    fun b n => (lie_bracket_matrix_intertwine b fun a x y => not_parameter_pair_of_ne_zero b.rep_nonzero ((k _ _ (linear_generator_homogeneous _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem BranchedFiberData.eventual_branched_fiber_bound {g e ValuationPullbackBounds ControlledFiberMap} (h : BranchedFiberData g e ValuationPullbackBounds ControlledFiberMap) (T : Finset scaled_corrections_mem_valuation_subring) : ∃ T' : Finset scaled_corrections_mem_valuation_subring, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ ValuationPullbackBounds.image g ∧ ControlledFiberMap b ⊆ T) ∪ ValuationPullbackBounds.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ ValuationPullbackBounds.image g ∧ ControlledFiberMap b ⊆ T).biUnion ControlledFiberMap)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end AlgebraicCoordinates_1.admissible_local_sections.U
