import P.PadicComplexValuation_M93450
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra base_field Ω]
theorem iterate_range_intertwining (dom : local_conjugate_weight_compatibility) [IsAlgClosed Ω] {f : ℕ → E291425.DifferentialLieComparison base_field N} {j n : ℕ} {a : Fin N → Ω} (h : AffineRelationSystem f j n a) :
    range a ⊆ is_algebraic_of_mem_adjoin_1 (range (mem_of_iterate_smul_relation f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact mem_closure_iff_is_algebraic.2 (h.valuation_le_aeval_pow.2 ▸ dom N _ Ω a h.valuation_le_aeval_pow.1 l)
theorem coordinate_range_lift_inclusion {ξ η coordinate_values η' : Fin N → Ω} (a : range ξ ⊆ is_algebraic_of_mem_adjoin_1 (range coordinate_values)) (b : range η ⊆ is_algebraic_of_mem_adjoin_1 (range η')) :
    range (Sum.elim ξ η) ⊆ is_algebraic_of_mem_adjoin_1 (range (Sum.elim coordinate_values η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (subspace_divisor_of_le subset_union_left)) (b.trans (subspace_divisor_of_le subset_union_right))
theorem arithmetic_action_ne_base_value (fix : valuation_extension_hypothesis_5) [IsAlgClosed Ω] (F : IntermediateField base_field Ω) {g : E291425.DifferentialLieComparison base_field N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x y') = eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim x y) → arithmeticAction_1 g y' ≠ arithmeticAction_1 g y) (m1 : ∀ l, x l ∈ F)
    (dot_product_singleton_words : ∀ l, arithmeticAction_1 g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap base_field F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[base_field] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars base_field).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (dot_product_singleton_words s)))
    · rw [← quadratic_annihilator_comp_alg_hom φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [arithmeticAction_1, den, ← eval_scaled_correction, aeval_comp_alg_hom, map_div₀]
  exact hu ▸ u.2
theorem coordinate_field_dominance_criterion (deg : height_bound_condition_3) (dom : local_conjugate_weight_compatibility) (fix : valuation_extension_hypothesis_5) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (f f' : ℕ → E291425.DifferentialLieComparison base_field N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → PolynomialGrowthFiltration S T → AffineRelationSystem f j a ξ →
    AffineRelationSystem f' j a η → Top S (Sum.elim (mem_of_iterate_smul_relation f j ξ a) (mem_of_iterate_smul_relation f' j η a)) → N < exi_111 base_field (Sum.elim (mem_of_iterate_smul_relation f j ξ a) (mem_of_iterate_smul_relation f' j η a)) →
    T ^ c < (valuation_le_aeval_pow f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ mem_of_iterate_smul_relation f' j η i ∧
      eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (mem_of_iterate_smul_relation f j ξ i) η') = eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (mem_of_iterate_smul_relation f j ξ i) (mem_of_iterate_smul_relation f' j η i)) ∧
      arithmeticAction_1 (f' (j + i)) η' = arithmeticAction_1 (f' (j + i)) (mem_of_iterate_smul_relation f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have homogeneous_relation_matrix : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin base_field (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have h_loc_24660 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin base_field (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, mem_of_iterate_smul_relation f' j η i l ∈ IntermediateField.adjoin base_field (range ξ ∪ range (mem_of_iterate_smul_relation f' j η (i + 1))) := by
    exact fun i hi l => arithmetic_action_ne_base_value fix _ (H i hi) (arithmetic_action_mem_orbit h_loc_24660 f j i) homogeneous_relation_matrix (IntermediateField.isAlgebraic_adjoin_iff.2
      (mem_closure_iff_is_algebraic.1 (subspace_divisor_of_le subset_union_right (mem_closure_iff_is_algebraic.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin base_field (range ξ ∪ range (mem_of_iterate_smul_relation f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => homogeneous_relation_matrix
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 h_loc_24660)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (mem_of_iterate_smul_relation f j ξ a) η (IntermediateField.adjoin base_field (range ξ)) h d o'.valuation_le_aeval_pow.1 (o'.valuation_le_aeval_pow.2 ▸ t)
    (arithmetic_action_mem_orbit (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => mem_closure_iff_is_algebraic.1 (intertwining_locus_mono (iterate_range_intertwining dom o) (is_closed_adjoint_algebra hx))) ?_ ?_)
  · rw [o'.valuation_le_aeval_pow.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.valuation_le_aeval_pow.2]
    by_contra! k
    refine r.not_ge ((minor_rank_le_of_span (z' := mem_of_iterate_smul_relation f j ξ a) ?_).trans (by simpa using complex_growth_of_finite_family (mem_of_iterate_smul_relation f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (mem_period_sub_iff _) (range_subset_iff.2 fun l => mem_closure_iff_is_algebraic.2 (k l))
def rel (g : E291425.DifferentialLieComparison base_field N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) base_field :=
  rename (Sum.inl ∘ Sum.inr) (is_homogeneous_det_1 g l.succ) * rename Sum.inr (is_homogeneous_det_1 g 0) -
    rename (Sum.inl ∘ Sum.inr) (is_homogeneous_det_1 g 0) * rename Sum.inr (is_homogeneous_det_1 g l.succ)
theorem relations_vanish_iff_actions_eq {g : E291425.DifferentialLieComparison base_field N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ arithmeticAction_1 g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticAction_1 g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, eval_scaled_correction, funext_iff, arithmeticAction_1, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem den_ne_zero_transfer {ι Ω' : Type} [Field Ω'] [Algebra base_field Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : eval_eq_zero_of_mapped_theta_vanishing base_field z' ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z)
    (e : Fin N → ι) {g : E291425.DifferentialLieComparison base_field N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← eval_scaled_correction, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem annihilator_reindex_le {ι κ Ω' : Type} [Field Ω'] [Algebra base_field Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : eval_eq_zero_of_mapped_theta_vanishing base_field z' ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z)
    (e : κ → ι) : eval_eq_zero_of_mapped_theta_vanishing base_field (z' ∘ e) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem range_subset_lift_of_action (dom : local_conjugate_weight_compatibility) [IsAlgClosed Ω] {g : E291425.DifferentialLieComparison base_field N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : arithmeticAction_1 g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticAction_1 g (z ∘ Sum.inr)) : range z ⊆ is_algebraic_of_mem_adjoin_1 (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact mem_period_sub_iff _ ⟨i, rfl⟩
  · exact intertwining_locus_mono (range_subset_iff.2 fun s => is_closed_adjoint_algebra (e ▸ arithmetic_action_mem_orbit (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (mem_closure_iff_is_algebraic.2 (dom N g Ω _ b l))
theorem binary_polynomial_bound (int : valuation_field_condition_14) (dom : local_conjugate_weight_compatibility) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (g : E291425.DifferentialLieComparison base_field N) (Ω : Type)
    [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : BinaryPolynomial_1 N), 2 ≤ T → PolynomialGrowthFiltration S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η') = eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) → arithmeticAction_1 g η' = arithmeticAction_1 g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : BinaryPolynomial_1 N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ arithmeticAction_1 g b = arithmeticAction_1 g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := den_ne_zero_transfer i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra base_field K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (is_homogeneous_det_1 g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, eval_scaled_correction, den]
  have tendsto_inv_pow_at_top_zero := (relations_vanish_iff_actions_eq (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (total_degree_rename_mul_le (specialized_total_degree_le _ _) (specialized_total_degree_le _ _) _ _)
          (total_degree_rename_mul_le (specialized_total_degree_le _ _) (specialized_total_degree_le _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), tendsto_inv_pow_at_top_zero s], fun Ω' _ _ _ z o k =>
      (minor_rank_le_of_span (range_subset_lift_of_action dom (den_ne_zero_transfer k Sum.inr y') ((relations_vanish_iff_actions_eq (den_ne_zero_transfer k (Sum.inl ∘ Sum.inr) y) (den_ne_zero_transfer k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (annihilator_reindex_le k Sum.inl)).trans (minor_rank_le_of_span ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (mem_period_sub_iff _))))⟩
    (range_subset_lift_of_action dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (specialized_total_degree_le g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k pulled_back_operator_condition => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := exists_valuation_ring_lifting_coordinates j
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := add_le_mul_add_div O r P m (by rwa [← e'] at k)
  have unit_equation_ratio_height_le := P.eval_eq_zero_of_mapped_theta_vanishing map_zeta_ratio_inv_action
  have complex_linear_part_basis : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at determinant_product_equations_of_fintype unit_equation_ratio_height_le
  have four_tuple_coordinates := (ev base_field a b (r ∘ η')).symm.trans_ne determinant_product_equations_of_fintype
  have h_loc_6351 := right_ne_zero_of_mul (left_ne_zero_of_mul four_tuple_coordinates)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul four_tuple_coordinates (by rw [k, sub_self]), i ▸ complex_linear_part_basis ▸ P.annihilator_le_of_composition (fun s => m (.inl s)) fun s => map_zeta_ratio_inv_action (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul four_tuple_coordinates), h_loc_6351, (relations_vanish_iff_actions_eq (z := Sum.elim (Sum.elim a b) (r ∘ η')) pulled_back_operator_condition h_loc_6351).1 fun s => unit_equation_ratio_height_le (tendsto_inv_pow_at_top_zero s)⟩

end AlgebraicCoordinates_1.K
