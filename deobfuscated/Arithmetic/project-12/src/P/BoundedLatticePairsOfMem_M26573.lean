import P.ExistsIntermediateFieldDescent_M49112
import P.MatrixBoundsOfEntrywiseApprox_M59153

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

section valuation_extension_property_5
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : PolynomialReconstructionConditions l D} {j : A.I}
  (Q : FiniteSetWithZeroAndFinset (A.c j))
local notation "K" => PadicAlgCl p

def valuation_polynomial_data (x : Q.V) : DirectionalValuationSection A j x.1.1 x.1.2 (exists_independent_subfamily_span_eq Q.Z x.1.2) :=
  (small_range_sequence_estimate_2 A j x.2.2.2.1 _ (Q.exists_nearby_representative x) fun _ _ h => by rw [exists_independent_subfamily_span_eq, exists_independent_subfamily_span_eq, local_subgroup_action_eq h]).some
abbrev polynomial_ideal_point_set_condition : Type := Σ x : Q.V, (valuation_polynomial_data Q x).S.Dir
def bounded_lattice_pairs_of_mem (e e' : polynomial_ideal_point_set_condition Q) : Prop := e.2 = (valuation_polynomial_data Q e.1).top ∧ Q.permutation_coefficient_relation e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (valuation_polynomial_data Q e'.1).exi_145 e.1.1.1

theorem bounded_arithmetic_theta_top (x : Q.V) : BoundedArithmeticTheta (A.c j) x.1.1 x.1.2 true ∧
    RelativeDifferentialPointData A j x.1.1 x.1.2 true ((valuation_polynomial_data Q x).S.w (valuation_polynomial_data Q x).top) := by
  have h := ((valuation_polynomial_data Q x).side (valuation_polynomial_data Q x).top).1
  rw [(valuation_polynomial_data Q x).prime_data_eq] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem relative_point_conditions (x : Q.V) (d : (valuation_polynomial_data Q x).S.Dir) (hd : d ≠ (valuation_polynomial_data Q x).top) :
    exists_independent_subfamily_span_eq Q.Z x.1.2 ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) = (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d ∧ BoundedArithmeticTheta (A.c j) ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) x.1.2 false ∧
    RelativeDifferentialPointData A j ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) x.1.2 false ((valuation_polynomial_data Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (valuation_polynomial_data Q x).all d hd
  have e := ((valuation_polynomial_data Q x).descent_some_of_mem _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.exists_nearby_representative x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((valuation_polynomial_data Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem exists_lifted_vertex {e e' : polynomial_ideal_point_set_condition Q} (h : bounded_lattice_pairs_of_mem Q e e') : e'.2 ≠ (valuation_polynomial_data Q e'.1).top ∧ (valuation_polynomial_data Q e'.1).exists_maximal_ideal_of_valuation e'.2 = e.1.1.1 := by
  have := (valuation_polynomial_data Q e'.1).descent_some_of_mem _ h.2.2.1
  rw [Q.independent_projection_fixed e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem valuation_data_zero_of_first_zero (x : Q.V) (h : x.1.1 = 0) :
    (valuation_polynomial_data Q x).exi_145 0 ≠ (valuation_polynomial_data Q x).top ∧ (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation ((valuation_polynomial_data Q x).exi_145 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ permuted_coordinate_valuation_gap 0 x.1.2 := ⟨Q.zero, center_mem_ball x.2.2.2.1.2.1⟩
  have := (valuation_polynomial_data Q x).descent_some_of_mem 0 (by simp [h])
  rwa [exists_independent_subfamily_span_eq, if_pos ⟨0, hm⟩, select_eq_zero_of_mem hm] at this

theorem drop_nonpos_of_zero_direction (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (valuation_polynomial_data Q x).S.Dir) (hd : (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d = 0) :
    BasedComparisonFamily (valuation_polynomial_data Q x).S d ∧ A.drop (j, (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) ((valuation_polynomial_data Q x).S.w d) ≤ 0 := by
  refine ⟨based_comparison_of_relative_point A j hc (h ▸ x.2.2.2.1) _ d (by rw [(valuation_polynomial_data Q x).wei_121, h]) (hd ▸ ((valuation_polynomial_data Q x).side d).1), ?_⟩
  by_cases e : d = (valuation_polynomial_data Q x).top
  · subst e
    rw [(valuation_polynomial_data Q x).prime_data_eq]
    exact (orthogonality_and_drop_le A j (bounded_arithmetic_theta_top Q x).1 (bounded_arithmetic_theta_top Q x).2).2.2.2 rfl
  · exact (orthogonality_and_drop_le A j (relative_point_conditions Q x d e).2.1 (relative_point_conditions Q x d e).2.2).2.2.1 hc hd

theorem exists_adjacent_lift (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', bounded_lattice_pairs_of_mem Q ⟨x, (valuation_polynomial_data Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.exists_field_extension_of_integral _ h
  obtain ⟨y, e, hy⟩ := Q.exists_vertex_near_center x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (valuation_polynomial_data Q y).exi_145 x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem equivariant_addition_criterion (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (int_109 : ∀ a, GeneratedFunctionAlgebra (A.c j) a → (∃ g ∈ base, sum_109 ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, BoundedArithmeticTheta (A.c j) a σ false → RelativeDifferentialPointData A j a σ false w' → BoundedArithmeticTheta (A.c j) a ρ true →
      RelativeDifferentialPointData A j a ρ true w → Q.permutation_coefficient_relation ρ σ → ScaledFiltrationCompatibility (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', BoundedArithmeticTheta (A.c j) a σ false → RelativeDifferentialPointData A j a σ false w' → GeneratedFunctionAlgebra (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.directional_valuation_condition_1 (T' a) (j, a) w') : Nonempty (FinitePadicDifferentialData A base T j) := by
  obtain ⟨matrix_lattice_of_coprime_level, t0, first_factor_relation_of_product, local_condition_of_not_dvd⟩ := Q.top
  obtain ⟨xl, analytic_at_of_local_condition, ln, root_system_element⟩ := Q.low
  have mono : ∀ {a w w'}, ScaledFiltrationCompatibility (T' a) w w' → ScaledFiltrationCompatibility (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have h_loc_13124 : ∀ {a w}, A.directional_valuation_condition_1 (T' a) (j, a) w → A.directional_valuation_condition_1 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have exponent_inclusion : ∀ e e', bounded_lattice_pairs_of_mem Q e e' → (valuation_polynomial_data Q e.1).exists_maximal_ideal_of_valuation e.2 = (valuation_polynomial_data Q e'.1).exists_maximal_ideal_of_valuation e'.2 ∧
      ScaledFiltrationCompatibility (T (j, (valuation_polynomial_data Q e.1).exists_maximal_ideal_of_valuation e.2)) ((valuation_polynomial_data Q e.1).S.w e.2) ((valuation_polynomial_data Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (valuation_polynomial_data Q x).top := h.1
    obtain ⟨h1, h2⟩ := exists_lifted_vertex Q h
    have h3 := (relative_point_conditions Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(valuation_polynomial_data Q x).prime_data_eq]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (bounded_arithmetic_theta_top Q x).1 (bounded_arithmetic_theta_top Q x).2 h.2.1)⟩
  have residue_class_coordinate : ∀ e e', bounded_lattice_pairs_of_mem Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.jacobian_power_relation_specialization _ (by simpa [h0] using h.2.2.1)
  have sum_abs_log_finite_places_le : ∀ a ∈ Q.Z, GeneratedFunctionAlgebra (A.c j) a → ∃ e : polynomial_ideal_point_set_condition Q, (valuation_polynomial_data Q e.1).exists_maximal_ideal_of_valuation e.2 = a ∧
      A.directional_valuation_condition_1 (T' a) (j, a) ((valuation_polynomial_data Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨symmetric_shear_conjugation, h0, -⟩ := Q.exi_138
    obtain ⟨g, hg, hn⟩ := Q.exists_field_extension_of_integral 0 ⟨symmetric_shear_conjugation, h0, by simpa using (Q.inv_product_pos_and_le_inv_mul_pow symmetric_shear_conjugation h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.exists_vertex_near_center ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (valuation_polynomial_data Q x).descent_some_of_mem a hx
    have hm : a ∈ Q.Z ∩ valuation_det_le_of_span a 0 := ⟨ha, center_mem_valuation_set _ _⟩
    have h3 : exists_independent_subfamily_span_eq Q.Z x.1.2 a = a := by
      rw [exists_independent_subfamily_span_eq, Q.exists_multiple_of_eigenvalue_mem ha hn, if_pos ⟨a, hm⟩]
      simpa [valuation_det_le_of_span, sub_eq_zero] using (select_mem ⟨a, hm⟩).2
    have h4 := (relative_point_conditions Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (valuation_polynomial_data Q x).exi_145 a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.inv_product_pos_and_le_inv_mul_pow g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.exists_finite_generators_affine_image
    S := fun x => (valuation_polynomial_data Q x).S
    src := fun e => (j, (valuation_polynomial_data Q e.1).exists_maximal_ideal_of_valuation e.2)
    difference_eq_sum_self_pairings := ?_
    Edge := fun e e' => bounded_lattice_pairs_of_mem Q e e' ∨ bounded_lattice_pairs_of_mem Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨matrix_lattice_of_coprime_level, (valuation_polynomial_data Q matrix_lattice_of_coprime_level).top⟩
      | false => ⟨xl, (valuation_polynomial_data Q xl).exi_145 0⟩
    prime_finset_condition := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (valuation_polynomial_data Q x).top
    mul_eq_map_inv_of_inv_eq := fun x b => if b then (valuation_polynomial_data Q x).top else (valuation_polynomial_data Q x).exi_145 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    prime_set_eq := ?_
    finite_step_measure := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (valuation_polynomial_data Q x).top
    · subst e
      have h := orthogonality_and_drop_le A j (bounded_arithmetic_theta_top Q x).1 (bounded_arithmetic_theta_top Q x).2
      refine ⟨?_, ((valuation_polynomial_data Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(valuation_polynomial_data Q x).prime_data_eq]
      exacts [h.1, h.2.1]
    · have h := orthogonality_and_drop_le A j (relative_point_conditions Q x d e).2.1 (relative_point_conditions Q x d e).2.2
      exact ⟨h.1, ((valuation_polynomial_data Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (exponent_inclusion e e' h).1, (exponent_inclusion e e' h).2⟩
    · exact ⟨Prod.ext rfl (exponent_inclusion e' e h).1.symm, (exponent_inclusion e' e h).1 ▸ scaled_filtration_compatibility_symm (exponent_inclusion e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (valuation_data_zero_of_first_zero Q xl analytic_at_of_local_condition).2
    · exact Prod.ext rfl ((valuation_polynomial_data Q matrix_lattice_of_coprime_level).prime_data_eq.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (relative_point_conditions Q xl _ (valuation_data_zero_of_first_zero Q xl analytic_at_of_local_condition).1).2
      rw [(valuation_data_zero_of_first_zero Q xl analytic_at_of_local_condition).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (germ_to_opposite_point A j hw) ln)
    · have h := bounded_arithmetic_theta_top Q matrix_lattice_of_coprime_level
      exact scaled_filtration_compatibility_symm (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (germ_to_opposite_point A j hw) (t0 ▸ h.1) (t0 ▸ h.2) first_factor_relation_of_product))
  · rintro ⟨x, d⟩
    by_cases e : d = (valuation_polynomial_data Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_adjacent_lift Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := local_condition_of_not_dvd x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := relative_point_conditions Q x d e
    obtain ⟨a1, a2⟩ := (valuation_polynomial_data Q x).all d e
    by_cases eva_108 : (Q.Z ∩ permuted_coordinate_valuation_gap ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (point_property_of_theta_vanishing A j base s2 mul_vec_eq_zero_of_det_ne_zero fun a ha => ?_)))
      have hi := generated_algebra_of_mem_ball x.2.2.2.1 a1 (fun h => eva_108 ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => eva_108 ⟨a, int_109 a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [exists_independent_subfamily_span_eq, if_pos eva_108] at s1
    have hz : (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d ∈ Q.Z := s1 ▸ (select_mem eva_108).1
    have inner : ¬ GeneratedFunctionAlgebra (A.c j) ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : polynomial_ideal_point_set_condition Q) = ⟨xl, (valuation_polynomial_data Q xl).exi_145 0⟩ := by
      intro hi hg
      have exi_122 : (valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.jacobian_power_relation_specialization x (by simpa [exi_122] using a1)
      obtain rfl := root_system_element x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [exi_122] at a2
      exact ⟨fun h => hi ⟨by simp [exi_122], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.rank_preserving_evaluation_bound _ hb
      by_cases hc : ‖A.c j‖ < max ‖(valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d‖ ‖g‖
      · rw [Q.exists_multiple_of_eigenvalue_mem hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.inv_product_pos_and_le_inv_mul_pow g hg).1, (Q.inv_product_pos_and_le_inv_mul_pow g hg).2, hc⟩, s1⟩, (valuation_polynomial_data Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.inv_product_pos_and_le_inv_mul_pow g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : GeneratedFunctionAlgebra (A.c j) ((valuation_polynomial_data Q x).exists_maximal_ideal_of_valuation d)
      · exact Or.inr (Or.inr (Or.inr (h_loc_13124 (hE _ hz _ _ s2 mul_vec_eq_zero_of_det_ne_zero hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_adjacent_lift Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := local_condition_of_not_dvd x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := drop_nonpos_of_zero_direction Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (valuation_polynomial_data Q e.1).prime_data_eq, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, residue_class_coordinate e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := drop_nonpos_of_zero_direction Q hc.1 e.1 (residue_class_coordinate e' e h hc.2) e.2 ((exists_lifted_vertex Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, residue_class_coordinate e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := drop_nonpos_of_zero_direction Q (hb rfl) xl analytic_at_of_local_condition _ (valuation_data_zero_of_first_zero Q xl analytic_at_of_local_condition).2
      rw [(valuation_data_zero_of_first_zero Q xl analytic_at_of_local_condition).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, analytic_at_of_local_condition⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := drop_nonpos_of_zero_direction Q hc matrix_lattice_of_coprime_level t0 _ ((valuation_polynomial_data Q matrix_lattice_of_coprime_level).prime_data_eq.trans t0)
        rw [(valuation_polynomial_data Q matrix_lattice_of_coprime_level).prime_data_eq.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(valuation_polynomial_data Q x).prime_data_eq]
    exact (orthogonality_and_drop_le A j (bounded_arithmetic_theta_top Q x).1 (bounded_arithmetic_theta_top Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := ratio_gt_one_and_order_ne_zero _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := sum_abs_log_finite_places_le a (int_109 a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := sum_abs_log_finite_places_le a (int_109 a hi h) hi
    exact ⟨e, Prod.ext rfl h1, h_loc_13124 h2⟩

theorem nonempty_finite_differential_data (A : PolynomialReconstructionConditions l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (FinitePadicDifferentialData A base T j) := by
  choose R hR hR' using fun a => rho_norm_lt A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have int_109 := (finite_nonzero_compl_coordinate_sums A j base hb).insert 0
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_norm_representatives (A.c j) (A.H j).thin _
    ((int_109.biUnion fun a _ => hR a).union (int_109.image2 (· - ·) int_109))
  have ok : ∀ z ∈ insert 0 {a | GeneratedFunctionAlgebra (A.c j) a ∧ ∃ g ∈ base, sum_109 ((A.H j).u a g) ≠ 0}, GeneratedFunctionAlgebra (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine equivariant_addition_criterion ⟨_, G, int_109, Set.mem_insert _ _, ok, g1, g2, lift_compatibility_of_intertwining, fun z hz z' hz' eva_108 => level_subgroup_of_matrix_and_polynomial _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 eva_108) ((exi_200 z 0 z').trans_lt (max_lt
      (by simpa using valuation_comparison_of_uniformizer (ok z hz)) (by simpa using valuation_comparison_of_uniformizer (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := level_subgroup_of_matrix_and_polynomial r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := level_subgroup_of_matrix_and_polynomial r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end valuation_extension_property_5

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
