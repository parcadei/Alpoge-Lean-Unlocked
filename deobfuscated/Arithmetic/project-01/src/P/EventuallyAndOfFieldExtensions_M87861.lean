import P.ExistsSquareDecompositionOfQuartic_M72830
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra base_field Ω] {ξ η : Fin N → Ω} {P P' : CanonicalAnticommutationRelations N} {k k' : ℕ} {S : Set (BinaryPolynomial_1 N)}
def FilteredRationalSection (ξ η : Fin N → Ω) (k : ℕ) (P : CanonicalAnticommutationRelations N) : Prop := ∃ q : BinaryPolynomial_1 N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem FilteredRationalSection.mono (h : FilteredRationalSection ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : FilteredRationalSection ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem FilteredRationalSection.eve_100 (h : FilteredRationalSection ξ η k P) (h' : FilteredRationalSection ξ η k' P') : FilteredRationalSection ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem aeval_rename_swap_1 (x y : Fin N → Ω) (q : BinaryPolynomial_1 N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem annihilator_le_of_paired_coordinates {Ω' : Type} [Field Ω'] [Algebra base_field Ω'] {a b : Fin N → Ω'}
    (h : eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)) : eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim η ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim b a) :=
  fun q hq => (aeval_rename_swap_1 a b q).symm.trans (h ((aeval_rename_swap_1 ξ η q).trans hq))
theorem FilteredRationalSection.swap (h : FilteredRationalSection ξ η k P) : FilteredRationalSection η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (aeval_rename_swap_1 _ _ q).trans_ne b,
    fun x y i n => c y x (annihilator_le_of_paired_coordinates i) ((aeval_rename_swap_1 x y q).symm.trans_ne n)⟩
theorem coordinate_pair_predicate_condition.swap (h : coordinate_pair_predicate_condition ξ η k P) : coordinate_pair_predicate_condition η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((aeval_rename_swap_1 _ _ q).trans_ne n)
  ⟨b, a, p, annihilator_le_of_paired_coordinates i, (aeval_rename_swap_1 a b q).symm.trans_ne r⟩
theorem filtered_section_ne_zero {B : scaled_corrections_mem_valuation_subring N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : FilteredRationalSection ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (aeval_rename_swap_1 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ annihilator_reindex_le l Sum.swap)
    rwa [exi_111, Sum.swap_rightInverse.surjective.range_comp z, exi_111, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem partial_derivative_relations (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem commute_or_bounded_common_multiple (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem invariant_form_coordinates.top_of_power_series_evaluation (h : invariant_form_coordinates S N) (i : compatible_level_coordinates ξ) (o : power_series_evaluation_condition S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((compatible_coordinates_iff_minor_rank_ge.1 i).trans (minor_rank_le_of_span ((partial_derivative_relations ξ η).trans (mem_period_sub_iff _))))
theorem invariant_form_coordinates.eq [IsAlgClosed Ω] (h : invariant_form_coordinates S N) (i : compatible_level_coordinates ξ) (j : compatible_level_coordinates η) (o : power_series_evaluation_condition S (Sum.elim ξ η)) :
    is_algebraic_of_mem_adjoin_1 (range η) = is_algebraic_of_mem_adjoin_1 (range ξ) :=
  (intertwining_locus_mono ((commute_or_bounded_common_multiple ξ η).trans (range_subset_lift_of_vanishing i (partial_derivative_relations ξ η) (h Ω ξ η i o)))).antisymm
    (intertwining_locus_mono ((partial_derivative_relations ξ η).trans (range_subset_lift_of_vanishing j (commute_or_bounded_common_multiple ξ η) (h Ω ξ η i o))))
def thi_100 (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem aeval_frame_matrix_mul (z : Fin 4 × Fin N → Ω) (i j) (q : BinaryPolynomial_1 N) :
    aeval z (rename (thi_100 i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, thi_100, Sum.comp_elim]
def binary_relation_polynomials (S : Set (BinaryPolynomial_1 N)) : Set (MvPolynomial (Fin 4 × Fin N) base_field) :=
  rename (thi_100 0 1) '' S ∪ (rename (thi_100 2 1) '' S ∪ rename (thi_100 2 3) '' S)
theorem binary_relation_eval_iff {z : Fin 4 × Fin N → Ω} : power_series_evaluation_condition (binary_relation_polynomials S) z ↔ power_series_evaluation_condition S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    power_series_evaluation_condition S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ power_series_evaluation_condition S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [power_series_evaluation_condition, binary_relation_polynomials, mem_union, or_imp, forall_and, forall_mem_image, aeval_frame_matrix_mul]
theorem polynomial_growth_binary_relations {T : ℕ} (d : PolynomialGrowthFiltration S T) : PolynomialGrowthFiltration (binary_relation_polynomials S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem range_subset_slice_closure [IsAlgClosed Ω] (h : invariant_form_coordinates S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, compatible_level_coordinates (z ∘ Prod.mk s)) (o : power_series_evaluation_condition (binary_relation_polynomials S) z) (t : Fin 4) :
    range z ⊆ is_algebraic_of_mem_adjoin_1 (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := binary_relation_eval_iff.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, is_algebraic_of_mem_adjoin_1 (range (z ∘ Prod.mk s)) = is_algebraic_of_mem_adjoin_1 (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact mem_period_sub_iff _ ⟨l, rfl⟩
theorem top_of_binary_relation_condition (h : invariant_form_coordinates S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, compatible_level_coordinates (z ∘ Prod.mk s)) (o : power_series_evaluation_condition (binary_relation_polynomials S) z) : Top (binary_relation_polynomials S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (minor_rank_le_of_span (range_subset_slice_closure h (fun s => compatible_coordinates_of_reindex l _ (i s)) o' 0)).trans ((complex_growth_of_finite_family _).trans
    ((by simpa using compatible_coordinates_iff_minor_rank_ge.1 (i 0) : _ ≤ exi_111 base_field (z ∘ Prod.mk 0)).trans
      (minor_rank_le_of_span ((range_comp_subset_range _ _).trans (mem_period_sub_iff _)))))⟩
def four_tuple_coordinates (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem compatible_four_tuple_coordinates {x y x' y' : Fin N → Ω} (a : compatible_level_coordinates x) (b : compatible_level_coordinates y) (c : compatible_level_coordinates x') (d : compatible_level_coordinates y') (s) : compatible_level_coordinates (four_tuple_coordinates x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem algebraic_rank_le_of_generators {ι : Type} {z : ι → Ω} (h : compatible_level_coordinates z) (a : ι → base_field) : eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem ne_zero_of_eval_ne_zero_2 {ι : Type} {z : ι → Ω} {q : MvPolynomial ι base_field} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem exists_uniform_polynomial_constant (int : valuation_field_condition_14) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → base_field) → Prop) (P₁ P₂ P₃ : CanonicalAnticommutationRelations N), 2 ≤ T → PolynomialGrowthFiltration S T → K + K + K + k ≤ T → invariant_form_coordinates S N →
    compatible_level_coordinates x → compatible_level_coordinates y → compatible_level_coordinates x' → compatible_level_coordinates y' → power_series_evaluation_condition S (Sum.elim x y) → power_series_evaluation_condition S (Sum.elim x' y) → power_series_evaluation_condition S (Sum.elim x' y') → FilteredRationalSection x y K P₁ →
    FilteredRationalSection x' y K P₂ → FilteredRationalSection x' y' K P₃ → (∀ ρ : scaled_corrections_mem_valuation_subring N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      coordinate_pair_predicate_condition x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l wed_100 ist_101 ite_101 ite_102 fou_104 def_101 ist_100 matrix_criterion_of_valuation_reduction ⟨q₁, a1, evr_100, c1⟩ ⟨q₂, a2, blm_100, c2⟩
      ⟨q₃, a3, def_100, curve_point_vanishing_of_fiber_hypotheses⟩ gen q le_one_sub_inv_mul par_102 => by
  have o : power_series_evaluation_condition (binary_relation_polynomials S) (four_tuple_coordinates x y x' y') := binary_relation_eval_iff.2 ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩
  have i := compatible_four_tuple_coordinates ist_101 ite_101 ite_102 fou_104
  have total_degree_aeval_le_sq := fun s t (q : BinaryPolynomial_1 N) => totalDegree_rename_le (thi_100 s t) q
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (thi_100 0 1) q₁ * rename (thi_100 2 1) q₂ * rename (thi_100 2 3) q₃ * rename (thi_100 0 3) q) h (polynomial_growth_binary_relations d) (top_of_binary_relation_condition wed_100 i o) (range_subset_slice_closure wed_100 i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((total_degree_aeval_le_sq _ _ _).trans a1) ((total_degree_aeval_le_sq _ _ _).trans a2))) ((total_degree_aeval_le_sq _ _ _).trans a3))) ((total_degree_aeval_le_sq _ _ _).trans le_one_sub_inv_mul))).trans l)
    (by simp only [map_mul, aeval_frame_matrix_mul]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero evr_100 blm_100) def_100) par_102)
  obtain ⟨a, ha, n⟩ := gen ρ (ne_zero_of_eval_ne_zero_2 r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := exists_valuation_ring_lifting_coordinates (algebraic_rank_le_of_generators ist_101 a)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := add_le_mul_add_div O r P m n
  change aeval _ _ ≠ 0 at determinant_product_equations_of_fintype
  simp only [map_mul, aeval_frame_matrix_mul, mul_ne_zero_iff] at determinant_product_equations_of_fintype
  have j := fun s t => P.annihilator_le_of_composition (ξ := four_tuple_coordinates x y x' y' ∘ Prod.mk s) (η := four_tuple_coordinates x y x' y' ∘ Prod.mk t) (fun _ => map_zeta_ratio_inv_action _) fun _ => map_zeta_ratio_inv_action _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) determinant_product_equations_of_fintype.1.1.1, c2 _ _ (j 2 1) determinant_product_equations_of_fintype.1.1.2, curve_point_vanishing_of_fiber_hypotheses _ _ (j 2 3) determinant_product_equations_of_fintype.1.2⟩, j 0 3, determinant_product_equations_of_fintype.2⟩
theorem auxiliary_height_growth_comparison (analytic_bound_of_arithmetic_data : number_field_absolute_value_condition_17) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial_1 N)) (f f' : ℕ → E291425.DifferentialLieComparison base_field N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω), HeightGrowthBounds f L W U → HeightGrowthBounds f' L W U → (valuation_le_aeval_pow f' 0 i).d = (valuation_le_aeval_pow f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → PolynomialGrowthFiltration S (W ^ ρ) → Top S (Sum.elim ξ η) → compatible_level_coordinates ξ → range η ⊆ is_algebraic_of_mem_adjoin_1 (range ξ) →
    coordinate_pair_predicate_condition ξ η (W ^ (2 * i * c)) (fun a b => AffineRelationSystem f 0 i a ∧ AffineRelationSystem f' 0 i b ∧ computable_triple_fst (mem_of_iterate_smul_relation f 0 a i) ≤ U ∧ ∀ l, ad_action_eq_commutator (mem_of_iterate_smul_relation f' 0 b i l) ≤ h₀) →
      FilteredRationalSection ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => AffineRelationSystem f 0 i a ∧ AffineRelationSystem f' 0 i b ∧
        ∀ l, ad_action_eq_commutator (mem_of_iterate_smul_relation f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + computable_triple_fst (mem_of_iterate_smul_relation f 0 a i)) :=
  (analytic_bound_of_arithmetic_data N).imp fun c analytic_bound_of_arithmetic_data S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := transform_pow h (s.degree_between_power_bounds l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.projective_chart_valuation_estimate fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((filtered_section_ne_zero (affine_relations_iff_aeval_ne_zero.1 o) (s.total_degree_scaled_product_le l')).swap.eve_100 (filtered_section_ne_zero (affine_relations_iff_aeval_ne_zero.1 o') (s'.total_degree_scaled_product_le l'))).eve_100
    (analytic_bound_of_arithmetic_data S _ _ Ω ξ η (W ^ ρ) U h₀ (two_le_pow_of_pos h r1) ((transform_pow h le_rfl r2).trans (s.degree_between_power_bounds l').1) e s.one h0 d t i'
      (fun l => mem_closure_iff_is_algebraic.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.coordinate_field_condition_matrix l' p.1, s'.coordinate_field_condition_matrix l' p.2.1, by
        rw [p.1.valuation_le_aeval_pow.2, p.2.1.valuation_le_aeval_pow.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (matrix_pow_prod_add_single h (matrix_pow_prod_add_single h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := affine_relations_iff_aeval_ne_zero.2 p
  have p' := affine_relations_iff_aeval_ne_zero.2 p'
  have := q (s.coordinate_field_condition_matrix l' p) (s'.coordinate_field_condition_matrix l' p')
  rw [p.valuation_le_aeval_pow.2, p'.valuation_le_aeval_pow.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def GradedDomain (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem GradedDomain.up {n : ℕ} : ∀ {a b}, GradedDomain T n a b → GradedDomain T (n + 1) a b ∧ ∀ c, T b c → GradedDomain T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem exists_ball_differentiable_scaled_chart {a : α} {n : ℕ} (h : {c | GradedDomain T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → GradedDomain T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | GradedDomain T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, GradedDomain T (m + 1) a c ∧ ¬ GradedDomain T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (GradedDomain.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end AlgebraicCoordinates_1.K
