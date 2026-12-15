import P.ExistsUniformAuxiliaryParameters_M45741
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra base_field Ω] {E : IntermediateField ℚ base_field}
def ThetaLevelHypotheses (E : IntermediateField ℚ base_field) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap base_field Ω c) = algebraMap base_field Ω c
theorem maximal_valuation_difference.algebraic_adjoin_of_dimension_gap {P : CanonicalAnticommutationRelations N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : ThetaLevelHypotheses E g)
    (h : maximal_valuation_difference P k ξ η) : maximal_valuation_difference P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : base_field →+* base_field, ∀ c, algebraMap base_field Ω (g₀ c) = g.symm (algebraMap base_field Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap base_field Ω).injective
    haveI : IsScalarTower ℚ base_field Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal base_field, g'.restrictNormal_commutes base_field⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι base_field), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, compatible_level_coordinates x → compatible_level_coordinates (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap base_field Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem mem_adjoin_of_fixed (fix : valuation_extension_hypothesis_5) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin base_field (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, ThetaLevelHypotheses E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin base_field (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap base_field (IntermediateField.adjoin base_field (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap base_field _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem finite_place_sum_of_total_degree_le [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι base_field} {D : ℕ} (h : p.totalDegree ≤ D) :
    finite_place_sum base_field z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (sup_coordinate_valuation O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem exists_scaled_comparison_maps (int : intermediate_field_valuation_bound_6) (fix : valuation_extension_hypothesis_5) (van_200 : scalar_extension_hypothesis) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (E : IntermediateField ℚ base_field)
    (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (ξ h_loc_230 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    PolynomialGrowthFiltration S T → invariant_form_coordinates S N → compatible_level_coordinates ξ → h_loc_230 ∈ C → C.card ≤ T → (∀ η ∈ C, compatible_level_coordinates η ∧ power_series_evaluation_condition S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, ThetaLevelHypotheses E g → g ∘ h_loc_230 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : scaled_corrections_mem_valuation_subring N, LocalAutomorphismCompatibility E A ∧ LocalAutomorphismCompatibility E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ h_loc_230 C l h d wed_100 i m cd hC st => ?_⟩
  obtain ⟨i0, zero_dependent_over_transport⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, ThetaLevelHypotheses E g → g ∘ h_loc_230 ∈ C → g (∑ η ∈ C, (h_loc_230 l - η l)) = ∑ η ∈ C, (g (h_loc_230 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, ThetaLevelHypotheses E g → g ∘ h_loc_230 = h_loc_230 → g (∑ η ∈ C, (h_loc_230 l - η l)) = ∑ η ∈ C, (h_loc_230 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (h_loc_230 l) = h_loc_230 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : scaled_corrections_mem_valuation_subring N, r.totalDegree ≤ T ^ c ∧ aeval h_loc_230 r ≠ 0 ∧ finite_place_sum base_field h_loc_230 (T ^ c) (aeval h_loc_230 r * (h_loc_230 l - η l)) := by
    intro η hη
    have o : power_series_evaluation_condition (binary_relation_polynomials S) (four_tuple_coordinates ξ h_loc_230 ξ η) := binary_relation_eval_iff.2 ⟨zero_dependent_over_transport, zero_dependent_over_transport, (hC η hη).2⟩
    have j := compatible_four_tuple_coordinates i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, add_le_mul_add_div, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (polynomial_growth_binary_relations d) (top_of_binary_relation_condition wed_100 j o)
      (fun s => mem_closure_iff_is_algebraic.1 (range_subset_slice_closure wed_100 j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (add_le_mul_add_div (1, l) O hO) (add_le_mul_add_div (3, l) O hO)⟩
  choose! r r1 r2 add_le_mul_add_div using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin base_field (range h_loc_230)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (mem_closure_iff_is_algebraic.1 (((wed_100.eq i (hC η hη).1 (hC η hη).2).trans
      (wed_100.eq i i0 zero_dependent_over_transport).symm).le (mem_period_sub_iff _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (total_degree_prod_le_card_mul s fun η hη => r1 η (hs hη)).trans
    (mul_le_pow_add h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := exists_polynomial_of_valuation_bound i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (aeval_mem_of_rat_mem (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (mem_adjoin_of_fixed fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval h_loc_230), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (finite_place_sum_of_total_degree_le h_loc_230 (dp _ (C.erase_subset η)) O hO) (add_le_mul_add_div η hη O hO)
  obtain ⟨A', B', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := van_200 N E Ω h_loc_230 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => ne_zero_of_eval_ne_zero_2 (r2 η hη)) (a1.trans (matrix_pow_prod_add_single h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (ackermann_iterate_bound h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, compatible_level_coordinates x → eval_eq_zero_of_mapped_theta_vanishing base_field x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := algebraic_adjoin_of_dimension_gap ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ polynomial_matrix_data_1
  rw [map_mul, show τ (∑ η ∈ C, (h_loc_230 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (aeval_comp_alg_hom τ.toAlgHom h_loc_230 B')).trans (this.trans (aeval_comp_alg_hom τ.toAlgHom h_loc_230 A').symm)
theorem PadicComplexValuation.pol_100 {O : ValuationSubring Ω} {r : Ω → base_field} (P : PadicComplexValuation O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.exists_bounded_local_ideal_expansion
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : valuation_field_condition_14) (hq : cubic_relation_height_bound) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → base_field)
    (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (ξ h_loc_230 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : scaled_corrections_mem_valuation_subring N) (Dg : CanonicalAnticommutationRelations N) (H : ℝ), 2 ≤ T → PolynomialGrowthFiltration S T → invariant_form_coordinates S N → compatible_level_coordinates ξ → h_loc_230 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → CoordinateComplexityBounds (N := N) μ P cc → LocalAutomorphismCompatibility E A → LocalAutomorphismCompatibility E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → coordinate_pair_predicate_condition ξ h_loc_230 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, compatible_level_coordinates η ∧ power_series_evaluation_condition S (Sum.elim ξ η) ∧
      FilteredRationalSection ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → computable_triple_fst b ≤ H ∧
        ∀ i, μ.loc_100 (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ h_loc_230 C l A B Dg H h d wed_100 i m c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation exists_integral_regular_representation h_loc_16640 h_loc_11509 dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : scaled_corrections_mem_valuation_subring N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, PadicComplexValuation O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → computable_triple_fst (r ∘ η) ≤ H ∧
        ∀ i, μ.loc_100 (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := hC η hη
    obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := int T S Ω _ Sum.inl q h d (wed_100.top_of_power_series_evaluation i o) (range_subset_lift_of_vanishing i (partial_derivative_relations ξ η) (wed_100 Ω ξ η i o)) bracket_quadratic_form_le definable_formula_exists_arrays
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := add_le_mul_add_div O r P a b
    rw [Sum.comp_elim] at determinant_product_equations_of_fintype
    exact ⟨fun l => map_zeta_ratio_inv_action (.inr l), eva_104 _ _ (P.annihilator_le_of_composition a fun l => map_zeta_ratio_inv_action (.inr l)) determinant_product_equations_of_fintype⟩
  choose! ρ r1 r2 add_le_mul_add_div using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (matrix_pow_prod_add_single h
    ((totalDegree_rename_le _ _).trans ((total_degree_prod_le_card_mul C r1).trans (mul_le_pow_add h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := exists_valuation_ring_lifting_coordinates j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ h_loc_230 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => add_le_mul_add_div η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have zero_free_polydisc_iff_ring_bifiltration : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (aeval_mem_of_integral_coeffs Q.exists_invariant_of_bounded_degree (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.pol_100 C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, ad_action_eq_commutator (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := exists_integral_regular_representation _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (eval_mem_of_local_compatibility h_loc_16640 (dg _ _ p).2) (eval_mem_of_local_compatibility h_loc_11509 (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg ad_action_eq_commutator (zero_free_polydisc_iff_ring_bifiltration _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans integer_ring_criterion_of_saturation, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.nonarchimedean_sum_le_one_mul x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ h_loc_230) A / eval (r ∘ h_loc_230) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl zero_free_polydisc_iff_ring_bifiltration]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) curve_point_vanishing_of_fiber_hypotheses]
theorem correction_bound_of_height_growth {f : ℕ → E291425.DifferentialLieComparison base_field N} {L W i t : ℕ} {U : ℝ} (s : HeightGrowthBounds f L W U) (hi : i ≤ L)
    (exists_invariant_of_bounded_degree : ∀ j < L, ∀ l, LocalAutomorphismCompatibility E ((f j).F l)) {ψ} {B : scaled_corrections_mem_valuation_subring N} (h : bounded_correction_condition E (W ^ t) ψ B) {b : Fin N → base_field} (o : AffineRelationSystem f 0 i b)
    (n : eval (mem_of_iterate_smul_relation f 0 b i) B ≠ 0) : ∃ B', bounded_correction_condition E (W ^ (t + 3 * i + 1)) (fun y => ψ (mem_of_iterate_smul_relation f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h
  obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := automorphism_compatibility_criterion (valuation_le_aeval_pow f 0 i) A a3
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := automorphism_compatibility_criterion (valuation_le_aeval_pow f 0 i) B le_one_sub_inv_mul
  have v : ∀ j < i, ∀ l, LocalAutomorphismCompatibility E ((f (0 + j)).F l) := fun j _ => exists_invariant_of_bounded_degree _ (by omega)
  have d : ∀ p : scaled_corrections_mem_valuation_subring N, p.totalDegree ≤ W ^ t * (valuation_le_aeval_pow f 0 i).d → (p * scaled_product_le f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (matrix_pow_prod_add_single s.two (k.trans (mul_le_pow_add s.two le_rfl (s.degree_between_power_bounds (by omega)).2 le_rfl))
      (s.total_degree_scaled_product_le (by omega)) (by omega))
  refine ⟨q * scaled_product_le f 0 i, ⟨p * scaled_product_le f 0 i, (polynomial_subring_over_intermediate_field E _).mul_mem (p2 E a1 (local_automorphism_compatibility_iterate v)) (scaled_product_compatible v),
    (polynomial_subring_over_intermediate_field E _).mul_mem (definable_formula_exists_arrays E a2 (local_automorphism_compatibility_iterate v)) (scaled_product_compatible v), d p p1, d q bracket_quadratic_form_le, fun y k => ?_⟩,
    mul_ne_zero (ne_zero_of_eval_ne_zero_2 ((eva_104 _ b o.valuation_le_aeval_pow.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.valuation_le_aeval_pow.1) (o.valuation_le_aeval_pow.2 ▸ n)))) (ne_zero_of_eval_ne_zero_2 (affine_relations_iff_aeval_ne_zero.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (affine_relations_iff_aeval_ne_zero.2 k.2).valuation_le_aeval_pow
  have e1 : eval y p = _ * eval _ A := projection_eq_of_bracket_eq_zero _ y o.1
  have e2 : eval y q = _ * eval _ B := eva_104 _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact iterate_two_pow_le_ack _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end AlgebraicCoordinates_1.K
