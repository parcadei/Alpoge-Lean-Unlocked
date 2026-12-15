module
public import P.DivisorSpanDegreeEstimate_M08957
public import P.OuterCoeffMap_M88140
public import P.OrderAtPlaceEqZero_M21709

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]
variable {io : Type} [Fintype io] {A : Isr_100 k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem coeff_nat_degree_le_1 {G : k[X][Y]} {d : ℕ} (h : bivariate_total_degree_le_1 d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra eva_108
    have := h i j eva_108
    omega

private theorem residue_aeval_eq_eval_1 (P : PadicComplexValuation k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨valuation_algebra_map_le_one_3 P a, P.eval_eq_quadratic_remainder (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.ev_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.ev_mul_congr h.1 hx, h.2]⟩

private theorem translate_le_of_sub_base_divisor (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (P : PadicComplexValuation k L) : ¬galois_double_theta_translate A ≤ galois_double_theta_translate (A - field_range_le_of_ratios_generate P) := by
  intro h
  have h₁ := riemann_roch_identity (D := A) (by omega)
  have h₂ := riemann_roch_identity (D := A - field_range_le_of_ratios_generate P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - field_range_le_of_ratios_generate P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [lie_residual_commutes, le_antisymm (theta_translate_mono hle) h, ← lie_residual_commutes, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem exists_labels_regular_on_finset (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hc : polynomial_ring_condition k c) (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) (T : Finset (PadicComplexValuation k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, derivation_regular_at A (labelled_family_value e la) P := by
  obtain ⟨la, hla⟩ := exists_avoiding_submodules hc e T hT (fun P => galois_double_theta_translate (A - field_range_le_of_ratios_generate P)) fun P _ => by
    rw [he]
    exact translate_le_of_sub_base_divisor hA hg P
  exact ⟨la, fun P hP => (regular_at_iff_not_mem_theta (he ▸ labelled_value_mem_span e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem labelled_family_value_triple (h_loc_8361 la₁ la₂ : io → Fin (c + 1)) :
    monomial_triple e ![h_loc_8361, la₁, la₂] = ![labelled_family_value e h_loc_8361, labelled_family_value e la₁, labelled_family_value e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem separable_polynomial_place_bound {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hc : polynomial_ring_condition k c) (hn₀ : 1 ≤ n₀) (uniform_point_valuation_bound : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) (T : Finset (PadicComplexValuation k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), SmoothPlanePresentation A (monomial_triple e la) G ∧
      ∀ P ∈ T, iterated_derivative_bound (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G P := by
  classical
  obtain ⟨T', hT', h_loc_11165, hsub⟩ :
      ∃ T' : Finset (PadicComplexValuation k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (infinite_padic_complex_valuation (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have h_le_2095 : n₀ ≤ c := by nlinarith
  obtain ⟨h_loc_8361, h_arg_13541⟩ := exists_labels_regular_on_finset hA hg hc he T' (h_loc_11165.trans h_le_2095)
  obtain ⟨la₁, la₂, G, hG, hlo_168⟩ := divisor_span_degree_estimate hA hg hc uniform_point_valuation_bound he T' hT' h_loc_11165
    (he ▸ labelled_value_mem_span e h_loc_8361) h_arg_13541
  refine ⟨![h_loc_8361, la₁, la₂], G, by rw [labelled_family_value_triple]; exact hG, fun P hP => ?_⟩
  rw [labelled_family_value_triple]
  exact hlo_168 P (hsub hP)

theorem exists_smooth_plane_presentation (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n)
    (hc : polynomial_ring_condition k c) (uniform_point_valuation_bound : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), SmoothPlanePresentation A (monomial_triple e la) G ∧
      ∀ P, P.valuation_pow_degree_le_of_total_degree_le (monomial_triple e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have neg_three_quarters_lt_im : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_loc_19667 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_3817 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := separable_polynomial_place_bound (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have h_le_7775 : G.natDegree = n := by have := hG.nat_degree_eq; omega
  have lie_103 := hG.energy_gap_le_perturbed_norm_sq.outer_coeff_nat_degree_ne_zero hG.valuation_growth_of_transcendental
  have h_le_8308 : (outer_coeff G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← h_le_7775]
    exact nat_degree_outer_coeff_le (coeff_nat_degree_le_1 hG.degree_condition_2)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (outer_coeff G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).fin_cast_injective
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (outer_coeff G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots lie_103).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (outer_coeff G.natDegree G))
    omega
  set s := monomial_triple e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.local_factor_congruence
  have noe_100 : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let h_loc_8361 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, noe_100 i⟩
  have hs₀ : labelled_family_value e h_loc_8361 = (triple_invariant s + algebraMap k L b) * s 0 := by
    rw [add_mul, triple_invariant, div_mul_cancel₀ _ hs0]
    simp only [labelled_family_value, h_loc_8361, hs, monomial_triple, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : triple_invariant s + algebraMap k L b ≠ 0 := fun h =>
    transcendental_iff_not_mem_range.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have eva_108 : labelled_family_value e h_loc_8361 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : PadicComplexValuation k L, P.valuation_pow_degree_le_of_total_degree_le (labelled_family_value e h_loc_8361) + A P ≤ 1 := by
    intro P
    by_cases h0 : derivation_regular_at A (s 0) P
    · have hx : P.1 (triple_invariant s) ≤ 1 := (hG.invariant_integral_iff_regular P).2 h0
      have hxa : P.valuation_pow_degree_le_of_total_degree_le (triple_invariant s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (triple_invariant s + algebraMap k L b) < 1
        · have exi_115 : P.ev (triple_invariant s) = -b := P.eval_eq_quadratic_remainder (by rwa [map_neg, sub_neg_eq_add])
          have h_loc_15145 := residue_aeval_eq_eval_1 P hx (outer_coeff G.natDegree G)
          have h_le_3333 : P.1 (aeval (triple_invariant s) (outer_coeff G.natDegree G)) = 1 := by
            refine le_antisymm h_loc_15145.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← exi_115, ← h_loc_15145.2]
            exact (P.ev_eq_zero_iff_valuation_lt_one h_loc_15145.1).2 hlt'
          have h1 := (hG.energy_gap_le_perturbed_norm_sq.iterated_derivative_bound_of_unit_leading hx h_le_3333).order_sub_residue_eq_one_1 hG.energy_gap_le_perturbed_norm_sq.monic
            hG.energy_gap_le_perturbed_norm_sq.aeval_eq_zero hG.energy_gap_le_perturbed_norm_sq.adjoin_eq_top_of_consecutive_orders
          rw [exi_115, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (triple_invariant s + algebraMap k L b) :=
            (P.valuation_exponent_nonneg _).2 (P.1.map_add_le hx (valuation_algebra_map_le_one_3 P b))
          have h₂ : ¬0 < P.valuation_pow_degree_le_of_total_degree_le (triple_invariant s + algebraMap k L b) := fun h => hlt ((P.valuation_factor_pos_of_finite hxb).1 h)
          omega
      rw [hs₀, P.valuation_exponent_mul hxb hs0, (regular_at_iff_order_eq hs0).1 h0]
      omega
    · have h1 : derivation_regular_at A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P b)).trans_lt
          (lt_of_le_of_ne (mem_divisor_space_iff.1 (hG.mem 0) P) h0)
      have hex : derivation_regular_at A (labelled_family_value e h_loc_8361) P := by
        rw [hs₀, add_mul, triple_invariant, div_mul_cancel₀ _ hs0, derivation_regular_at,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(regular_at_iff_order_eq eva_108).1 hex]
      omega
  obtain ⟨Z, -, int_109⟩ := exists_exceptional_set_card_le_degree (he ▸ labelled_value_mem_span e h_loc_8361) eva_108
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := divisor_span_degree_estimate (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ labelled_value_mem_span e h_loc_8361) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((int_109 P₀).2 h)
  exact ⟨![h_loc_8361, la₁, la₂], G', by rw [labelled_family_value_triple]; exact hG', hbound⟩

theorem SmoothPlanePresentation.exists_triple_smooth_presentation {s : Fin 3 → L} {G : k[X][Y]} (h : SmoothPlanePresentation A s G)
    (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n) (hc : polynomial_ring_condition k c) (uniform_point_valuation_bound : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), SmoothPlanePresentation A (monomial_triple e la) G' ∧
      ∀ P : PadicComplexValuation k L, (P.1 (triple_invariant s) ≤ 1 ∧ P.1 (aeval (triple_invariant s) (outer_coeff n G)) = 1) ∨
        iterated_derivative_bound (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have h_loc_19667 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_le_3817 : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have h_le_7775 : G.natDegree = n := by have := h.nat_degree_eq; omega
  have lie_103 : outer_coeff n G ≠ 0 := h_le_7775 ▸ h.energy_gap_le_perturbed_norm_sq.outer_coeff_nat_degree_ne_zero h.valuation_growth_of_transcendental
  have h_le_8308 : (outer_coeff n G).natDegree ≤ 2 * n ^ 2 :=
    nat_degree_outer_coeff_le (h_le_7775 ▸ coeff_nat_degree_le_1 h.degree_condition_2)
  obtain ⟨hs0, -⟩ := h.local_factor_congruence
  obtain ⟨Z₀, h_le_8020, h_arg_13957⟩ := exists_exceptional_set_card_le_degree (h.mem 0) hs0
  have h_loc_12931 : ∀ r : k, ∃ Z : Finset (PadicComplexValuation k L), Z.card ≤ n ∧
      ∀ P, P.1 (triple_invariant s) ≤ 1 → P.1 (triple_invariant s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (triple_invariant s - algebraMap k L r) * s 0 := by
      rw [sub_mul, triple_invariant, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ galois_double_theta_translate A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : triple_invariant s - algebraMap k L r ≠ 0 := fun h' =>
      transcendental_iff_not_mem_range.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, int_109, hZ'⟩ := exists_exceptional_set_card_le_degree hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [derivation_regular_at, hfac, map_mul, (h.invariant_integral_iff_regular P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose IsSymplecticLatticeComparison h_loc_12931 using h_loc_12931
  let T := Z₀ ∪ (outer_coeff n G).roots.toFinset.biUnion IsSymplecticLatticeComparison
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((outer_coeff n G).roots.toFinset.biUnion IsSymplecticLatticeComparison).card :=
          Finset.card_union_le _ _
      _ ≤ n + (outer_coeff n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (h_loc_12931 r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_le_8308)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', hlo_168⟩ := separable_polynomial_place_bound (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (hlo_168 P hP)
  · have h0 : derivation_regular_at A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((h_arg_13957 P).2 h0))
    have hx := (h.invariant_integral_iff_regular P).2 h0
    have exi_115 := residue_aeval_eq_eval_1 P hx (outer_coeff n G)
    refine Or.inl ⟨hx, le_antisymm exi_115.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (outer_coeff n G).eval (P.ev (triple_invariant s)) = 0 := exi_115.2 ▸ (P.ev_eq_zero_iff_valuation_lt_one exi_115.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots lie_103).2 hr), (h_loc_12931 _).2 P hx (P.from_spec_eval_of_is_affine_open hx)⟩)

theorem exists_smooth_plane_presentations (hA : A.degree = n) (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n) (hc : polynomial_ring_condition k c)
    (uniform_point_valuation_bound : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), SmoothPlanePresentation A (monomial_triple e la) G ∧
      SmoothPlanePresentation A (monomial_triple e la') G' ∧ (∀ P, P.valuation_pow_degree_le_of_total_degree_le (monomial_triple e la 0) + A P ≤ 1) ∧
      (∀ P : PadicComplexValuation k L, (P.1 (triple_invariant (monomial_triple e la)) ≤ 1 ∧
          P.1 (aeval (triple_invariant (monomial_triple e la)) (outer_coeff n G)) = 1) ∨
        iterated_derivative_bound (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) G' P) ∧
      ∀ P, iterated_derivative_bound (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G P ∨
        iterated_derivative_bound (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) G' P := by
  obtain ⟨la, G, hG, mem_adjoint_orbit_approximation_1⟩ := exists_smooth_plane_presentation hA hg hc uniform_point_valuation_bound he
  obtain ⟨la', G', hG', h_cont_47⟩ := hG.exists_triple_smooth_presentation hA hg hc uniform_point_valuation_bound he
  have h_le_7775 : G.natDegree = n := by have := hG.nat_degree_eq; omega
  refine ⟨la, la', G, G', hG, hG', mem_adjoint_orbit_approximation_1, h_cont_47, fun P => (h_cont_47 P).imp_left fun hP => ?_⟩
  exact hG.energy_gap_le_perturbed_norm_sq.iterated_derivative_bound_of_unit_leading hP.1 (by rw [h_le_7775]; exact hP.2)

end w_arith.scalar_extension_condition_1
