import P.WeightedIrreducibilityBounds_M71291
import P.ExistsScalarIterate_M10039

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open Polynomial Module Finset

theorem transcendence_basis_derivation_estimate {Ω : Type} [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) (y : Ω)
    (h1 : ∀ i, P.coeff i ∈ S ∧ P.coeff i ∈ w) (h2 : ∃ i, w.valuation (P.coeff i) = 1) (h3 : P.eval y = 0) (hy : y ∈ w) :
    ∃ s ∈ Subring.closure (insert y (S : Set Ω)), (∃ a ∈ S, w.valuation a = 1 ∧ w.valuation (s - a) < 1) ∧
      ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O := by
  classical
  have ne : ((range (P.natDegree + 1)).filter fun i => w.valuation (P.coeff i) = 1).Nonempty := h2.imp fun i e =>
    mem_filter.2 ⟨mem_range_succ_iff.2 (le_natDegree_of_ne_zero fun z => by simp [z] at e), e⟩
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_max_image _ id ne
  obtain ⟨eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := mem_filter.1 derivation_coordinate_eq_sum
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (mem_range.1 eventually_eq_of_equal_invariants)
  rw [eval_eq_sum_range, hd, add_assoc, sum_range_add] at h3
  refine ⟨∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i, sum_mem fun i _ => mul_mem (Subring.subset_closure (.inr (h1 _).1))
    (pow_mem (Subring.subset_closure (.inl rfl)) i), ⟨_, (h1 j).1, derivation_coordinate_eq_sum, ?_⟩, fun O hO => ?_⟩
  · rw [sum_range_succ', pow_zero, mul_one, add_zero, add_sub_cancel_right]
    refine w.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le (((w.valuation_le_one_iff _).2 (h1 _).2).lt_of_ne fun e => ?_)
      ((w.valuation_le_one_iff _).2 (pow_mem hy _))
    have := deriv_eq_sub_base_value _ (mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hi; omega), e⟩)
    simp at this
  by_cases c : y ∈ O
  · have := sum_mem (t := range (d + 1)) fun i _ => mul_mem (hO (j + i)) (pow_mem c i)
    exact ⟨this, mul_mem this c⟩
  have c' := (O.mem_or_inv_mem y).resolve_left c
  have frame_residual : y ≠ 0 := fun z => c (z ▸ zero_mem _)
  have e : (∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i) * y = -∑ i ∈ range j, P.coeff i * y⁻¹ ^ (j - 1 - i) := by
    refine eq_neg_of_add_eq_zero_right (mul_left_cancel₀ (pow_ne_zero j frame_residual) (.trans ?_ ((congrArg (· * y) h3).trans (by simp))))
    simp only [mul_add, add_mul, mul_sum, sum_mul]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => by ring)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, inv_pow]
    field_simp
    ring
  have m := e ▸ neg_mem (sum_mem (t := range j) fun i _ => mul_mem (hO i) (pow_mem c' (j - 1 - i)))
  exact ⟨mul_inv_cancel_right₀ frame_residual (∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i) ▸ mul_mem m c', m⟩

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ}
theorem mab_100 {a s : Ω} (h : w.valuation a = 1) (h' : w.valuation (s - a) < 1) : w.valuation s = 1 :=
  (w.valuation.map_eq_of_sub_lt (h ▸ h')).trans h
theorem exists_column_choice_for_det_product : signed_level_compact_cover_criterion := fun _ _ S w P y a b c d => (transcendence_basis_derivation_estimate S w P y a b c d).imp fun _ h => ⟨h.1, h.2.1.elim fun _ e => mab_100 e.2.1 e.2.2, h.2.2⟩
theorem eval_weighted_homogeneous_scale {ι : Type} [Fintype ι] (w : ValuationSubring Ω) (c : ι → Ω) (h : ∃ i, c i ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, c i / c j ∈ w := by
  obtain ⟨i₀, h⟩ := h
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => w.valuation (c i)) ⟨i₀, mem_univ _⟩
  exact ⟨j, fun z => h (by simpa [z] using hj i₀ (mem_univ _)), fun i => (w.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (hj i (mem_univ _)) zero_le)⟩

theorem rel (d : PolynomialGrowthFiltration K L N) (w : ValuationSubring Ω) {ι : Type} [Fintype ι] (x : ι → Ω) (hx : ∀ i, x i ∈ L)
    (h : N < Fintype.card ι) : ∃ c : ι → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) ∧ (∃ i, c i = 1) ∧ ∑ i, c i * x i = 0 := by
  classical
  obtain ⟨-, b, hb⟩ := d
  obtain ⟨g, g1, i, g2⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent K x => h.not_ge (by
    have := linearIndependent_le_span_aux' x li (Set.range b) (Set.range_subset_iff.2 fun i => hb _ (hx i))
    exact this.trans ((Fintype.card_range_le b).trans_eq (Fintype.card_fin N)))
  obtain ⟨j, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := eval_weighted_homogeneous_scale w (fun i => (g i : Ω)) ⟨i, fun e => g2 (Subtype.ext e)⟩
  refine ⟨fun i => g i / g j, fun i => ⟨div_mem (g i).2 (g j).2, derivation_coordinate_eq_sum i⟩, ⟨j, div_self eventually_eq_of_equal_invariants⟩, ?_⟩
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_eq_zero_iff.2 (.inl g1)

theorem exists_simultaneous_denominator (d : PolynomialGrowthFiltration K L N) {y : Ω} (h : y ∈ L) (hy : y ∈ w) : ∃ s ∈ L, (∃ a ∈ K, w.valuation a = 1 ∧ w.valuation (s - a) < 1) ∧
    ∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → s ∈ O ∧ s * y ∈ O := by
  obtain ⟨c, c1, ⟨i, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := rel d w (fun i : Fin (N + 1) => y ^ i.1) (fun i => pow_mem h _) (by simp)
  have co : ∀ j, (∑ i : Fin (N + 1), monomial i.1 (c i)).coeff j ∈ K ∧ (∑ i : Fin (N + 1), monomial i.1 (c i)).coeff j ∈ w :=
    fun j => by
      simp only [finsetSum_coeff, coeff_monomial]
      exact ⟨sum_mem fun i _ => ite_mem.2 ⟨fun _ => (c1 i).1, fun _ => zero_mem _⟩,
        sum_mem fun i _ => ite_mem.2 ⟨fun _ => (c1 i).2, fun _ => zero_mem _⟩⟩
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := transcendence_basis_derivation_estimate K.toSubring w _ y co ⟨i, by simp [coeff_monomial, Fin.val_inj, c2]⟩
    (by simpa [eval_finsetSum] using curve_point_vanishing_of_fiber_hypotheses) hy
  exact ⟨s, (Subring.closure_le (t := L.toSubring)).2 (Set.insert_subset h d.1) s1, s2, fun O o => mul_vec_eq_zero_of_det_ne_zero O fun j =>
    o _ (co j).1 (co j).2⟩

theorem is_unit_at_iff_valuation_eq_one {a : Ω} : w.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ w ∧ a⁻¹ ∈ w := by
  rw [← w.valuation_le_one_iff, ← w.valuation_le_one_iff, map_inv₀]
  exact ⟨fun e => ⟨fun z => by simp [z] at e, by simp [e]⟩, fun ⟨z, b, c⟩ =>
    b.antisymm ((inv_le_one₀ (w.valuation.pos_iff.2 z)).1 c)⟩
theorem norm_lt_one_iff_mem_of_fraction {a : Ω} : w.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ w := by
  rw [← w.valuation_le_one_iff, map_inv₀, not_le]
  obtain rfl | z := eq_or_ne a 0
  · simp
  · rw [one_lt_inv₀ (w.valuation.pos_iff.2 z), or_iff_right z]

theorem coefficient_property_of_finite_expansion (d : PolynomialGrowthFiltration K L N) {w' : ValuationSubring Ω} (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') :
    ∃ s ∈ L, w.valuation s = 1 ∧ w'.valuation s < 1 ∧ ∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → s ∈ O := by
  by_cases H : ∀ y ∈ L, y ∈ w → y ∈ w'
  · refine absurd (fun y a => ⟨H y a, fun b => ?_⟩) n
    obtain ⟨s, s1, ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_simultaneous_denominator d a b
    obtain ⟨c0, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := is_unit_at_iff_valuation_eq_one.1 c2
    obtain ⟨u0, -, u⟩ := is_unit_at_iff_valuation_eq_one.1 (mab_100 (w := w) (is_unit_at_iff_valuation_eq_one.2 ⟨c0, (e _ c1).2 integer_ring_criterion_of_saturation, (e _ (inv_mem c1)).2 curve_point_bound_of_auxiliary_bounds⟩)
      (norm_lt_one_iff_mem_of_fraction.2 ((norm_lt_one_iff_mem_of_fraction.1 curve_point_vanishing_of_fiber_hypotheses).imp_right (mt (H _ (inv_mem (sub_mem s1 (d.1 c1))))))))
    exact inv_mul_cancel_left₀ u0 y ▸ mul_mem u (mul_vec_eq_zero_of_det_ne_zero w fun a x => (e a x).2).2
  push Not at H
  obtain ⟨y, a, b, c⟩ := H
  obtain ⟨s, s1, ⟨_, -, c2, curve_point_vanishing_of_fiber_hypotheses⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_simultaneous_denominator d a b
  refine ⟨s, s1, mab_100 c2 curve_point_vanishing_of_fiber_hypotheses, norm_lt_one_iff_mem_of_fraction.2 (.inr fun i => c ?_), fun O o => (mul_vec_eq_zero_of_det_ne_zero O o).1⟩
  exact inv_mul_cancel_left₀ (is_unit_at_iff_valuation_eq_one.1 (mab_100 c2 curve_point_vanishing_of_fiber_hypotheses)).1 y ▸ mul_mem i (mul_vec_eq_zero_of_det_ne_zero w' fun a x => (e a x).1).2

theorem diagonal_exponent_le_add_one {a : Ω} (h : a ∈ w) : w.valuation a ≤ 1 := (w.valuation_le_one_iff a).2 h

theorem group_action_of_lie_data : ControlledDifferentialFactorization := by
  classical
  intro Ω _ K L N d r w f x h1 h2 h3
  choose! s s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun i j (n : i ≠ j) => coefficient_property_of_finite_expansion d (fun a x => ⟨h1 i j a x, h1 j i a x⟩) (mt (h2 i j) n)
  choose t t1 t2 matrix_submodule_bound_combined using fun i k => exists_simultaneous_denominator d ((h3 i).1 k).1 ((h3 i).1 k).2
  obtain ⟨h, g1, g2, lift_compatibility_of_intertwining⟩ : ∃ h : Fin r → Ω, (∀ i, h i ∈ L) ∧ (∀ i, (w i).valuation (h i) = 1) ∧
      ∀ i j k, i ≠ j → (w j).valuation (h i * x i k) < 1 := by
    refine ⟨fun i => (∏ j ∈ univ.erase i, s i j) * ∏ k, t i k, fun i => mul_mem (prod_mem fun j a => s1 i j (mem_erase.1 a).1.symm)
      (prod_mem fun k _ => t1 i k), fun i => ?_, fun i j k n => ?_⟩
    · rw [map_mul, map_prod, map_prod, prod_eq_one fun j a => s2 i j (mem_erase.1 a).1.symm,
        prod_eq_one fun k _ => (t2 i k).elim fun _ e => mab_100 e.2.1 e.2.2, mul_one]
    · simp only
      rw [← mul_prod_erase _ _ (mem_erase.2 ⟨n.symm, mem_univ j⟩), ← prod_erase_mul _ _ (mem_univ k), mul_assoc, mul_assoc,
        mul_assoc, map_mul]
      exact mul_lt_one_of_lt_of_le (mul_vec_eq_zero_of_det_ne_zero i j n) (diagonal_exponent_le_add_one (mul_mem (prod_mem fun l a => determinant_product_equations_of_pos i l (mem_erase.1 (mem_erase.1 a).2).1.symm _
        (h1 i j)) (mul_mem (prod_mem fun l _ => (matrix_submodule_bound_combined i l _ (h1 i j)).1) (matrix_submodule_bound_combined i k _ (h1 i j)).2)))
  by_contra! H
  obtain ⟨i₀, -⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_zero_of_lt H)
  obtain ⟨c, c1, ⟨⟨i, k⟩, c2⟩, curve_point_vanishing_of_fiber_hypotheses⟩ := rel d (w i₀) (fun a : Σ i, Fin (f i) => h a.1 * x a.1 a.2)
    (fun a => mul_mem (g1 _) ((h3 _).1 _).1) (by simpa using H)
  refine ((h3 i).2 (fun k => c ⟨i, k⟩) (fun k => ⟨(c1 _).1, h1 _ _ _ (c1 _).1 (c1 _).2⟩) ?_ k).ne (by rw [c2, map_one])
  rw [Fintype.sum_sigma, ← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at curve_point_vanishing_of_fiber_hypotheses
  simp only [mul_left_comm _ (h i), ← mul_sum] at curve_point_vanishing_of_fiber_hypotheses
  rw [← one_mul ((w i).valuation _), ← g2 i, ← map_mul, curve_point_vanishing_of_fiber_hypotheses, Valuation.map_neg, g2]
  exact (w i).valuation.map_sum_lt one_ne_zero fun j a => (w i).valuation.map_sum_lt one_ne_zero fun k _ => by
    rw [mul_comm, map_mul]
    exact mul_lt_one_of_lt_of_le (lift_compatibility_of_intertwining j i k (mem_erase.1 a).1) (diagonal_exponent_le_add_one (h1 _ _ _ (c1 _).1 (c1 _).2))

theorem exists_uniform_valuation_bound_of_is_algebraic {π : Ω} (h : satisfies_local_ideal_condition K w π) {ι : Type} [Finite ι] (y : ι → Ω) : ∃ j : ℕ, ∀ i, π ^ j * y i ∈ w := by
  choose j hj using h.2.2.2.2
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => j (y i)).bddAbove
  refine ⟨M, fun i => ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (hM ⟨i, rfl⟩)
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem ((w.valuation_le_one_iff π).1 h.2.2.1.le) a) (hj _)

theorem exists_dual_coordinate_expansion [CharZero Ω] {π : Ω} (d : PolynomialGrowthFiltration K L N) (h : satisfies_local_ideal_condition K w π) : ∃ (n : ℕ) (e : Fin n → Ω), (∀ i, e i ∈ L) ∧ ∀ z ∈ L,
    (∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → z ∈ O) → ∃ a : Fin n → Ω, (∀ i, a i ∈ K ∧ a i ∈ w) ∧ z = ∑ i, a i * e i := by
  classical
  let E := L.toIntermediateField (K := K) fun x => d.1 x.2
  let O := w.comap K.subtype
  obtain ⟨b₀, hb⟩ := d.2
  have : FiniteDimensional K (Submodule.span K (Set.range b₀)) := .span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K E := Submodule.finiteDimensional_of_le (S₁ := E.toSubalgebra.toSubmodule) hb
  obtain ⟨s, b, ib⟩ := FiniteDimensional.exists_is_basis_integral O K E
  let b' := (Algebra.traceForm K E).dualBasis (traceForm_nondegenerate K E) b
  refine ⟨_, fun i => b' (s.equivFin.symm i), fun i => (b' _).2, fun z hz H => ⟨fun i => b'.repr ⟨z, hz⟩ (s.equivFin.symm i),
    fun i => ⟨(b'.repr _ _).2, ?_⟩, ?_⟩⟩
  · have polynomial_index_of_pair : IsIntegral O (⟨z, hz⟩ : E) := (isIntegral_algHom_iff (E.val.restrictScalars O) Subtype.val_injective).1
      (dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1 fun O' o => H O' fun a x y => o ⟨⟨a, x⟩, y⟩)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := K) (polynomial_index_of_pair.mul (ib (s.equivFin.symm i))))
    simp only [b', LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, ← ht]
    exact t.2
  · rw [s.equivFin.symm.sum_comp fun j => (b'.repr ⟨z, hz⟩ j : Ω) * b' j]
    exact (congrArg E.val (b'.sum_repr ⟨z, hz⟩)).symm.trans (by rw [map_sum]; rfl)

theorem derivation_coordinate_valuation : bounded_integer_quantification_condition := by
  intro Ω _ _ K L w π N d h θ h1 h2
  obtain ⟨n, e, e1, e2⟩ := exists_dual_coordinate_expansion d h
  obtain ⟨j, hj⟩ := exists_uniform_valuation_bound_of_is_algebraic h e
  obtain ⟨l, hl⟩ := exists_uniform_valuation_bound_of_is_algebraic h fun i => θ (π ^ j * e i)
  have add_mul_mul_le_pow := fun j => pow_mem ((w.valuation_le_one_iff π).1 h.2.2.1.le) j
  have local_property_of_uniform_presentations := pow_mem (d.1 h.1) j
  have k : ∀ a ∈ K, a ∈ w → ∀ b ∈ L, b ∈ w → θ (a * b) - a * θ b ∈ w := fun a x y b z u =>
    sub_add_cancel (θ (a * b) - a * θ b) (b * θ a) ▸ add_mem (h1 a (d.1 x) b z y u) (mul_mem u (h2 a x y))
  have key : ∀ z ∈ L, (∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → z ∈ O) → π ^ (l + j) * θ z ∈ w := fun z hz H => by
    obtain ⟨a, a1, a2⟩ := e2 z hz H
    have evr_100 := mul_mem (add_mul_mul_le_pow l) (k _ (pow_mem h.1 j) (add_mul_mul_le_pow j) z hz (H w fun _ _ => id))
    have blm_100 : π ^ l * θ (π ^ j * z) ∈ w := by
      rw [a2, mul_sum, map_sum, mul_sum]
      refine sum_mem fun i _ => ?_
      have := add_mem (mul_mem (add_mul_mul_le_pow l) (k _ (a1 i).1 (a1 i).2 _ (mul_mem local_property_of_uniform_presentations (e1 i)) (hj i))) (mul_mem (a1 i).2 (hl i))
      rw [mul_left_comm (π ^ j)]
      convert this using 1
      ring
    convert sub_mem blm_100 evr_100 using 1
    ring
  refine ⟨l + j, fun y a b => ?_⟩
  obtain ⟨s, s1, ⟨_, -, c2, curve_point_vanishing_of_fiber_hypotheses⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_simultaneous_denominator d a b
  obtain ⟨s0, determinant_product_equations_of_pos, det_102⟩ := is_unit_at_iff_valuation_eq_one.1 (mab_100 c2 curve_point_vanishing_of_fiber_hypotheses)
  convert mul_mem det_102 (sub_mem (sub_mem (key _ (mul_mem s1 a) fun O o => (mul_vec_eq_zero_of_det_ne_zero O o).2) (mul_mem b (key s s1 fun O o => (mul_vec_eq_zero_of_det_ne_zero O o).1)))
    (mul_mem (add_mul_mul_le_pow (l + j)) (h1 s s1 y a determinant_product_equations_of_pos b))) using 1
  field_simp
  ring

end finite_scale_index.IntegralValuations.P
