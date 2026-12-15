import P.DerivationFrameBaseChange_M94735

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 IsLocalRing Finset
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem sum_residue_degrees_le (d : PolynomialGrowthFiltration K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : compatible_level_coordinates K L w x) (h' : compatible_level_coordinates K L w' x') : f + f' ≤ N := by
  simpa using group_action_of_lie_data Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem compatible_power_coordinates (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : compatible_level_coordinates K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [cont_diff_at_smul_fderiv_apply, sum_range] using c2) i i.2
theorem algebraic_independence_of_eventually (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : compatible_level_coordinates K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := valuation_eval_var_lt_one (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (is_unit_at_iff_valuation_eq_one.1 u).1
    field_simp
    ring)) (small c2 (is_unit_at_iff_valuation_eq_one.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem exists_bounded_conjugate_fields (R : ReductionCompatible r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using exists_valuation_extension_adjoin R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have shifted_commutator_sandwich_eq_zero : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using shifted_commutator_sandwich_eq_zero 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using shifted_commutator_sandwich_eq_zero 0,
    fun x y => ?_⟩, shifted_commutator_sandwich_eq_zero⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem tag_map_of_disjoint_indices (u' : m.ValuationIntegralityCriterion V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => cancel_nonzero_differentiable_factor (u'.exists_adjoin_coeffs_of_valuation_cover q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem rational_matrix_bounds_of_algebraic_coordinates (t : Alg_100) : RationalMatrixFamilyBounds V fun K _ => ∀ u, common_zero_iff_of_span_eq T t ∈ AffineLieMorphism T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem generator_image_mem_affine_locus (Φ : T.R ≃ₐ[Alg_100] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ AffineLieMorphism T ⊤ u :=
  m.generated_subring_le (S := (AffineLieMorphism T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => image_mem_affine_lie (h i)) a.2

theorem exists_homogeneous_monic_relation (G : PairedRepresentationBounds m V p) {y : T.R} (h : T.ideal_tuple_condition 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.ideal_tuple_condition (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.map_aeval_eq_zero_of_ker_le V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow y
  choose d t t1 t2 using fun i => g.continuous_at_gram_of_coordinates (recursive_coeff_mem_2 (c i).1 (P.natDegree - i))
  obtain ⟨j, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum⟩ := eval_weighted_homogeneous_scale V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap Alg_100 T.R (d i / d j) * (t i).1 = algebraMap Alg_100 T.R (d j)⁻¹ * (T.recursive_weight_bound (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.derivation_variable_mem_supported (c := d i / d j) (derivation_coordinate_eq_sum ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => eventually_eq_of_equal_invariants (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using total_degree_mul_le_of_add_le (algebra_map_mem_level_zero (d j)⁻¹) (recursive_coeff_mem_1 (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap Alg_100 T.R (d j)⁻¹ * (T.recursive_weight_bound f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, weight_eq_monomial h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem exists_finsupp_finite_place_exponents (le : multivariate_polynomial_condition_14) (ins : graded_family_bound_of_height_growth) {s g Φ s' Φ' x'} (c : ValuationPullbackBounds m m' V p s g Φ) (c' : ValuationPullbackBounds m' m V p s' g⁻¹ Φ')
    (h' : EvenHeightInequalities m' m V s' g⁻¹ x') (u' : m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (RationalMatrixFamilyBounds V fun K π => ∀ y ∈ AffineLieMorphism T K (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ), y ∈ w → ∃ a ∈ AffineLieMorphism T K (.range m.z), w.valuation (y - a) ≤ w.valuation (common_zero_iff_of_span_eq T π)) ∧
    (RationalMatrixFamilyBounds V fun K π => PolynomialGrowthFiltration (AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ)) (AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) →
      satisfies_local_ideal_condition (AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ)) w (common_zero_iff_of_span_eq T π) ∧ ∀ y ∈ AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.map_aeval_eq_zero_of_ker_le V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ AffineLieMorphism T ⊤ (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.g_of_lefschetz_and_symmetric_operators
  have p1 := G.1.one_lt
  obtain ⟨u, bounded_relation_complexity_of_section_coordinate⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (rational_family_bounds_mono (le.2 T m' V p G' _ (comap_conj_mem_open (m' := m) g⁻¹) (adjoint_conjugate_bracket_coordinates m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_conjugate_fixed (integral_realization_inv c.pb.1) q (m.mem_subgroup_space_of_mem_top i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : Alg_100 := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = common_zero_iff_of_span_eq T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (eq_of_agree_on_eigenvectors fun x => by
      rw [map_mul, integral_realization_inv c'.pb.1, c.pb.1, inv_inv, eval_smul_coordinate, eval_smul_coordinate, AlgHom.commutes, show algebraMap Alg_100 ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (common_zero_iff_of_span_eq T t) < 1 := (u.valuation_map_lt_one_iff_2 t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (exists_uniform_exponent_for_matrix_coefficients G) (by have := T.kpos; omega))
    refine rational_family_bounds_mono (rational_matrix_family_bounds_and (rational_matrix_family_bounds_and (rational_matrix_family_bounds_and (rational_matrix_bounds_of_algebraic_coordinates (T := T) t) bounded_relation_complexity_of_section_coordinate) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (comap_conj_mem_open (m' := m') g)
      (adjoint_conjugate_bracket_coordinates m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_conjugate_fixed c.pb.1 q (m'.mem_subgroup_space_of_mem_top i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨conjugate_field_at, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← symm_transport_transport (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, add_le_mul_add_div, j, mul_pow_add_sq_le⟩ := measure_regular_map (ex Φ'.symm) r2
    simp only [map_polynomial_lift, Set.image_union, ← Set.range_comp, Function.comp_def, extension_apply_inclusion, Φ'.symm_apply_apply] at add_le_mul_add_div mul_pow_add_sq_le
    have finite_family_1 := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have shifted_weierstrass_value : T.ι (Φ'.symm (m'.z j)) ∈ AffineLieMorphism T K (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ) := e j ▸ mul_mem (conjugate_field_at _) (image_mem_affine_lie (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := is_unit_at_iff_valuation_eq_one.1 ((diagonal_exponent_le_add_one finite_family_1).antisymm (sub_zero (T.ι _) ▸ mul_pow_add_sq_le 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, reindex_sigma_of_admissible] at l
    have := sum_residue_degrees_le d (fun a b => ⟨fun k => tag_map_of_disjoint_indices v ((q w u).2 a b k), fun k => tag_map_of_disjoint_indices u ((q _ v).2 a b k)⟩)
      (fun k => (norm_lt_one_iff_mem_of_fraction.1 (e j ▸ small t1 (mem_pullback_iff.1 (u' (projective_filtration_family m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem shifted_weierstrass_value)).2 x1))
      (algebraic_independence_of_eventually a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (compatible_power_coordinates G.1 (coefficient_ratio_formula G v) shifted_weierstrass_value finite_family_1 (add_le_mul_add_div _ (image_mem_affine_lie (.inr ⟨j, rfl⟩)) finite_family_1) mul_pow_add_sq_le)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, add_le_mul_add_div, j, mul_pow_add_sq_le⟩, intermediate_field_data_2⟩ := le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) (rational_matrix_family_bounds_and H (rational_matrix_family_bounds_and bounded_relation_complexity_of_section_coordinate ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have integral_projection_criterion : ∀ {w w'}, m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w) → m'.ValuationIntegralityCriterion V (bilinear_operation_bound Φ w') → ∀ a ∈ AffineLieMorphism T K (adjoint_conjugate_bracket_coordinates m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => cancel_nonzero_differentiable_factor ((diagonal_exponent_le_add_one (mem_pullback_iff.1 (v b₁).1)).eq_of_not_lt (mt (valuation_transform_lt_one_iff.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact mem_pullback_iff.1 (v a₁).1)
    have residue_subspace_element := fun i => image_mem_affine_lie (K := K) (u := adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ AffineLieMorphism T K _, y ∈ w ↔ y ∈ w') y (intermediate_field_data_2 0)).1
    have := sum_residue_degrees_le d (fun a b => ⟨integral_projection_criterion u' v' a b, integral_projection_criterion v' u' a b⟩) n (compatible_power_coordinates G.1 (coefficient_ratio_formula G u) (residue_subspace_element i) (u (projective_filtration_family m V i)).1 (r1 _ (residue_subspace_element i) (u (projective_filtration_family m V i)).1) r2)
      (compatible_power_coordinates G.1 (coefficient_ratio_formula G v) (residue_subspace_element j) (v (projective_filtration_family m V j)).1 (add_le_mul_add_div _ (residue_subspace_element j) (v (projective_filtration_family m V j)).1) mul_pow_add_sq_le)
    omega
  · simpa only [map_polynomial_lift, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      total_degree_map_le_2 (ex Φ) (adjoint_bound_mono d c.le)
  · simpa only [map_polynomial_lift, extension_fixes_common_zero, ← Set.range_comp, Function.comp_def] using local_ideal_condition_map (ex Φ) (q _ u).1
  · rw [adjoint_conjugate_bracket_coordinates, ← Function.comp_def, Set.range_comp, ← map_polynomial_lift] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← extension_apply_inclusion, ← extension_apply_inclusion, ← e, map_mul]; rfl

theorem bounded_comparison_of_total_degree (integral_field_realization_norm_of_coords : weighted_residue_transform) (le : multivariate_polynomial_condition_14) (ins : graded_family_bound_of_height_growth) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) : indexed_substitution_condition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, ite_101, ite_102⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := ite_102 x h
  obtain ⟨u, bounded_relation_complexity_of_section_coordinate⟩ := ite_101 w u' z
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_finsupp_finite_place_exponents le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => mem_pullback_iff.1 (u' a).1
  obtain ⟨e, he⟩ := exists_bounded_conjugate_fields R ((residue w).comp ρ) fun a => (period_map_eq_of_normalized _).trans (u a).2
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_bounded_conjugate_fields R' ((residue w).comp ρ') fun a => (period_map_eq_of_normalized _).trans (valuation_transform_lt_one_iff.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, mem_image_iff_mul_vec_mem l⟩, by simp, by rw [map_sub, (period_map_eq_of_normalized ⟨_, mem_image_iff_mul_vec_mem l⟩).2 l, sub_zero]⟩
  have exi_145 : ∀ {m : T.PadicComplexRealization} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, ReductionCompatible r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := exists_valuation_extension_adjoin R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := is_unit_at_iff_valuation_eq_one.1 ((diagonal_exponent_le_add_one (ρ a').2).eq_of_not_lt (mt (period_map_eq_of_normalized _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have h_mem_736 := generator_image_mem_affine_locus Φ (m := m') (V := V) (u := .range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ) fun i => .inr ⟨i, rfl⟩
  have h_loc_21612 := generator_image_mem_affine_locus .refl (V := V) (u := adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (exi_145 R' lie_bracket_eq_zero_of_ne).2 _ h_mem_736 b
    obtain ⟨K, π, ⟨k, -, l⟩, intermediate_field_data_2⟩ := le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) (rational_matrix_family_bounds_and f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (intermediate_field_data_2 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (exi_145 R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have height_data_reindex : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, lie_bracket_eq_zero_of_ne, ← sub_eq_zero, map_sub, map_mul]
    have := period_map_eq_of_normalized (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) (rational_matrix_family_bounds_and f2 bounded_relation_complexity_of_section_coordinate) 1 (fun _ => adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (projective_filtration_family m V i) := by
    by_contra! H
    choose b hb using H
    choose y mixed_anticommutator_eq_scaled_delta y2 using fun i => (exi_145 R' lie_bracket_eq_zero_of_ne).2 _ (generator_image_mem_affine_locus Φ (u := adjoint_conjugate_bracket_coordinates m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, intermediate_field_data_2⟩ := le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) bounded_relation_complexity_of_section_coordinate _ _ _ fun i => mixed_anticommutator_eq_scaled_delta ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using intermediate_field_data_2 (Fintype.equivFin _ i))).not_gt ((period_map_eq_of_normalized (ρ (projective_filtration_family m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : Alg_100) k, φ (r' ⟨_, m'.derivation_variable_mem_supported (c := c) k⟩) = r ⟨_, m.derivation_variable_mem_supported k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (height_data_reindex _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', height_data_reindex⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (projective_filtration_family m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := exists_homogeneous_monic_relation G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.adjoint_commutator_estimate, smul_comm s t]; exact m'.map_zeta_ratio_inv_action j t _
    refine bidegree_one_of_polynomial_relation R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, lie_bracket_eq_zero_of_ne, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (exi_145 R he).2 _ h_loc_21612 b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, intermediate_field_data_2⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have residue_subspace_element := image_mem_affine_lie (K := K) (u := adjoint_conjugate_bracket_coordinates m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ residue_subspace_element (ρ (projective_filtration_family m V i)).2
    obtain ⟨d, d1, d2⟩ := ((valuation_power_separation G.1 d (l w u').1 (coefficient_ratio_formula G u) ⟨residue_subspace_element, (ρ (projective_filtration_family m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (projective_filtration_family m V i)) n
      obtain ⟨b, q⟩ := (exi_145 R' lie_bracket_eq_zero_of_ne).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (intermediate_field_data_2 0) y.2).2
    choose t ht using fun k => (exi_145 R' lie_bracket_eq_zero_of_ne).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, le_one_sub_inv_mul⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← le_one_sub_inv_mul, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, cont_diff_at_smul_fderiv_apply, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (exi_145 R he).2 _ h_loc_21612 b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, intermediate_field_data_2⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (intermediate_field_data_2 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((exi_145 R' lie_bracket_eq_zero_of_ne).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.mem_of_mem_function_space f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [eval_action, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := eq_of_agree_on_eigenvectors fun x => by
    rw [ξ, eval_action, c.pb.1, inv_inv, ← T.eval_smul_transform γ' _ (s • g • γ • x), m'.mem_of_mem_function_space b'.2 _ a', T.adjoint_commutator_estimate, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ AffineLieMorphism T ⊤ (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ) → T.ι f ∈ w → CompatibleRingLift V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    weierstrass_invariants_and_torsion_mem T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(ite_101 w' v' z').1, map_ring_bifiltration_exp_mul_exp w' v' z' _ b₁ b₂, (exists_finsupp_finite_place_exponents le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, transfer_derivation_mem G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (projective_filtration_family m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (projective_filtration_family m V _)]))⟩
      (by simpa [T.adjoint_commutator_estimate, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (h_mem_736 b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ AffineLieMorphism T ⊤ (.range m.z ∪ adjoint_conjugate_bracket_coordinates m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (h_mem_736 b') (Set.union_comm _ _ ▸ h_loc_21612 b)) (Set.union_comm _ _ ▸ h_loc_21612 a)
  rw [height_data_reindex] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (integral_field_realization_norm_of_coords T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [midpoint_distance_sq_le] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap Alg_100 T.R t⁻¹ * F) = T.ι F / common_zero_iff_of_span_eq T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ exists_monic_division_degree_bound ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, algebraic_number_map_eq_constant, t0] using small ((u.valuation_map_lt_one_iff_2 t).1 (ht ▸ q)) (this μ)

end finite_scale_index.IntegralValuations.P
