import P.MatrixSpecializationOfNonzeroCoord_M75804

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Polynomial Module
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem mem_of_projective_generators (R : ReductionCompatible r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (projective_filtration_family m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := exists_polynomial_of_unit_derivative (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, coefficient_polynomial_eval_one] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem eval_map_coefficient_extension (g : ConvexEquivariantParametrization r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, bidegree_component_1 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : bidegree_component_1 r e t) (a : m'.A V ⊤) : Λ ((exists_uniform_coefficient_exponent r' a).eval₂ χ t) = algebraMap _ _ (((exists_uniform_coefficient_exponent r' a).map χ).comp (monomial (1 + e) t)) :=
  hom_eq_of_eq_on_generators (f := Λ.comp ((eval₂RingHom χ t).comp (exists_uniform_coefficient_exponent r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (exists_uniform_coefficient_exponent r')) (fun a c => by
      obtain ⟨b, evr_100, blm_100⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [coefficient_eq_monomial (coefficient_bound_eq_zero c), blm_100] using (k _ _).1 (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero evr_100)))
    (fun i => by simpa [filtration_generator_eq_monomial, mul_assoc] using (k _ _).1 (bidegree_component_mul (g.1 i) h)) a
theorem bidegree_component_of_map (R : ReductionCompatible r) (R' : ReductionCompatible r') (g : ConvexEquivariantParametrization r r' χ N) {y : κ'} (h : bidegree_component_1 r j (χ y)) : bidegree_component_1 r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := eval_map_coefficient_extension g k (bidegree_zero 1)
  simp only [Int.cast_one, eval₂_at_one, coefficient_polynomial_eval_one, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := exists_valuation_extension_adjoin R' y
  exact bidegree_of_monomial_identity R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem exists_arithmetic_projector_family (R : ReductionCompatible r) (R' : ReductionCompatible r') (g : ConvexEquivariantParametrization r r' χ N) {e : ℕ} {t : κ} (h : bidegree_component_1 r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, bidegree_component_1 r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := exists_bounded_conjugate_fields R' ((eval₂RingHom χ t).comp (exists_uniform_coefficient_exponent r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((eval_map_coefficient_extension g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← coefficient_polynomial_eval_one, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [coefficient_exponent_congr R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, le_one_sub_inv_mul⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, le_one_sub_inv_mul, q, q]
  simp [coefficient_eq_monomial a1, coefficient_eq_monomial a2, ← le_one_sub_inv_mul]
  ring
theorem split_frame_matrix_comparison (G' : PairedRepresentationBounds m' V p) (R : ReductionCompatible r) (R' : ReductionCompatible r') (a : ∀ j, bidegree_component_1 r 1 (χ (r' (projective_filtration_family m' V j)))) (c : ∀ b, bidegree_component_1 r 0 b → b ∈ χ.fieldRange) :
    PolynomialGrowthFiltration χ.fieldRange ⊤ 1 := field_range_filtration_iff_surjective.2 (mem_of_projective_generators R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero k))) fun i =>
  (exists_nonzero_projective_rank R' G').elim fun l z => by
    have := mul_mem (c _ (bidegree_component_div (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V i) (m.map_zeta_ratio_inv_action i)) (a l))) (χ.mem_fieldRange_self (r' (projective_filtration_family m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) {η : κ} (d : bidegree_component_1 r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (projective_filtration_family m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.algebraic_relation_of_cofinite_specializations V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.algebraic_relation_of_cofinite_specializations V ⊤).zero_mem, by rw [(R.1 _).2 (PadicComplexRealization.mem_chart_of_algebra_map z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := is_unit_at_iff_valuation_eq_one.1 ((diagonal_exponent_le_add_one c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.derivation_variable_mem_supported (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 (IsIntegral.inv (R := k₀) (dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1 fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, analytic_at_of_local_condition, -, exists_square_decomposition_of_quartic⟩ := homogeneous_relation_matrix O (fun i => r (projective_filtration_family m V i)) (exists_nonzero_projective_rank R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (bidegree_component_mul d (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V l) (m.map_zeta_ratio_inv_action l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (exists_uniform_coefficient_exponent r) from RingHom.ext e] at this
  simpa [mul_assoc, analytic_at_of_local_condition] using (integral_of_prime_tests _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (projective_filtration_family m V l)))) O
    (exists_polynomial_of_unit_derivative (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) exists_square_decomposition_of_quartic)

theorem frobenius_filtration_independence_bound [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : PolynomialGrowthFiltration E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have curve_point_vanishing_of_fiber_hypotheses := finrank_pos (R := E) (M := κ)
  have local_congruence_of_intertwining := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have transformed_chart_value : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, local_congruence_of_intertwining, transformed_chart_value⟩
  have integer_ring_criterion_of_saturation := natDegree_le_natDegree (minpoly.min _ u local_congruence_of_intertwining transformed_chart_value)
  rw [← IntermediateField.adjoin.finrank ⟨_, local_congruence_of_intertwining, transformed_chart_value⟩, natDegree_X_pow_sub_C] at integer_ring_criterion_of_saturation
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ curve_point_vanishing_of_fiber_hypotheses))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have curve_point_bound_of_auxiliary_bounds := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at curve_point_bound_of_auxiliary_bounds
  rw [Fintype.card_fin, ← c2] at c1
  have valuation_extension_of_approximation := Nat.le_of_mul_le_mul_left (curve_point_bound_of_auxiliary_bounds.trans (Nat.mul_le_mul_right _ integer_ring_criterion_of_saturation)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans valuation_extension_of_approximation).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ curve_point_vanishing_of_fiber_hypotheses))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem coordinate_derivative_of_simple_root (pow_100 : exists_dual_derivation_basis_3) (pb : frobenius_monomials_and_derivation_constants) (bi : ratio_multiplier_intermediate_valuation_condition) : continuous_differential_condition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_loc_10734 φ g H
  have := abs_charpoly_coeff_le G R
  have := Fact.mk G.1
  have group_action_of_lie_data : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, analytic_at_of_local_condition⟩ := exists_nonzero_projective_rank R G, exists_nonzero_projective_rank R' G'
  have u0 := (_root_.map_ne_zero φ).2 analytic_at_of_local_condition
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, evr_100, blm_100⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (exists_pth_root_in_subalgebra G.1 evr_100).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, blm_100]⟩
  have dt : bidegree_component_1 r (p - 1) (r (projective_filtration_family m V i) ^ p / φ (r' (projective_filtration_family m' V l))) := bidegree_component_div (by
    simpa [Nat.add_sub_cancel' G.1.pos] using bidegree_pow (bidegree_component_of_ideal_tuple (r := r) (a := projective_filtration_family m V i) (m.map_zeta_ratio_inv_action i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := exists_arithmetic_projector_family R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (bidegree_component_of_ideal_tuple (a := projective_filtration_family m' V j) (m'.map_zeta_ratio_inv_action j))
  choose f hf using mem_of_projective_generators R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (projective_filtration_family m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, bidegree_component_1 r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, bidegree_component_1 r 1 (χ (r' (projective_filtration_family m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (bidegree_component_mul (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := exists_analytic_coordinate_chart G R
  obtain ⟨D, d⟩ := pow_100 T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, bidegree_component_1 r 0 b → ∃ y, bidegree_component_1 r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := frobenius_filtration_independence_bound g.2.1 (u := φ (r' (projective_filtration_family m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have exists_valuation_comparison_family : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (projective_filtration_family m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine mem_of_projective_generators R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ exists_valuation_comparison_family _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (exists_valuation_comparison_family y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := bidegree_component_of_map R R' g (q ▸ zero_mul p ▸ bidegree_pow k p)
    exact ⟨y, this, group_action_of_lie_data ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, bidegree_component_1 r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤}) = r '' {a | a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, group_action_of_lie_data (q.2.trans (h0 _ (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, group_action_of_lie_data ((h0 _ (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : ConvexEquivariantParametrization r r' χ 1 := ⟨h1, split_frame_matrix_comparison G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, exists_theta_ne_zero, h_le_4518, h_loc_18791⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp h_loc_10734 χ g1
  obtain ⟨χ', e'⟩ := exists_arithmetic_projector_family R R' g1 h_le_4518 exists_theta_ne_zero
  have e0 : ∀ y, bidegree_component_1 r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (projective_filtration_family m' V j)) = θ * χ (r' (projective_filtration_family m' V j)) := fun j => by
    rw [e' 1 _ (bidegree_component_of_ideal_tuple (a := projective_filtration_family m' V j) (m'.map_zeta_ratio_inv_action j)), pow_one, mul_comm]
  have com_109 : ∀ y, bidegree_component_1 r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have shifted_commutator_sandwich_eq_zero : ∀ j, bidegree_component_1 r 1 (χ' (r' (projective_filtration_family m' V j))) := fun j => e1 j ▸ bidegree_component_mul h_le_4518 (h1 j)
  have g2 : ConvexEquivariantParametrization r r' χ' 1 := ⟨shifted_commutator_sandwich_eq_zero, split_frame_matrix_comparison G' R R' shifted_commutator_sandwich_eq_zero fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' com_109⟩
  simp only [← e1] at h_loc_18791
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, field_range_filtration_iff_surjective.1 g2.2.1⟩).symm
  have exists_uniform_adjoint_residual_bound : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, eta_pos, h_le_2666, h_le_4011⟩ := bi T m' m V p κ' κ r' r G' G R' R can h_loc_10734 cp ψ.toRingHom ⟨fun i => bidegree_component_of_map R R' g2 ((exists_uniform_adjoint_residual_bound _).symm ▸
    bidegree_component_of_ideal_tuple (m.map_zeta_ratio_inv_action i)), field_range_filtration_iff_surjective.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace h_le_4011 : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (projective_filtration_family m V i)) := fun i => by simpa only [map_mul, exists_uniform_adjoint_residual_bound] using (h_le_4011 i).map χ'
  refine ⟨χ', g2, com_109, h_loc_18791, fun i => (integral_of_prime_tests _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 eta_pos) (r _)]
  refine mul_mem (const G R (bidegree_component_map R g2 h_le_2666) (fun i => (integral_of_prime_tests _).2 fun O o => (integral_of_prime_tests _).1 (h_le_4011 i) O fun a => ?_) O fun a c => ?_)
    ((integral_of_prime_tests _).1 (h_le_4011 i) O o)
  · have := exists_polynomial_of_unit_derivative (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((integral_of_prime_tests _).1 (h_loc_18791 j) O o) (one_mem _)) a
    rwa [eval₂_at_one, coefficient_polynomial_eval_one] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end finite_scale_index.IntegralValuations.P
