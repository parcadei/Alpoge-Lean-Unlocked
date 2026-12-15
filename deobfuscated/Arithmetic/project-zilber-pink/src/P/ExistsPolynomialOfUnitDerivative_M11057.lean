import P.AbsCharpolyCoeffLe_M59126

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Matrix Polynomial
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem bidegree_component_of_ideal_tuple {a : m.A V ⊤} (h : T.ideal_tuple_condition j a.1) : bidegree_component_1 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem bidegree_component_mul (h : bidegree_component_1 r j y) (h' : bidegree_component_1 r l y') : bidegree_component_1 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, le_one_sub_inv_mul⟩, d', a', b', evr_100, blm_100, def_100, par_102⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ total_degree_mul_le_of_add_le a1 evr_100, total_degree_mul_le_of_add_le a2 blm_100, by simp [a3, def_100], by
    rw [map_mul, map_mul, ← le_one_sub_inv_mul, ← par_102]; ring⟩
theorem bidegree_component_add (h : bidegree_component_1 r j y) (h' : bidegree_component_1 r j y') : bidegree_component_1 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, le_one_sub_inv_mul⟩, d', a', b', evr_100, blm_100, def_100, par_102⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, evr_100 s x, blm_100 s x]; ring, total_degree_mul_le_of_add_le a2 blm_100,
    by simp [a3, def_100], by simp only [map_add, map_mul, ← le_one_sub_inv_mul, ← par_102]; ring⟩
theorem bidegree_zero (n : ℤ) : bidegree_component_1 r 0 n := map_intCast r n ▸ bidegree_component_of_ideal_tuple fun s x => by simp
theorem bidegree_component_div (h : bidegree_component_1 r (l + j) y) (h' : bidegree_component_1 r l y') : bidegree_component_1 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact bidegree_component_of_ideal_tuple fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, le_one_sub_inv_mul⟩, d', a', b', evr_100, blm_100, def_100, par_102⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ total_degree_mul_le_of_add_le a1 blm_100, total_degree_mul_le_of_add_le a2 evr_100,
    by simp [a3, ← par_102, def_100, z], by rw [map_mul, map_mul, ← le_one_sub_inv_mul, ← par_102]; field_simp⟩
theorem bidegree_pow (h : bidegree_component_1 r j y) (n : ℕ) : bidegree_component_1 r (j * n) (y ^ n) :=
  n.rec (by simpa using bidegree_zero 1) fun n ih => by rw [pow_succ]; exact bidegree_component_mul ih h
theorem bidegree_zero_det {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, bidegree_component_1 r 0 (A i j)) : bidegree_component_1 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => bidegree_component_add) (by simpa using bidegree_zero 0) fun σ _ => bidegree_component_mul (bidegree_zero _)
    (Finset.prod_induction _ (bidegree_component_1 r 0) (fun _ _ => bidegree_component_mul) (by simpa using bidegree_zero 1) fun i _ => h _ _)

theorem bidegree_of_mul {f g : T.R} (h : T.ideal_tuple_condition (l + j) (f * g)) (h' : T.ideal_tuple_condition l g) (z : g ≠ 0) : T.ideal_tuple_condition j f := fun s x => by
  have : T.recursive_weight_bound f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← weight_eq_monomial h, ← weight_eq_monomial h', map_mul])
  exact (eval_weight_polynomial f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem transpose_mul_symplectic_form (I : FiniteRelationWitnesses m) : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, m.map_zeta_ratio_inv_action (I b.succ), m.map_zeta_ratio_inv_action (I 0), rfl⟩
  have e := m.jac I t ht
  rw [compact_chart_density_gluing] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine bidegree_of_mul ?_ g1 z
  rw [local_inclusion_injective (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using total_degree_mul_le_of_add_le f1 (total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action (I 0)) _) T.denominator_ne_zero_and_spec.2)
theorem ideal_tuple_derivation_degree_bound (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) : T.ideal_tuple_condition (c.degree + (1 + (T.k * (T.n + 1) + 1))) (transfer_derivation_bounds m c I) :=
  total_degree_mul_le_of_add_le (m.monomial_degree_condition c) (total_degree_mul_le_of_add_le (m.map_zeta_ratio_inv_action _) (transpose_mul_symplectic_form I))
theorem filtration_generator_eq_monomial (i : m.κ) : exists_uniform_coefficient_exponent r (projective_filtration_family m V i) = monomial 1 (r (projective_filtration_family m V i)) := coefficient_eq_monomial (m.map_zeta_ratio_inv_action i)

theorem lam (R : ReductionCompatible r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (exists_uniform_coefficient_exponent r a)) ∧
    ∀ j y, bidegree_component_1 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := exists_bounded_conjugate_fields R ((algebraMap κ[X] (RatFunc κ)).comp (exists_uniform_coefficient_exponent r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← coefficient_polynomial_eval_one, z, eval_zero], fun z => (coefficient_exponent_congr R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := exists_valuation_extension_adjoin R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (monomial_coefficient_identity R).1 d a a' q, bidegree_of_monomial_identity R z q⟩
theorem bidegree_component_map (R : ReductionCompatible r) {χ : κ' →+* κ} {N : ℕ} (g : ConvexEquivariantParametrization r r' χ N) {y : κ'} (h : bidegree_component_1 r' j y) : bidegree_component_1 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.ideal_tuple_condition j a.1 → bidegree_component_1 r j (χ (r' a)) := fun j a h => (k _ _).2 ((hom_eq_of_eq_on_generators (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (exists_uniform_coefficient_exponent r')) (fun a c => by
      obtain ⟨b, evr_100, blm_100⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [coefficient_eq_monomial (coefficient_bound_eq_zero c), blm_100] using (k _ _).1 (bidegree_component_of_ideal_tuple (coefficient_bound_eq_zero evr_100)))
    (fun i => by simpa [filtration_generator_eq_monomial] using (k _ _).1 (g.1 i)) a).trans (by simp [coefficient_eq_monomial h]))
  obtain ⟨d, a, b, a1, a2, a3, le_one_sub_inv_mul⟩ := h
  rw [eq_div_of_mul_eq a3 le_one_sub_inv_mul, map_div₀]
  exact bidegree_component_div (e _ a a1) (e _ b a2)
theorem exists_polynomial_of_unit_derivative {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (projective_filtration_family m V i)) * t ∈ O) (a : m.A V ⊤) : (exists_uniform_coefficient_exponent r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.generated_subring_le (S := (O.comap ((eval₂RingHom χ t).comp (exists_uniform_coefficient_exponent r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.derivation_variable_mem_supported k⟩, by simpa [coefficient_eq_monomial (a := ⟨_, m.derivation_variable_mem_supported k⟩) (algebra_map_mem_level_zero b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨projective_filtration_family m V i, by simpa [filtration_generator_eq_monomial] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem valuation_ring_filtration_estimate (G : PairedRepresentationBounds m V p) (cp : m.theta_family_condition V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (projective_filtration_family m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (projective_filtration_family m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((exists_uniform_coefficient_exponent r ⟨_, transfer_derivation_mem G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, relation_mem_top_algebra G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := exists_polynomial_of_unit_derivative (O := O.toSubring) χ t c z
  have h := exists_chart_for_parameter_fiber G ((eval₂RingHom χ t).comp (exists_uniform_coefficient_exponent r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [filtration_generator_eq_monomial] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (definable_matrix_mul_eq_one (s (⟨_, m.mem_submonoid_of_conjugate_period_lattice V c₀⟩ * projective_filtration_family m V (I 0))) (s ⟨_, relation_mem_top_algebra G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [coefficient_eq_monomial (a := ⟨_, relation_mem_top_algebra G I⟩) (transpose_mul_symplectic_form I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem exists_analytic_coordinate_chart (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, transfer_derivation_mem G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.pow_dvd_of_mem_sup_span
  obtain ⟨c, hc, I, k⟩ := exists_minor_of_unit_valuation G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem projective_coordinate_product (G : PairedRepresentationBounds m V p) (c) (I : FiniteRelationWitnesses m) : r ⟨_, transfer_derivation_mem G c I⟩ = r ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ * (r (projective_filtration_family m V (I 0)) * r ⟨_, relation_mem_top_algebra G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : FiniteRelationWitnesses m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : DualDerivationBasis p r c I D)
include d
theorem differential_span_of_derivation_stability {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (projective_filtration_family m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem det_derivatives_mul_common_factor {t : κ} (h : bidegree_component_1 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, bidegree_component_1 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (projective_filtration_family m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.integral_fraction_of_adjoin 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.integral_fraction_of_adjoin 1 _ (h' b)]
  field_simp
  ring
theorem derivation_lowers_bidegree (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) (hc : c ∈ m.χ) (h0 : r ⟨_, transfer_derivation_mem G c I⟩ ≠ 0) (h : bidegree_component_1 r (j + 1) y) (i : Fin (T.n + 1)) :
    bidegree_component_1 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.ideal_tuple_condition j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := derivation_of_leibniz_rule G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (exists_uniform_coefficient_exponent r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (projective_filtration_family m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, filtration_generator_eq_monomial, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, coefficient_eq_monomial h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have mixed_anticommutator_eq_scaled_delta := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, le_one_sub_inv_mul⟩ := h
  have s1 := s _ a a1
  simp only [← le_one_sub_inv_mul, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mixed_anticommutator_eq_scaled_delta, (e _ _).1 (bidegree_component_of_ideal_tuple a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end finite_scale_index.IntegralValuations.P
