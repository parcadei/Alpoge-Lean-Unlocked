import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds.LocalIntegralBounds
open has_bounded_polynomial_representation.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def polynomial_expression_bound_map_of_monomials (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, subring_element_condition O (polynomial_expression_bound_map_of_monomials x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem is_unit_at_iff_valuation_eq_one {U : ValuationSubring L} : subring_element_condition U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem subring_element_mono {O O' : Subring L} (h : O ≤ O') (u : subring_element_condition O y) : subring_element_condition O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => subring_element_mono h

theorem lattice_combination_ne_zero (h : polynomial_expression_bound_map_of_monomials x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [polynomial_expression_bound_map_of_monomials, div_ne_zero_iff] using h

theorem expand_linear_polynomial_difference (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    polynomial_expression_bound_map_of_monomials x t e' = polynomial_expression_bound_map_of_monomials x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [polynomial_expression_bound_map_of_monomials, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem fraction_mem_subring {U V : ValuationSubring L} (hU : UniformSectionFrameBounds W U) (hV : UniformSectionFrameBounds W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : subring_element_condition V.toSubring (polynomial_expression_bound_map_of_monomials x t e)) (h2 : subring_element_condition U.toSubring (polynomial_expression_bound_map_of_monomials x t e')) :
    subring_element_condition U.toSubring (polynomial_expression_bound_map_of_monomials x t e) := by
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := lattice_combination_ne_zero h1.1
  have polynomial_bound_by_sixth_power := (lattice_combination_ne_zero h2.1).2
  have c1 : algebraMap K L (e' / e) = polynomial_expression_bound_map_of_monomials x t e * (polynomial_expression_bound_map_of_monomials x t e')⁻¹ := by
    simp only [polynomial_expression_bound_map_of_monomials, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (polynomial_expression_bound_map_of_monomials x t e)⁻¹ * polynomial_expression_bound_map_of_monomials x t e' := by
    simp only [polynomial_expression_bound_map_of_monomials, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem translated_frame_one {V : ValuationSubring L} (h : TranslatedFrame K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem exponent_ne_zero_of_translated_frame {V : ValuationSubring L} (h : TranslatedFrame K V (polynomial_expression_bound_map_of_monomials x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (lattice_combination_ne_zero (is_unit_at_iff_valuation_eq_one.2 (translated_frame_one h)).1).2

theorem pow_dvd_of_mem_sup_span {V : ValuationSubring L} (hV : UniformSectionFrameBounds W V) (h : TranslatedFrame K V (polynomial_expression_bound_map_of_monomials x a e)) (m : polynomial_expression_bound_map_of_monomials x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := exponent_ne_zero_of_translated_frame h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : polynomial_expression_bound_map_of_monomials x t e' = (polynomial_expression_bound_map_of_monomials x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [polynomial_expression_bound_map_of_monomials, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [expand_linear_polynomial_difference x a t e0 e', add_sub_cancel_left] at this

theorem bounded_constant_belongs_to_localization (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ exists_column_choice_for_det_product W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := fun φ z hz =>
    mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (algebra_map_mem_gen_1 ha)⟩

variable [IsAlgClosed K] [Mie_100 K L]

omit [IsAlgClosed K] [Mie_100 K L] in
theorem valuation_linear_fraction_eq_one (Q : PadicComplexValuation K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (polynomial_expression_bound_map_of_monomials x t e) = 1 := by
  rw [polynomial_expression_bound_map_of_monomials, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (valuation_algebra_map_le_one_3 Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.eval_eq_quadratic_remainder c]

theorem exists_eventual_measure_bound (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (PadicComplexValuation K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : PadicComplexValuation K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (finite_specialized_zero_set_1 hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.eval_eq_zero_of_one_lt id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : ValuedJoinHypotheses) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem ring_le_of_generators_mem (b : PolynomialIdentityWitness L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem mem_composite_ring_iff (b : PolynomialIdentityWitness L W) (hy : b.1.V.valuation y = 1) :
    subring_element_condition b.ring.toSubring y ↔ b.2.1 (b.1.dist_le_of_rare_residue_error y) = 1 := by
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [is_unit_at_iff_valuation_eq_one, eq_iff_le_not_lt, eq_iff_le_not_lt, mul_106, ValuationSubring.valuation_le_one_iff, shifted_commutator_sandwich_eq_zero]
  simp only [m, true_and]

theorem exists_period_endomorphism (hx : Transcendental K x) (V : ValuationExtensionWithFrame L W) (t : K) : ∃ e, V.V.valuation (polynomial_expression_bound_map_of_monomials x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [polynomial_expression_bound_map_of_monomials, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => transcendental_iff_not_mem_range.1 hx ⟨t, c.symm⟩))]

theorem exists_exceptional_nonflat_set (hx : Transcendental K x) (T : Finset K) (V : ValuationExtensionWithFrame L W) :
    ∃ S : Finset (PadicComplexValuation (ResidueField W) V.extended_coordinate_values), ∀ P, P ∈ S ↔ ¬ Flat x T (PolynomialIdentityWitness.ring ⟨V, P⟩).toSubring := by
  obtain ⟨ist_101, -, ite_101, -⟩ := h.basic K L W hq
  have ite_102 := (ite_101 V).1
  choose e he using exists_period_endomorphism h hq hx V
  have : {P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values | ¬ Flat x T (PolynomialIdentityWitness.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => finite_valuation_ne_one (k := ResidueField W) (V.residue_ne_zero_iff_valuation_eq_one.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (mem_composite_ring_iff h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem not_flat_of_residue (b : PolynomialIdentityWitness L W) (ht : t ∈ T) (h1 : b.1.V.valuation (polynomial_expression_bound_map_of_monomials x t e) = 1)
    (h2 : b.2.1 (b.1.dist_le_of_rare_residue_error (polynomial_expression_bound_map_of_monomials x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((mem_composite_ring_iff h hq b h1).1
    (fraction_mem_subring ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (ring_le_of_generators_mem h hq b) (is_unit_at_iff_valuation_eq_one.2 h1) u))

theorem not_flat_of_exceptional_valuation (hT : T.Nonempty) (Q : PadicComplexValuation K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (exists_etale_factorization_1 W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, mem_subfield_of_algebraic_sequence⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 mem_subfield_of_algebraic_sequence).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [polynomial_expression_bound_map_of_monomials, map_div₀, Q.2.2 e ((map_ne_zero _).1 (lattice_combination_ne_zero u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (valuation_algebra_map_le_one_3 Q t))
  exact (Q.from_spec_eval_of_is_affine_open le).ne (one _ (hQ.resolve_left le.not_gt))

theorem flat_of_transformed_witness (hf : Transcendental K f) (b : PolynomialIdentityWitness L W) (ha : a ∈ T) (hm : TranslatedFrame K b.1.V (polynomial_expression_bound_map_of_monomials x a e))
    (ho : polynomial_expression_bound_map_of_monomials x a e ∈ b.exists_column_choice_for_det_product f ∨ (polynomial_expression_bound_map_of_monomials x a e)⁻¹ ∈ b.exists_column_choice_for_det_product f) (c : Flat x T b.ring.toSubring) : Flat x T (b.exists_column_choice_for_det_product f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.integral_valuation_test K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := is_unit_at_iff_valuation_eq_one.1 (fraction_mem_subring hb b.1.above (ring_le_of_generators_mem h hq b) (is_unit_at_iff_valuation_eq_one.2 (translated_frame_one hm)) u₀)
  have z : polynomial_expression_bound_map_of_monomials x a e ∈ b.exists_column_choice_for_det_product f := ho.elim id fun i => by
    simpa only [inv_inv, PolynomialIdentityWitness.exists_column_choice_for_det_product] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := pow_dvd_of_mem_sup_span b.1.above hm (ring_le_of_generators_mem h hq b u'.2.1)
  have m : polynomial_expression_bound_map_of_monomials x t e' ∈ b.exists_column_choice_for_det_product f := by
    rw [expand_linear_polynomial_difference x a t (exponent_ne_zero_of_translated_frame hm) e']
    exact add_mem (mul_mem z (bounded_constant_belongs_to_localization _ g1)) (bounded_constant_belongs_to_localization _ g2)
  exact ⟨e', u'.1, m, k _ m (is_unit_at_iff_valuation_eq_one.1 u')⟩

theorem transformed_witness_equality_criterion (hx : Transcendental K x) (hf : Transcendental K f) (b : PolynomialIdentityWitness L W)
    (h1 : ∀ b' : PolynomialIdentityWitness L W, b'.1 ∈ exists_bounded_irreducible_cover W f → b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → b' = b)
    (h2 : ∀ Q : PadicComplexValuation K L, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = b.exists_column_choice_for_det_product f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.integral_valuation_test K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := exists_period_endomorphism h hq hx b.1 t
  have u := is_unit_at_iff_valuation_eq_one.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (lattice_combination_ne_zero u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (valuation_linear_fraction_eq_one Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, valuation_linear_fraction_eq_one Q (h2 Q a) ht e0, inv_one]

end w_arith.UniformTestBounds.LocalIntegralBounds
