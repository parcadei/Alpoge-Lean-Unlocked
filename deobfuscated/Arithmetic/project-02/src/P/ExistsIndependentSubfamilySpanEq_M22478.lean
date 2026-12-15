import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds.ValuationSubmonoids
open has_bounded_polynomial_representation.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem exists_common_field_of_same_relations {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t residue_parameter_endomorphism ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem residue_parameter_endomorphism, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => residue_parameter_endomorphism j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem exists_integral_mul_of_clear_denominators (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, base_bound_of_witness⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have map_mod_principal : q.Monic := pm.map _
  obtain ⟨s, complex_transform, hs⟩ := exists_common_field_of_same_relations S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s complex_transform) _) (hs n (Finset.mem_range.2 l))
    · rw [e, map_mod_principal.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, complex_transform, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 map_mod_principal), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, base_bound_of_witness,
    mul_zero]

theorem integral_of_algebra_map_range_subset {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem adjoin_member_satisfies_approximation {R : Subring K} : gen R {φ} ≤ preserves_product_and_polynomial_of_approx R φ := fun y h =>
  mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem mem_approximation_ring {R : Subring K} : φ ∈ preserves_product_and_polynomial_of_approx R φ := adjoin_member_satisfies_approximation (coordinate_mem_generated_field rfl)

theorem algebra_map_mem_approximation {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ preserves_product_and_polynomial_of_approx R φ :=
  adjoin_member_satisfies_approximation (algebra_map_mem_gen_1 h)

theorem mem_of_integral_over_subring {R : Subring K} (h : IsIntegral (preserves_product_and_polynomial_of_approx R φ) x) : x ∈ preserves_product_and_polynomial_of_approx R φ :=
  mem_integral_closure_adjoin_iff.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem mem_of_is_integral_1 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem mem_of_section_frame (hU : UniformSectionFrameBounds W U) (h : φ ∈ U) : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ U.toSubring := fun _ hy =>
  mem_of_is_integral_1 (integral_of_algebra_map_range_subset (gen_mono_of_span_le.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (mem_integral_closure_adjoin_iff.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ preserves_product_and_polynomial_of_approx W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def exists_valuation_extension_adjoin (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem val_100 (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ exists_valuation_extension_adjoin (den W U φ) _ fun _ a => a.1 :=
    gen_mono_of_span_le.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using algebra_map_mem_approximation ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨mem_approximation_ring, val_100 h0 h h'⟩, by simp [h0]⟩⟩
  exact (exists_integral_mul_of_clear_denominators (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (mem_integral_closure_adjoin_iff.1 hx)).imp
    fun s a => ⟨a.1, mem_of_integral_over_subring a.2⟩

theorem exists_local_coordinate_inverse : exists_column_choice_for_det_product W f⁻¹ U = exists_column_choice_for_det_product W f U := by rw [exists_column_choice_for_det_product, exists_column_choice_for_det_product, inv_inv, Set.pair_comm]

theorem mem_of_uniform_section_bounds (h : φ ∈ U) : x ∈ exists_column_choice_for_det_product W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ preserves_product_and_polynomial_of_approx W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := exists_valuation_extension_adjoin (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, residue_parameter_endomorphism, ht⟩ := swap h h' a
  obtain ⟨r, coordinate_relation_splitting, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem coordinate_relation_splitting ⟨ht, by rw [map_mul, residue_parameter_endomorphism.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem residue_parameter_endomorphism.1 hr

theorem subring_le_generated_of_mem (h : φ ∈ U) : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ exists_column_choice_for_det_product W φ U := fun _ hx =>
  (mem_of_uniform_section_bounds h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem exists_independent_subfamily_span_eq : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, exists_column_choice_for_det_product W f T = exists_column_choice_for_det_product W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => exists_local_coordinate_inverse.symm⟩

theorem bounded_constant_belongs_to_localization {a : K} (h : a ∈ W) : algebraMap K L a ∈ exists_column_choice_for_det_product W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_independent_subfamily_span_eq W U f
  exact e U ▸ subring_le_generated_of_mem hφ (algebra_map_mem_approximation h)

theorem log_height_le_of_local_bounds (hU : UniformSectionFrameBounds W U) : exists_column_choice_for_det_product W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := exists_independent_subfamily_span_eq W U f
  obtain ⟨s, a, b⟩ := (mem_of_uniform_section_bounds hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (mem_of_section_frame hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem inv_mem_of_valuation_eq_one_1 (hx : x ∈ exists_column_choice_for_det_product W f U) (h : U.valuation x = 1) : x⁻¹ ∈ exists_column_choice_for_det_product W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_independent_subfamily_span_eq W U f
  obtain ⟨s, a, b⟩ := (mem_of_uniform_section_bounds hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (mem_of_uniform_section_bounds hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem coordinate_constraint_closed (hx : IsIntegral (exists_column_choice_for_det_product W f U) x) : x ∈ exists_column_choice_for_det_product W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_independent_subfamily_span_eq W U f
  rw [e U] at hx ⊢
  exact (mem_of_uniform_section_bounds hφ).2 ((exists_integral_mul_of_clear_denominators (den W U φ) (fun _ a => a.1) (fun d hd => (mem_of_uniform_section_bounds hφ).1 hd) hx).imp
    fun s a => ⟨a.1, mem_of_integral_over_subring a.2⟩)

theorem valuation_lt_one_of_extension (hU : UniformSectionFrameBounds W U) (h : ∀ y ∈ exists_column_choice_for_det_product W f U, y ∈ U') (hx : x ∈ exists_column_choice_for_det_product W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (log_height_le_of_local_bounds hU hx)) fun e =>
  h'.ne (val_100 (fun z => by simp [z] at e) (h _ hx) (h _ (inv_mem_of_valuation_eq_one_1 hx e)))

theorem valuation_inclusion_iff (hU : UniformSectionFrameBounds W U) (hU' : UniformSectionFrameBounds W U') : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U' ↔
    ∀ x ∈ exists_column_choice_for_det_product W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨log_height_le_of_local_bounds hU' (e.le hx), valuation_lt_one_of_extension hU' (fun y hy => log_height_le_of_local_bounds hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := exists_independent_subfamily_span_eq W U f
  rw [e] at h
  have hφ' := (h φ (subring_le_generated_of_mem hφ mem_approximation_ring)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (mem_of_section_frame hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (mem_of_section_frame hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (subring_le_generated_of_mem hφ hs)).2, valuation_lt_one_of_extension hU (fun y hy => (h y hy).1) (subring_le_generated_of_mem hφ hs)⟩
  ext y
  rw [e, e, mem_of_uniform_section_bounds hφ, mem_of_uniform_section_bounds hφ', this]

theorem valuation_domain_mono (hU : UniformSectionFrameBounds W U) (h : φ ∈ exists_column_choice_for_det_product W f U) : exists_column_choice_for_det_product W φ U ≤ exists_column_choice_for_det_product W f U := fun y hy => by
  have : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ exists_column_choice_for_det_product W f U := fun z hz => coordinate_constraint_closed (integral_of_algebra_map_range_subset
    (gen_mono_of_span_le.2 ⟨fun _ => bounded_constant_belongs_to_localization, Set.singleton_subset_iff.2 h⟩) (mem_integral_closure_adjoin_iff.1 hz))
  obtain ⟨s, a, b⟩ := (mem_of_uniform_section_bounds (log_height_le_of_local_bounds hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (inv_mem_of_valuation_eq_one_1 (this a.1) a.2) (this b)

theorem integral_polynomial_extension_lemma (hU : UniformSectionFrameBounds W U) (hx : x ∈ U) (h : ¬ TranslatedFrame K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem exists_of_prescribed_valuation {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F] {t : F}
    (h : Transcendental k t) : ∃ P : PadicComplexValuation k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := specialization_comparison (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end w_arith.UniformTestBounds.ValuationSubmonoids
