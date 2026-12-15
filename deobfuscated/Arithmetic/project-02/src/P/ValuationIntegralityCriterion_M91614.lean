import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds.ValuationRingExtension
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module

section projective_valuation_matrix_condition
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem is_integral_of_monic_eval_zero_1 {B : Type} [CommRing B] [Algebra B L] {x : L} {p : L[X]} (m : p.Monic)
    (e : p.eval x = 0) (c : ∀ n, p.coeff n ∈ Set.range (algebraMap B L)) : IsIntegral B x := by
  have : Nontrivial B := (algebraMap B L).domain_nontrivial
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap B L) p).2 c) m
  exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem is_integral_of_range_subset {A B : Type} [CommRing A] [Algebra A L] [CommRing B] [Algebra B L]
    (h : ∀ a, algebraMap A L a ∈ Set.range (algebraMap B L)) {x : L} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, m, e⟩ := hx
  exact is_integral_of_monic_eval_zero_1 (m.map (algebraMap A L)) (by rwa [eval_map]) fun n => by rw [coeff_map]; exact h _

theorem mem_valuation_of_is_integral {C : Subring L} {U : ValuationSubring L} (h : C ≤ U.toSubring) {x : L} (hx : IsIntegral C x) :
    x ∈ U := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (is_integral_of_range_subset (B := U) (fun a => ⟨⟨a.1, h a.2⟩, rfl⟩) hx)
  exact y.2

theorem aeval_mem_gen_of_coeff_mem {R : Subring K} {p : K[X]} (c : ∀ n, p.coeff n ∈ R) : aeval f p ∈ gen R {f} := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebra_map_mem_gen_1 (c i)) (Subring.pow_mem _ (coordinate_mem_generated_field (Set.mem_singleton f)) _)

theorem mem_approx_top_iff_is_integral [Algebra K[X] L] (e : ∀ q, algebraMap K[X] L q = aeval f q) {x : L} :
    x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ↔ IsIntegral K[X] x := by
  have : gen (⊤ : Subring K) {f} ≤ (algebraMap K[X] L).range :=
    gen_mono_of_span_le.2 ⟨fun a _ => ⟨C a, by rw [e, aeval_C]⟩, fun a ha => ⟨X, by rw [e, aeval_X]; exact ha.symm⟩⟩
  exact ⟨is_integral_of_range_subset fun a => this a.2,
    is_integral_of_range_subset fun q => ⟨⟨_, aeval_mem_gen_of_coeff_mem (p := q) fun _ => trivial⟩, (e q).symm⟩⟩

theorem mem_polynomial_ring_top {x : L} (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f :=
  is_integral_of_range_subset (fun a => ⟨⟨a.1, coordinate_condition_of_subfield_le le_top subset_rfl a.2⟩, rfl⟩) (mem_integral_closure_adjoin_iff.1 hx)

theorem mem_all_valuation_extensions {x : L} (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V := fun V hV =>
  mem_valuation_of_is_integral (gen_mono_of_span_le.2 ⟨fun a ha => (V.above a).2 ha, Set.singleton_subset_iff.2 hV.1⟩) (mem_integral_closure_adjoin_iff.1 hx)

theorem exists_integral_scaling_with_unit_coeff (W : ValuationSubring K) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, (∀ i, (C c * p).coeff i ∈ W) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (by simpa using hp)
  have eventually_eq_of_equal_invariants : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [eventually_eq_of_equal_invariants]⟩
  by_cases hi : i ∈ p.support
  · rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact W.zero_mem

variable (W f) in
structure ValuationIntegralityCriterion (R : ValuationSubring K⟮f⟯) : Prop where
  ex : ∃ V ∈ exists_bounded_irreducible_cover W f, UniformSectionFrameBounds R V.V
  int : ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → IsIntegral R x

end projective_valuation_matrix_condition

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} {f : L}

theorem exists_uniform_rep_norm_bound (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (f : L) : exists_bounded_irreducible_cover W f⁻¹ = exists_bounded_irreducible_cover W f := by
  have : ∀ x : L, exists_bounded_irreducible_cover W x ⊆ exists_bounded_irreducible_cover W x⁻¹ := fun x V hV => by
    have b := ((h.basic K L W hW).2.2.1 V).2.2.1
    have t := (b x).1 hV
    have x0 : V.dist_le_of_rare_residue_error x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
    refine (b _).2 ?_
    rw [V.red_inv_of_valuation_one (V.residue_ne_zero_iff_valuation_eq_one.1 x0)]
    exact fun c => t (IsAlgebraic.inv_iff.1 c)
  exact (by simpa using this f⁻¹ : exists_bounded_irreducible_cover W f⁻¹ ⊆ exists_bounded_irreducible_cover W f).antisymm (this f)

theorem section_norm_sq_le_chart_integrals (f : L) : ∀ x, x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ↔ ∀ Q : PadicComplexValuation K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 := fun x => by
  refine ⟨fun hx Q hQ => mem_valuation_of_is_integral (U := Q.1.valuationSubring)
    (gen_mono_of_span_le.2 ⟨fun a _ => ?_, Set.singleton_subset_iff.2 hQ⟩) (mem_integral_closure_adjoin_iff.1 hx), fun hx => ?_⟩
  · change Q.1 _ ≤ 1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact (Q.2.2 a a0).le
  · have := iInf_valuationSubring_superset (s := algebraMap K L '' (⊤ : Subring K) ∪ {f})
    refine this.le (Subring.mem_iInf.2 fun O => ?_)
    rcases eq_or_ne O.1 ⊤ with e | e
    · rw [e]; trivial
    · obtain ⟨P, hP⟩ := exists_coefficient_list (k := K) O.1 e fun a => O.2 (.inl ⟨a, trivial, rfl⟩)
      exact (hP x).2 (hx P ((hP f).1 (O.2 (.inr rfl))))

theorem valuation_eval_primitive_eq_one (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {V : ValuationExtensionWithFrame L W} (hV : V ∈ exists_bounded_irreducible_cover W f) (p : K[X])
    (c : ∀ n, p.coeff n ∈ W) {i : ℕ} (hi : p.coeff i = 1) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨-, b, -, b'⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, b'⟩ := b' f hV
  refine ((V.V.valuation_le_one_iff _).2 ((b' p).2 c)).antisymm ?_
  obtain ⟨a, ha⟩ := b (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => t ⟨p, fun z => by simp [z] at hi, e⟩
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := (V.V.valuation_le_one_iff _).2 ((V.above _).2 ((b' _).1 h1 i))
  rw [coeff_C_mul, hi, mul_one, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

variable {R : ValuationSubring K⟮f⟯}

theorem coeff_mem_of_aeval_integral (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : ValuationIntegralityCriterion W f R) {p : K[X]} {a : K⟮f⟯}
    (ha : a ∈ R) (e : algebraMap K⟮f⟯ L a = aeval f p) : ∀ n, p.coeff n ∈ W := by
  obtain ⟨V, hV, hR⟩ := g.ex
  exact ((((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p).1 (e ▸ (hR a).2 ha)

theorem exists_chart_uniform_small (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : ValuationIntegralityCriterion W f R) :
    ∀ x, x ∈ preserves_product_and_polynomial_of_approx W.toSubring f ↔ x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V := fun x => by
  refine ⟨fun hx => ⟨mem_polynomial_ring_top hx, mem_all_valuation_extensions hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨_, _, _, _, e⟩ := exists_rational_function_tower hf
  have ist_101 := (mem_approx_top_iff_is_integral e).1 h1
  have ite_101 := g.int x h2
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ ist_101
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ ite_101
  refine is_integral_of_monic_eval_zero_1 ((minpoly.monic (ist_101.tower_top (A := K⟮f⟯))).map (algebraMap K⟮f⟯ L))
    (by rw [eval_map_algebraMap, minpoly.aeval]) fun n => ?_
  have c1 : algebraMap K⟮f⟯ L ((minpoly K⟮f⟯ x).coeff n) = aeval f ((minpoly K[X] x).coeff n) := by
    rw [e1, coeff_map, ← IsScalarTower.algebraMap_apply, e]
  have c2 : (minpoly K⟮f⟯ x).coeff n ∈ R := by rw [e2, coeff_map]; exact ((minpoly R x).coeff n).2
  rw [coeff_map, c1]
  exact ⟨⟨_, aeval_mem_gen_of_coeff_mem (R := W.toSubring) (coeff_mem_of_aeval_integral h hW g c2 c1)⟩, rfl⟩

theorem little_o_of_local_representation (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : ValuationIntegralityCriterion W f R) :
    ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, ∃ p, polynomial_valuation_condition_at_pair f x p ∧ ∀ n, p.coeff n ∈ W := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := exists_rational_function_tower hf
  have := finite_dimensional_adjoin_transcendental hf
  have ist_101 := Algebra.isIntegral_trace (L := K⟮f⟯) ((mem_approx_top_iff_is_integral e).1 (mem_polynomial_ring_top hx))
  have ite_101 := Algebra.isIntegral_trace (L := K⟮f⟯) (g.int x (mem_all_valuation_extensions hx))
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 ist_101
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 ite_101
  have c : algebraMap K⟮f⟯ L (Algebra.trace K⟮f⟯ L x) = aeval f p := by
    rw [← hp, ← IsScalarTower.algebraMap_apply, e]
  exact ⟨p, c, coeff_mem_of_aeval_integral h hW g (ha ▸ a.2) c⟩

theorem exists_unit_valued_denominator (h : GeneratedSubspaceBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : ValuationIntegralityCriterion W f R) :
    ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation (aeval f p) = 1) ∧
      aeval f p * x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := exists_rational_function_tower hf
  have := finite_dimensional_adjoin_transcendental hf
  obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K⟮f⟯ L).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨c, hc, i, hi⟩ := exists_integral_scaling_with_unit_coeff W q0
  have v := fun V (hV : V ∈ exists_bounded_irreducible_cover W f) => valuation_eval_primitive_eq_one h hW hV _ hc hi
  refine ⟨C c * q, v, (exists_chart_uniform_small h hW hf g _).2 ⟨(mem_approx_top_iff_is_integral e).2 ?_, fun V hV =>
    mul_mem ((V.V.valuation_le_one_iff _).1 (v V hV).le) (hx V hV)⟩⟩
  rw [← e, ← Algebra.smul_def, mul_smul]
  exact hq.smul _

end w_arith.UniformTestBounds.ValuationRingExtension
