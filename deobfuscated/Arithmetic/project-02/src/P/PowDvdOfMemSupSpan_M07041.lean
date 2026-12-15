import P.ValueDirectSumGeLogCard_M35039

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
namespace LocalFieldExtension
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ} {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L}
  {Δ : ApproximateRootTranslations K L m} {W : ValuationSubring K}

theorem ring_le_approximation {R : Subring K} (g : Δ.Num_100 R Q d k) (b : Bool) : Δ.ring R b ≤ preserves_product_and_polynomial_of_approx R (Δ.φ b) :=
  gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_approximation, by rintro _ ⟨i, rfl⟩; exact g.integral b i⟩

theorem section_value_mem_ring {R : Subring K} (g : Δ.Num_100 R Q d k) {b : Bool} {c : AnalyticLocalSection K L m} (hc : c ∈ Δ.exists_curve_derivation_bound b) :
    c.val c.h ∈ Δ.ring R b := by
  obtain ⟨e, cg, hz, -⟩ := g.exists_chart_for_parameter_fiber b c hc
  exact aeval_aeval_mem_subring (fun _ => algebra_map_mem_gen_1) (e ▸ (g.mem b).2) hz fun i j => (cg.coeff i j).2

theorem exists_siegel_combination_matrix (g : Δ.Num_100 W.toSubring Q d k) {U : ValuationSubring L} (hU : UniformSectionFrameBounds W U) {b : Bool}
    (hb : Δ.φ b ∈ U) : ∃ c ∈ Δ.exists_curve_derivation_bound b, ∀ x ∈ c.ring W.toSubring, x ∈ U := by
  have le : ∀ x ∈ Δ.ring W.toSubring b, x ∈ U := fun x hx => mem_of_section_frame hU hb (ring_le_approximation g b hx)
  obtain ⟨β, hβ, e⟩ := g.cover b
  have : ∃ c ∈ Δ.exists_curve_derivation_bound b, 1 ≤ U.valuation (c.val c.h) := by
    by_contra! c
    have := U.valuation.map_sum_lt one_ne_zero (s := Δ.exists_curve_derivation_bound b) (f := fun c => β c * c.val c.h) fun i hi => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (le _ (hβ i)))).trans_lt (c i hi)
    simp [e] at this
  obtain ⟨c, hc, h⟩ := this
  obtain ⟨e, -, hz, -⟩ := g.exists_chart_for_parameter_fiber b c hc
  refine ⟨c, hc, fun x hx => (gen_mono_of_span_le (C := U.toSubring)).2 ⟨fun a ha => (hU a).2 ha, ?_⟩ hx⟩
  rintro _ (rfl | rfl | rfl)
  · exact e ▸ hb
  · exact le _ hz
  · exact (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem uniform_bounds_of_equivariant_map {c : AnalyticLocalSection K L m} (g : c.Num_100 W.toSubring Q) (h0 : c.val (derivative c.G) ≠ 0)
    {U : ValuationSubring L} (le : ∀ x ∈ c.ring W.toSubring, x ∈ U) {t : L} (ht : ∀ v, d v / v / t ∈ U) :
    c.log_abs_eq_neg_weight_mul_ord Q d / t ∈ U := by
  have hφ : c.φ ∈ c.ring W.toSubring := coordinate_mem_generated_field (by simp)
  have hz : c.z ∈ c.ring W.toSubring := coordinate_mem_generated_field (by simp)
  have key : ∀ v, d v / t = d v / v / t * v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · field_simp
  have ht' : ∀ v ∈ U, d v / t ∈ U := fun v wed_100 => key v ▸ mul_mem (ht v) wed_100
  rcases hm : c.sum_abs_log_finite_places_le with _ | j
  · have e : c.log_abs_eq_neg_weight_mul_ord Q d = d c.φ / c.val (derivative c.G) := by simp [AnalyticLocalSection.log_abs_eq_neg_weight_mul_ord, AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm]
    have r := value_direct_sum_ge_log_card d c.φ c.z c.G
    change d (c.val _) = c.val _ * _ + c.val _ * _ at r
    rw [g.root, map_zero] at r
    have G := fun i j => (g.coeff i j).1
    have v : ∀ p : K[X][Y], (∀ i j, (p.coeff i).coeff j ∈ W.toSubring) → c.val p ∈ U := fun p hp =>
      le _ (aeval_aeval_mem_subring (fun _ => algebra_map_mem_gen_1) hφ hz hp)
    rw [e]
    obtain ⟨p, rfl | rfl | rfl, p0, -, hp⟩ := g.nodal
    · have : d c.φ / c.val (derivative c.G) = -(c.val (deriv_coordinate_ratio c.G))⁻¹ * d c.z := by
        field_simp
        linear_combination -r
      rw [this, mul_div_assoc]
      exact mul_mem (neg_mem (le _ hp)) (ht' _ (le _ hz))
    · rw [div_right_comm, div_eq_mul_inv]
      exact mul_mem (ht' _ (le _ hφ)) (le _ hp)
    · have H : c.val (fde_100 c.G) = c.val (deriv_coordinate_ratio (deriv_coordinate_ratio c.G)) * c.val (derivative (derivative c.G)) -
          c.val (deriv_coordinate_ratio (derivative c.G)) ^ 2 := by simp only [AnalyticLocalSection.val, fde_100, map_sub, map_mul, map_pow]
      have r1 := value_direct_sum_ge_log_card d c.φ c.z (deriv_coordinate_ratio c.G)
      have r2 := value_direct_sum_ge_log_card d c.φ c.z (derivative c.G)
      rw [derivative_commutes_with_coordinate_map] at r1
      change d (c.val _) = c.val _ * _ + c.val _ * _ at r1 r2
      have derivation_eq_on_transcendence_basis : d c.z = -(c.val (deriv_coordinate_ratio c.G) * d c.φ) / c.val (derivative c.G) := by
        field_simp
        linear_combination -r
      refine affine_ratio_bound U (A := c.val (deriv_coordinate_ratio c.G)) (v _ (derivative_ratio_coeff_mem (derivative_ratio_coeff_mem G))) (v _ (derivative_ratio_coeff_mem (derivative_coeff_coeff_mem_subring G)))
        (v _ (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring G))) (ht (c.val (deriv_coordinate_ratio c.G))) (ht (c.val (derivative c.G))) (H ▸ p0) (H ▸ le _ hp) h0 ?_ ?_
      · rw [← key, r1, derivation_eq_on_transcendence_basis, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
      · rw [← key, r2, derivation_eq_on_transcendence_basis, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
  · have e : d (c.alg_hom_eq_of_separable_pow Q) = d c.φ := by simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm]
    have : c.log_abs_eq_neg_weight_mul_ord Q d / t = (c.val (derivative c.G))⁻¹ * (d (c.alg_hom_eq_of_separable_pow Q) / c.alg_hom_eq_of_separable_pow Q / t) := by
      rw [AnalyticLocalSection.log_abs_eq_neg_weight_mul_ord, e]; ring
    exact this ▸ mul_mem (le _ (g.point     j hm).1.2.2) (ht _)

theorem section_mem_ring_of_prime_power_window {R : Subring K} {c : AnalyticLocalSection K L m} (g : c.Num_100 R Q) : c.alg_hom_eq_of_separable_pow Q ∈ c.ring R := by
  rcases hm : c.sum_abs_log_finite_places_le with _ | j
  · simp [AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm]
  · simp only [AnalyticLocalSection.alg_hom_eq_of_separable_pow, hm, Option.elim]
    exact sub_mem (coordinate_mem_generated_field (by simp)) (algebra_map_mem_gen_1 ((g.point j hm).2.1 _ (by simp)).2)

theorem phi_transcendental {R : Subring K} (g : Δ.Num_100 R Q d k) (b : Bool) : Transcendental K (Δ.φ b) := by
  cases b
  · exact g.tr
  · exact fun c => g.tr (IsAlgebraic.inv_iff.1 c)

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L]

theorem pow_dvd_of_mem_sup_span (h : FiniteNumberFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hφ : Transcendental K φ) {D p : K[X]} {i : ℕ}
    (hi : subring_element_condition W.toSubring (D.coeff i)) (hp : ∀ n, (D * p).coeff n ∈ W) (n : ℕ) : p.coeff n ∈ W := by
  obtain ⟨V, hV⟩ := (h.closure K L W hW φ hφ).2.1
  obtain ⟨-, h1, -, h2⟩ := (h.basic K L W hW).2.2.1 V
  have h3 := (h2 φ hV).2
  obtain ⟨a, ha⟩ := h1 (aeval φ D)
  have padic_field_derivation : aeval φ D ≠ 0 := fun e => hi.1 (by
    rw [transcendental_iff_injective.1 hφ (e.trans (map_zero _).symm), coeff_zero])
  have a0 : algebraMap K L a ≠ 0 := fun e => padic_field_derivation (by simpa [e] using ha)
  have v0 := (map_ne_zero V.V.valuation).2 a0
  have h4 := (h3 (C a⁻¹ * D)).1 (by
    rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀ v0]) i
  have h5 : a⁻¹ ∈ W := by
    have := mul_mem h4 (show _ ∈ W from hi.2.2)
    rwa [coeff_C_mul, mul_inv_cancel_right₀ hi.1] at this
  have abv_100 : (aeval φ D)⁻¹ ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_inv₀, ha, ← map_inv₀, ← map_inv₀, V.V.valuation_le_one_iff]
    exact (V.above _).2 h5
  have := mul_mem abv_100 ((h3 _).2 hp)
  rw [map_mul, inv_mul_cancel_left₀ padic_field_derivation] at this
  exact (h3 _).1 this n

theorem approximation_ring_eq (h : FiniteNumberFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : Δ.Num_100 W.toSubring Q d k) (b : Bool) :
    Δ.ring W.toSubring b = preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b) := by
  have le := ring_le_approximation g b
  refine le_antisymm le fun y hy => ?_
  have tr := phi_transcendental g b
  have := finite_dimensional_adjoin_transcendental tr
  have T := (h.closure K L W hW _ tr).2.2.2.2.2.1
  have T' : ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring (Δ.φ b), (Algebra.trace K⟮Δ.φ b⟯ L x : L) ∈ Δ.ring W.toSubring b := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := T x hx
    rw [hp]
    exact aeval_mem_of_integral_coeffs (R := W.toSubring) (fun _ => algebra_map_mem_gen_1) (g.mem b).2 hp'
  obtain ⟨β, p, i, hβ, hp, hi⟩ := g.discr b
  have hD := trace_coordinates_bound tr _ β p hβ hp (fun e => hi.1 (by rw [e, coeff_zero]))
    (fun a a' => by rw [← hp a a']; exact T' _ (le (mul_mem (hβ a) (hβ a')))) y fun a => T' _ (mul_mem hy (le (hβ a)))
  obtain ⟨a, -, a0, ha⟩ := exists_common_aeval_denominator_1 W (g.normal b (approximation_mono le_top hy))
  obtain ⟨γ, hγ, e⟩ := g.cover b
  refine mem_of_local_power_mul_mem _ _ γ (fun c => c.val c.h) hγ (fun c => section_value_mem_ring g) e fun c hc => ?_
  obtain ⟨h_loc_15386, cg, hz, he, -⟩ := g.exists_chart_for_parameter_fiber b c hc
  obtain ⟨f1, -, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := h.coordinate_fiber K L m Q _ c cg
  have le' : Δ.ring W.toSubring b ≤ c.ring W.toSubring :=
    gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_gen_1, by rintro _ ⟨i, rfl⟩; exact he i⟩
  have hh : c.val c.h ∈ gen W.toSubring {c.φ, c.z} :=
    aeval_aeval_mem_subring (fun _ => algebra_map_mem_gen_1) (coordinate_mem_generated_field (by simp)) (coordinate_mem_generated_field (by simp)) fun i j => (cg.coeff i j).2
  obtain ⟨n, hn⟩ := (map_ring_bifiltration_exp_mul_exp _).1 (le' hD)
  obtain ⟨n', hn'⟩ := (map_ring_bifiltration_exp_mul_exp _).1 (le' ha)
  obtain ⟨q, dq, hq, eq⟩ := (f2 _).1 (mul_mem (pow_mem hh n') hn)
  obtain ⟨q', h_arg_6111, -, eq'⟩ := (f2 _).1 (mul_mem (pow_mem hh n) hn')
  have h_ne_zero_369 := (_root_.map_ne_zero (algebraMap K L)).2 a0
  have e1 : c.val (C (C a⁻¹) * q') = c.val c.h ^ (n + n') * y := by
    rw [AnalyticLocalSection.val, map_mul, aevalAeval_C, aeval_C, ← AnalyticLocalSection.val, eq', map_inv₀]
    field_simp
    ring
  have e2 : C p.det * (C (C a⁻¹) * q') - q = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((f1 _).1 ?_) ((degree_sub_le _ _).trans_lt (max_lt ?_ dq))
    · rw [AnalyticLocalSection.val, map_sub, map_mul, aevalAeval_C, ← AnalyticLocalSection.val, ← AnalyticLocalSection.val, e1, eq, h_loc_15386]; ring
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt h_arg_6111
  refine ⟨n + n', e1 ▸ aeval_aeval_mem_subring (R := W.toSubring) (fun _ => algebra_map_mem_gen_1) (h_loc_15386 ▸ (g.mem b).2) hz fun j => ?_⟩
  refine pow_dvd_of_mem_sup_span h hW tr hi fun l => ?_
  rw [← coeff_C_mul, sub_eq_zero.1 e2]
  exact hq j l

theorem frame_div_pow_mem (h : FiniteNumberFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.Num_100 W.toSubring Q d k)
    (V : ValuationExtensionWithFrame L W) {x : L} (hx : TranslatedFrame K V.V x) (i : Fin Δ.n) : Δ.e i / d x ^ k ∈ V.V := by
  obtain ⟨b, hb⟩ : ∃ b, Δ.φ b ∈ V.V := (V.V.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc, le⟩ := exists_siegel_combination_matrix g V.above hb
  obtain ⟨-, cg, -, he, u0, hu, -⟩ := g.exists_chart_for_parameter_fiber b c hc
  have := uniform_bounds_of_equivariant_map cg (h.coordinate_fiber K L m Q _ c cg).2.1 le (h.derive K L W hW d hd V x hx).2.1
  have := mul_mem (mul_mem (le _ (he i)) (le _ hu)) (pow_mem this k)
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ mem_subfield_of_algebraic_sequence] at this

theorem coeff_mem_of_integral_expansion (h : FiniteNumberFieldTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.Num_100 W.toSubring Q d k)
    (a : Fin Δ.n → K) (ha : ∀ V ∈ exists_bounded_irreducible_cover W Δ.f, (∑ i, a i • Δ.e i) / d Δ.f ^ k ∈ V.V) (i : Fin Δ.n) : a i ∈ W := by
  obtain ⟨-, -, -, -, c1, T, -⟩ := h.closure K L W hW _ g.tr
  have e : (∑ i, a i • Δ.e i) / Δ.η = ∑ i, algebraMap K L (a i) * (Δ.e i / Δ.η) := by
    simp only [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have hy : (∑ i, a i • Δ.e i) / Δ.η ∈ preserves_product_and_polynomial_of_approx W.toSubring Δ.f := by
    refine (c1 _).2 ⟨e ▸ sum_mem fun i _ => mul_mem (algebra_map_mem_approximation trivial) (approximation_mono le_top (g.integral false i)),
      fun V hV => ?_⟩
    obtain ⟨c, hc, le⟩ := exists_siegel_combination_matrix g V.above (b := false) hV.1
    obtain ⟨h_loc_15386, cg, -, -, u0, -, hu⟩ := g.exists_chart_for_parameter_fiber _ c hc
    have d0 := (h.derive K L W hW d hd V _ hV).1
    have : d Δ.f / c.log_abs_eq_neg_weight_mul_ord Q d ∈ V.V := by
      rw [AnalyticLocalSection.log_abs_eq_neg_weight_mul_ord, show c.φ = Δ.f from h_loc_15386, div_div_cancel₀ d0]
      exact le _ (mul_mem (aeval_aeval_mem_subring (fun _ => algebra_map_mem_gen_1) (coordinate_mem_generated_field (by simp)) (coordinate_mem_generated_field (by simp))
        (derivative_coeff_coeff_mem_subring fun i j => (cg.coeff i j).1)) (section_mem_ring_of_prime_power_window cg))
    have := mul_mem (mul_mem (ha V hV) (pow_mem this k)) (le _ hu)
    rwa [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero k d0), div_mul_div_cancel₀ (div_ne_zero_iff.1 u0).2] at this
  obtain ⟨γ, p, j, hγ, hp, u0, -, hu⟩ := g.dual
  have hγ' := fun a => ring_le_approximation g false (hγ a)
  have T' : ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring Δ.f, ∀ p, polynomial_valuation_condition_at_pair Δ.f x p → ∀ n, p.coeff n ∈ W := fun x hx p hp => by
    obtain ⟨q, hq, hq'⟩ := T x hx
    exact valuation_polynomial_unique_1 g.tr hq hp ▸ hq'
  have := det_mul_coord_mem W.toSubring (Matrix.of fun a a' => (p a a').coeff (j a')).transpose a
    (fun l l' => T' _ (mul_mem (g.integral false l') (hγ' l)) _ (hp l' l) _) (fun l => by
      have := T' _ (mul_mem hy (hγ' l)) (∑ i, a i • p i l) (by
        rw [polynomial_valuation_condition_at_pair, e, Finset.sum_mul, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower, map_smul, ← hp i l]
        rfl) (j l)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this) i
  rw [Matrix.det_transpose] at this
  have := mul_mem hu (by convert this : (Matrix.of fun a a' => (p a a').coeff (j a')).det * a i ∈ W.toSubring)
  rwa [inv_mul_cancel_left₀ u0] at this

end LocalFieldExtension
open LocalFieldExtension

theorem finite_evaluation_consequence (h : FiniteNumberFieldTestBounds) : exponential_integrability_flag_lifting := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ hd g
  refine ⟨approximation_ring_eq h hW g, fun y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun V x hx => ?_⟩
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem ((V.above _).2 (ha i)) (frame_div_pow_mem h hW hd g V hx i)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨a, coeff_mem_of_integral_expansion h hW hd g a fun V hV => h2 V _ hV, rfl⟩

end w_arith.UniformTestBounds
