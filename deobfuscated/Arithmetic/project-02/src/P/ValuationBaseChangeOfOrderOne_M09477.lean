import P.UniformEndpointHypotheses_M64048
import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds
open Polynomial CategoryTheory AlgebraicGeometry SmoothCurve_1
open scoped Classical Polynomial.Bivariate

namespace BivariateScheme

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem place_condition_mul_unit (h : subring_element_condition C x) (h' : subring_element_condition C x') : subring_element_condition C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem order_zero_inv (h : subring_element_condition C x) : subring_element_condition C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem is_unit_at_pow (h : subring_element_condition C x) (n : ℕ) : subring_element_condition C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem subring_element_mono (h : subring_element_condition C x) (le : C ≤ C') : subring_element_condition C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem norm_scaling_unit_action_iff (h : subring_element_condition C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : subring_element_condition C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : ProperIntegralVariety F) {y : M.X} {f : M.X.functionField}

theorem valuation_base_change_of_order_one : f ∈ localRing_1 y ↔ M.ι f ∈ M.Pol_101 y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem is_unit_at_iff_valuation_eq_one : is_unit_at y f ↔ subring_element_condition (M.Pol_101 y) (M.ι f) := by
  rw [is_unit_at, subring_element_condition, valuation_base_change_of_order_one M, valuation_base_change_of_order_one M, map_inv₀, _root_.map_ne_zero]

theorem exists_commuting_lattice_unit {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.Pol_101 y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, subring_element_condition (M.Pol_101 y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := witt_homogeneous_certificate.SchemeConstruction.fin_cast_injective y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (is_unit_at_iff_valuation_eq_one M).1 ((witt_homogeneous_certificate.SchemeConstruction.is_unit_at_algebra_map_iff _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → has_bounded_polynomial_representation.V.PadicComplexValuation K L} {d : Derivation K L L}
  {k : ℕ} {A : PolynomialReconstructionConditions Q d k}

theorem aeval_aeval_mem_subring (c : AnalyticLocalSection K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [AnalyticLocalSection.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem local_integrality_bound (Δ : ApproximateRootTranslations K L m) {R : Subring K} {x : L} (h : bounded_adjoin_representation R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebra_map_mem_gen_1 (ha i)) (coordinate_mem_generated_field ⟨i, rfl⟩)

theorem clear (Δ : ApproximateRootTranslations K L m) {R : Subring K} {b : Bool} (h : bounded_adjoin_representation R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := local_integrality_bound Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact algebra_map_mem_gen_1 ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact coordinate_mem_generated_field ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : Space_1 A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.PolynomialBaseCompatibility l g fun c => c.log_abs_eq_neg_weight_mul_ord Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem mem_derivation_range_iff {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b ≤ S.X.Pol_101 y :=
  ((S.exists_chart_for_parameter_fiber j hj).2.1 b).2.2.2 y

include hj in
theorem exists_linear_section_of_lattice {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.exists_chart_for_parameter_fiber j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem local_ratio_and_ne_zero {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    subring_element_condition (S.X.Pol_101 y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (mem_derivation_range_iff S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have wed_100 : ∀ c ∈ (A.Δ j).exists_curve_derivation_bound b, c.φ ∈ S.X.Pol_101 y ∧ c.z ∈ S.X.Pol_101 y ∧ c.val c.h ∈ S.X.Pol_101 y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.exists_chart_for_parameter_fiber b c hc
    have hφ : c.φ ∈ S.X.Pol_101 y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, aeval_aeval_mem_subring c _ (fun i i' => le (algebra_map_mem_gen_1 (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := exists_commuting_lattice_unit S.X _ _ (fun c hc => mul_mem (le (hβ c)) (wed_100 c hc).2.2) e
  have u' := norm_scaling_unit_action_iff u (le (hβ c)) (wed_100 c hc).2.2
  have lc : c.ring (hypersurface_of_finite_trdeg A.ρ j) ≤ S.X.Pol_101 y := gen_mono_of_span_le.2 ⟨fun a ha => le (algebra_map_mem_gen_1 ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(wed_100 c hc).1, (wed_100 c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have mem_subfield_of_algebraic_sequence := subring_element_mono (G.exists_chart_for_parameter_fiber b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have power_growth_estimate_of_le_pow := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, power_growth_estimate_of_le_pow.1, power_growth_estimate_of_le_pow.2, (div_ne_zero_iff.1 mem_subfield_of_algebraic_sequence.1).1⟩
  convert place_condition_mul_unit mem_subfield_of_algebraic_sequence (order_zero_inv (is_unit_at_pow u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem exists_function_with_unique_pole (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := local_ratio_and_ne_zero S hg hj ((S.exists_chart_for_parameter_fiber j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem relative_function_field_iff_valuation_patch_cover (hk : 0 < k) : relative_function_field_condition S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_linear_section_of_lattice S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.exists_chart_for_parameter_fiber j hj).2.1 b
  obtain ⟨a, distinguished_submodule, distinguished_group_element⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := exists_function_with_unique_pole S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' exists_polynomial_of_independent_ratios (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, subring_element_condition (S.X.Pol_101 z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← is_unit_at_iff_valuation_eq_one, Scheme.mem_basicOpen _ a z hz, ← witt_homogeneous_certificate.SchemeConstruction.is_unit_at_algebra_map_iff,
      witt_homogeneous_certificate.SchemeConstruction.algebra_map_germ_eq_generic_germ hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (local_ratio_and_ne_zero S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [is_unit_at_iff_valuation_eq_one, e]
    exact place_condition_mul_unit (is_unit_at_pow (local_ratio_and_ne_zero S hg hj hy).1 _) ((key y hy).2 distinguished_group_element)
  obtain ⟨b', hz⟩ := exists_linear_section_of_lattice S hj hz
  obtain ⟨u, -, -, n⟩ := local_ratio_and_ne_zero S hg hj hz
  have le := (mem_derivation_range_iff S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have dot_product_singleton_words := le (local_integrality_bound _ hu b')
  rw [valuation_base_change_of_order_one, is_unit_at_iff_valuation_eq_one, e]
  refine ⟨e' ▸ mul_mem m1 dot_product_singleton_words, fun hs => ?_⟩
  have invariant_form_period := norm_scaling_unit_action_iff (e' ▸ hs) m1 dot_product_singleton_words
  have analytic_action_of_algebraic_data : z ∈ S.U j b := (mem_derivation_range_iff S hj).2 (gen_mono_of_span_le.2 ⟨fun a ha => le (algebra_map_mem_gen_1 ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (coordinate_mem_generated_field ⟨i, rfl⟩)) invariant_form_period.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact distinguished_submodule ((key z analytic_action_of_algebraic_data).1 (norm_scaling_unit_action_iff hs (pow_mem (local_ratio_and_ne_zero S hg hj analytic_action_of_algebraic_data).1.2.1 _) ((mem_derivation_range_iff S hj).1 analytic_action_of_algebraic_data hβ)))

theorem bounded_frame_of_valuation_eq : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), BoundedIntegralFrame g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => exists_function_with_unique_pole S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (mem_derivation_range_iff S h₀).1 ((S.exists_chart_for_parameter_fiber j₀ h₀).2.1 false).2.1 (algebra_map_mem_gen_1 (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := exists_linear_section_of_lattice S hj hV
  obtain ⟨u, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := local_ratio_and_ne_zero S hg hj hy
  have le := (mem_derivation_range_iff S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [valuation_base_change_of_order_one, e1]
    exact le (local_integrality_bound _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [is_unit_at_iff_valuation_eq_one, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self polynomial_bound_by_sixth_power]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [valuation_base_change_of_order_one, e2]
    exact mul_mem u.2.2 (le (algebra_map_mem_gen_1 (A.glue j hj _ (τ i).1.2).1))
  · rw [is_unit_at_iff_valuation_eq_one, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact order_zero_inv u

end BivariateScheme

theorem finite_condition_of_ideal_sheaf_tests (_h : IdealSheafTests) : reconstruction_bounded_integral_frame := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨BivariateScheme.relative_function_field_iff_valuation_patch_cover S hg hk, BivariateScheme.bounded_frame_of_valuation_eq S hg⟩

end w_arith.UniformTestBounds
