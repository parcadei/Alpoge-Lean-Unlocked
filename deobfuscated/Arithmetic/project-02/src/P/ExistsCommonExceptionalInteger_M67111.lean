import P.Bounded_M84505
import P.ExistsCountableCompatibleExtension_M25540

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V NumberField Module Height SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate separates_subsets FinitePlaces WithZero PolynomialLinearAlgebra_1
namespace NumberFieldSubmodule
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L]

theorem const (x : PadicComplexValuation K L) {w : L} (h : ∀ P : PadicComplexValuation K L, P.1 w ≤ 1) : w = algebraMap K L (x.ev w) := by
  classical
  have : w - algebraMap K L (x.ev w) ∈ galois_double_theta_translate (-field_range_le_of_ratios_generate x) := mem_divisor_space_iff.2 fun P => by
    by_cases e : P = x
    · subst e
      simpa using valuation_le_exp_pred_of_lt (n := 0) (P.from_spec_eval_of_is_affine_open (h P))
    · simpa [Finsupp.single_apply, e, Ne.symm e] using P.1.map_sub_le (h P) (valuation_algebra_map_le_one_3 P _)
  rwa [space_eq_bot_of_negative_degree (by simp), Submodule.mem_bot, sub_eq_zero] at this

omit [IsAlgClosed K] [Mie_100 K L] in
theorem exists_common_exceptional_integer {x P : PadicComplexValuation K L} {t : L} (h : t ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x)) (e : P ≠ x) : P.1 t ≤ 1 := by
  classical
  simpa [Finsupp.single_apply, e, Ne.symm e] using mem_divisor_space_iff.1 h P

omit [IsAlgClosed K] [Mie_100 K L] in
theorem eventually_eq_of_finite (P : PadicComplexValuation K L) (a : K) : P.ev (algebraMap K L a) = a := P.eval_eq_quadratic_remainder (by simp)

theorem hypersurface_of_finite_trdeg {x : PadicComplexValuation K L} {t z u : L} (ht : t ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x)) (submodule_estimate_of_analytic_bounds : x.valuation_pow_degree_le_of_total_degree_le t = -1) (hz : z ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x))
    (ou : x.valuation_pow_degree_le_of_total_degree_le u = 1) (e : x.ev (z * u) = 1) : x.ev (t⁻¹ / u) ≠ 0 ∧
      ∃ c, ∀ P ≠ x, P.ev z = x.ev (t⁻¹ / u) * P.ev t + c := by
  have t0 : t ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at submodule_estimate_of_analytic_bounds
  have u0 : u ≠ 0 := fun h => by simp [h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at ou
  have filtered_prime_power_condition := x.valuation_eq_exp_neg_valuation_exponent t0
  have valuation_eq_one_iff_mem_and_inv := x.valuation_eq_exp_neg_valuation_exponent u0
  rw [submodule_estimate_of_analytic_bounds, neg_neg] at filtered_prime_power_condition
  rw [ou] at valuation_eq_one_iff_mem_and_inv
  have mem_zero_locus_iff : x.1 z ≤ exp 1 := by simpa using mem_divisor_space_iff.1 hz x
  have local_condition_of_not_dvd : x.1 (t * u) = 1 := by rw [map_mul, filtered_prime_power_condition, valuation_eq_one_iff_mem_and_inv, ← exp_add]; simp
  have graded_coordinate_value : x.1 (z * u) ≤ 1 := le_of_le_of_eq (by rw [map_mul, map_mul, filtered_prime_power_condition]; gcongr) local_condition_of_not_dvd
  have inv : t⁻¹ / u = (t * u)⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  have one : x.ev (t⁻¹ / u) * x.ev (t * u) = 1 := by
    rw [← x.ev_mul_congr (by rw [inv, map_inv₀, local_condition_of_not_dvd, inv_one]) local_condition_of_not_dvd.le, inv, inv_mul_cancel₀ (mul_ne_zero t0 u0),
      ← map_one (algebraMap K L), eventually_eq_of_finite]
  generalize x.ev (t⁻¹ / u) = μ at one ⊢
  have reg : ∀ (P : PadicComplexValuation K L) a f, P.1 f ≤ 1 → P.1 (algebraMap K L a * f) ≤ 1 := fun P a f h =>
    (map_mul P.1 _ _).trans_le (mul_le_one' (valuation_algebra_map_le_one_3 P a) h)
  have all : ∀ P : PadicComplexValuation K L, P.1 (z + algebraMap K L (-μ) * t) ≤ 1 := fun P => by
    by_cases p : P = x
    · subst p
      have : P.1 (z * u + algebraMap K L (-μ) * (t * u)) < 1 := by
        rw [← P.ev_eq_zero_iff_valuation_lt_one (P.1.map_add_le graded_coordinate_value (reg _ _ _ local_condition_of_not_dvd.le)), P.ev_add graded_coordinate_value (reg _ _ _ local_condition_of_not_dvd.le),
          P.ev_mul_congr (valuation_algebra_map_le_one_3 _ _) local_condition_of_not_dvd.le, eventually_eq_of_finite, e, neg_mul, one, add_neg_cancel]
      rw [← mul_assoc, ← add_mul, map_mul, valuation_eq_one_iff_mem_and_inv, exp_neg, mul_inv_lt_iff₀ exp_pos, one_mul] at this
      simpa using valuation_le_exp_pred_of_lt this
    · exact P.1.map_add_le (exists_common_exceptional_integer hz p) (reg _ _ _ (exists_common_exceptional_integer ht p))
  refine ⟨left_ne_zero_of_mul_eq_one one, x.ev (z + algebraMap K L (-μ) * t), fun P p => ?_⟩
  have := congrArg P.ev (const x all)
  rw [eventually_eq_of_finite, P.ev_add (exists_common_exceptional_integer hz p) (reg _ _ _ (exists_common_exceptional_integer ht p)), P.ev_mul_congr (valuation_algebra_map_le_one_3 _ _) (exists_common_exceptional_integer ht p), eventually_eq_of_finite] at this
  rw [← this]
  ring

theorem evaluation_of_pole_order_neg_one {m : ℕ} {x : PadicComplexValuation K L} {y : Fin m → PadicComplexValuation K L} {t : L} {Δ : PowerSeriesFrobeniusLift K L} {b : Set K} (ht : t ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x))
    (submodule_estimate_of_analytic_bounds : x.valuation_pow_degree_le_of_total_degree_le t = -1) (ap : quadruple_pair_condition x y) (G : Δ.Num_100 0 x) (w : Δ.BoundedFiltration 0 x y b) : x.ev (t⁻¹ / Δ.u) ≠ 0 ∧
      ∀ j j', ∃ p ∈ b, ∃ q ∈ b, x.ev (t⁻¹ / Δ.u) * ((y j).ev t - (y j').ev t) = p - q := by
  obtain ⟨hz, -, e⟩ := G.pole 1 (by simp)
  rw [one_smul] at hz
  rw [pow_one] at e
  obtain ⟨n, c, hc⟩ := hypersurface_of_finite_trdeg ht submodule_estimate_of_analytic_bounds hz G.ord e
  refine ⟨n, fun j j' => ⟨_, w.2.2 1 (by simp) j, _, w.2.2 1 (by simp) j', ?_⟩⟩
  rw [hc _ fun h => ap.1 ⟨j, h⟩, hc _ fun h => ap.1 ⟨j', h⟩]
  ring

end NumberFieldSubmodule

theorem binary_value_condition_of_preimage (_h : IdealSpanHypotheses) : FiniteSpanBounds.binary_value_condition_2 := by
  intro N hN
  refine ⟨2 * Real.log (2 * N : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ m n x y t T h α ht submodule_estimate_of_analytic_bounds ap ⟨i₀, i₁, ne⟩ hα hT ⟨s, hs⟩
  obtain ⟨E, _, _, _, σ, sub⟩ := exists_common_field_of_definition F s
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub
  choose j hj using hα
  let a : Fin (n * n) → F := (fun p : Fin n × Fin n => α p.1 - α p.2) ∘ finProdFinEquiv.symm
  have ha : a ≠ 0 := Function.ne_iff.2 ⟨finProdFinEquiv (i₀, i₁), by simpa [a, sub_eq_zero] using ne⟩
  have key : ∀ (ν : E) (b : Set K), ∀ Δ ∈ T, σ ν = x.ev (t⁻¹ / Δ.u) → Δ.BoundedFiltration 0 x y b → ν⁻¹ ≠ 0 ∧ ∀ i, ∃ G : E,
      (∃ p ∈ b, ∃ q ∈ b, σ G = p - q) ∧ 1 * (algebraMap F E ∘ a) i ^ 1 = G * 1 ^ 1 * ν⁻¹ ^ 1 := fun ν b Δ affine_combination_mem_target e w => by
    obtain ⟨n0, d⟩ := NumberFieldSubmodule.evaluation_of_pole_order_neg_one ht submodule_estimate_of_analytic_bounds ap (hT Δ affine_combination_mem_target) w
    rw [← e] at n0 d
    have n1 : ν ≠ 0 := (map_ne_zero σ).1 n0
    refine ⟨inv_ne_zero n1, fun i => ⟨ν * algebraMap F E (a i), ?_, by simp only [Function.comp_apply]; field_simp⟩⟩
    rw [map_mul, σ.commutes]
    simp only [a, Function.comp_apply, map_sub, hj]
    exact d _ _
  have := bound_index.witt_matrix_data E _ 1 1 1 (2 * N) (algebraMap F E ∘ a) 1 1 (fun v => (μ v)⁻¹) (fun v => (μ' v)⁻¹) one_pos
    (by omega) (UniformValuationTests_1.comp_ring_hom_ne_zero _ ha) one_ne_zero one_ne_zero (finite_range_of_map_mem_finset (σ : E →+* K) T
      (fun Δ => (x.ev (t⁻¹ / Δ.u))⁻¹) fun v => (hμ' v).imp fun _ h => ⟨h.1, by rw [map_inv₀, h.2.1]⟩)
    (fun v => ?_) fun v => ?_
  · simp only [UniformValuationTests_1.exists_invertible_matrix_of_composition, Nat.cast_one, one_mul, logHeight_one, sub_zero, map_inv₀, Real.log_inv, mul_neg,
      Finset.sum_neg_distrib, finsum_neg_distrib, a, logHeight_comp_equiv] at this
    have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
    have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
    rw [← div_le_iff₀' p']
    refine le_of_mul_le_mul_left ?_ p
    unfold vector_height
    linarith
  · obtain ⟨Δ, affine_combination_mem_target, e, χ, hχ, w⟩ := hμ v
    obtain ⟨n0, d⟩ := key _ _ Δ affine_combination_mem_target e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hχ, RingHom.coe_coe, e, map_sub, Nat.cast_mul, Nat.cast_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hp hq)
  · obtain ⟨Δ, affine_combination_mem_target, e, W, hW, w⟩ := hμ' v
    obtain ⟨n0, d⟩ := key _ _ Δ affine_combination_mem_target e w
    refine ⟨n0, 0, fun i => (d i).imp fun G ⟨⟨p, hp, q, hq, e⟩, e'⟩ => ⟨?_, e'⟩⟩
    rw [← hW, RingHom.coe_coe, map_mul, map_natCast, e, Nat.cast_mul, mul_assoc, mul_sub]
    exact mul_mem (natCast_mem W 2) (sub_mem hp hq)

end w_arith.UniformTestBounds.FiniteSpanBounds
