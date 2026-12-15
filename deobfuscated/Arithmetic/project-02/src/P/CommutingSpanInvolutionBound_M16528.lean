import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace continuous_measure_property_2

theorem dirichlet_series_factorization {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem leading_coeff_mul {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (h_loc_7254 : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have h_loc_3758 := dirichlet_series_factorization hx (hxn ▸ ha)
  have h_mem_2506 := dirichlet_series_factorization hy (h_loc_7254 ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_loc_3758, h_mem_2506, hxn, h_loc_7254]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, h_loc_3758, h_mem_2506]; exact hm), ?_⟩
  rw [← h_loc_3758, ← h_mem_2506, HahnSeries.coeff_mul_order_add_order, hl]

theorem cartier_divisor_interpolation_bound {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus_1.laurent_series_condition k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := leading_coeff_mul ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem coeff_algebra_map_mul_2 (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem rational_eval_of_projective_valuation {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus_1.laurent_series_condition k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, coeff_algebra_map_mul_2,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(cartier_divisor_interpolation_bound h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi eva_108
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(cartier_divisor_interpolation_bound h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem order_eq_neg_of_laurent_condition {φ : ℂ⸨X⸩} {k : ℕ} (h : Genus_1.laurent_series_condition k φ) : φ.order = -(k : ℤ) :=
  dirichlet_series_factorization h.2 (by rw [h.1]; exact one_ne_zero)


theorem weight_pairing_leading_coeff {g : ℕ} {C : FixedPairDecomposition ℂ g} (hV : C.theta_value_entry_nonvanishing) (hX : C.BlockNormalForm) (a : Fin g)
    (hp : 1 ≤ localized_indicator_weight_sub_eq C a) (weight_difference_bound : localized_indicator_weight_sub_eq C a ∈ C.card_mul_error_le) :
    (∀ m < (localized_indicator_weight_sub_eq C a : ℤ) - 1, (weight_pairing_of_twisted_conjugacy C a).coeff m = 0) ∧ (weight_pairing_of_twisted_conjugacy C a).coeff ((localized_indicator_weight_sub_eq C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold weight_pairing_of_twisted_conjugacy
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < localized_indicator_weight_sub_eq C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - localized_indicator_weight_sub_eq C a) (by omega)
    simp only [FixedPairDecomposition.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - localized_indicator_weight_sub_eq C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(localized_indicator_weight_sub_eq C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold weight_pairing_of_twisted_conjugacy
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((localized_indicator_weight_sub_eq C a : ℤ) - 1).natAbs + 1 = localized_indicator_weight_sub_eq C a := by omega
    rw [e, hV.zero _ weight_difference_bound, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem laurent_change_variable_coeff {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus_1.has_unit_multiplier μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (h_loc_7254 : y.coeff n = 1) :
    (∀ m < n, (Φ y * aev_100 (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * aev_100 (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (aev_100 (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have has_matrix_derivative_at_ratio : (aev_100 (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [aev_100, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := leading_coeff_mul h1 (by rw [h2, h_loc_7254, mul_one]) (Units.ne_zero _) hd has_matrix_derivative_at_ratio (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem laurent_order_image {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus_1.has_unit_multiplier μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : Genus_1.laurent_series_condition k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact dirichlet_series_factorization h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem cont_diff_and_polynomial_of_linear_generators (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def commuting_span_involution_bound {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem polarization_sum {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, commuting_span_involution_bound i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [commuting_span_involution_bound, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem integral_gram_positive {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have height_bound_prod : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, commuting_span_involution_bound i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [polarization_sum]; exact cont_diff_and_polynomial_of_linear_generators _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (commuting_span_involution_bound i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((height_bound_prod i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((height_bound_prod i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have twisted_real_part_cosine_bound : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have coefficient_linear_map_3 : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [twisted_real_part_cosine_bound, Complex.zero_lt_real]
    have := hpos c hc
    rw [coefficient_linear_map_3] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [twisted_real_part_cosine_bound, Complex.ofReal_re, coefficient_linear_map_3]

theorem algebra_map_mul_eq_smul_1 (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open ArithmeticProducts in
theorem derivative_norm_estimate {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : GaloisEquivariantPlaneData k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (homogeneous_system_of_integral_extension φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.has_100 univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    lattice_weight_sum φ y D = (exists_bounded_integer_arrays u Δ).paired_integrals_eq_diagonal (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold lattice_weight_sum BoundaryClosedFlags.paired_integrals_eq_diagonal
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset (fun _ => T), z.1 ∈ u.has_100 univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset (fun _ => T) → homogeneous_system_of_integral_extension φ T := fun z =>
    ⟨x z.1, by simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have scaled_root_bound : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.has_100 univ := ⟨trivial, hs, scaled_root_bound⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (exists_bounded_integer_arrays u Δ).exists_nearby_value_with_bounded_finset (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ homogeneous_system_of_integral_extension φ T := by
      simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem exists_normal_closure_valuations (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) (hF : DifferentialExactnessHypotheses) (hD : dedekind_arithmetic_condition) (hFE : analytic_differentiability_condition_10)
    {g : ℕ} (C : FixedPairDecomposition ℂ g) (hV : C.theta_value_entry_nonvanishing) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, PeriodicSubmodule φ (∑ i, c i • a i) D (∑ i, c i • weight_pairing_of_twisted_conjugacy C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        lattice_weight_sum φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have intermediate_field_matrix_2 := hE.bounded_height_interpolation g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ Genus_1.laurent_series_condition j (C.f j) := fun j hj =>
    (intermediate_field_matrix_2.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [ArithmeticProducts.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have h_measurable_34 : Genus_1.laurent_series_condition (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : Genus_1.laurent_series_condition (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have h_loc_11985 := hE.field_differential_condition.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, hlo_133⟩ := hE.finite_coordinate_condition_8 C.ring g (2 * g + 1) φ f h_loc_11985 hk h_measurable_34 hfm
  let u : GaloisEquivariantPlaneData (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, h_le_5388⟩ := hlo_133 0 u hc0
  obtain ⟨Δ, x, commuting_matrix_polynomial_relation, -, hx, house_zero_2, orbit_height⟩ :=
    hE.period_generator_1 C.ring g (2 * g + 1) 0 φ f u h_loc_11985 hk h_measurable_34 hfm hc0 hI
  obtain ⟨⟨D, ⟨h_loc_21879, h_le_2598⟩, -⟩, -⟩ := hE.differential_condition_2 C.ring g (2 * g + 1) φ f h_loc_11985 hk h_measurable_34 hfm
  obtain ⟨hδ, parabolic_lie_automorphism_exp_of_nilpotent_ad, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • weight_pairing_of_twisted_conjugacy C i).coeff (localized_indicator_weight_sub_eq C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_loc_17562 : ∀ c : Fin g → ℂ, ∑ i, c i • weight_pairing_of_twisted_conjugacy C i ∈ filtered_piece_le_homogeneous_image C.ring := fun c =>
    (parabolic_lie_automorphism_exp_of_nilpotent_ad _).2 (by simp only [hcoeff])
  have h_exists_40 : ∀ i, ∃ a, PeriodicSubmodule φ a D (weight_pairing_of_twisted_conjugacy C i) := by
    intro i
    have hi : weight_pairing_of_twisted_conjugacy C i ∈ filtered_piece_le_homogeneous_image C.ring := (parabolic_lie_automorphism_exp_of_nilpotent_ad _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (weight_pairing_of_twisted_conjugacy C i) h_loc_11985 hk h_measurable_34 hfm).1 hi.2).1 D h_le_2598
  choose a ha using h_exists_40
  have hrep : ∀ c : Fin g → ℂ, PeriodicSubmodule φ (∑ i, c i • a i) D (∑ i, c i • weight_pairing_of_twisted_conjugacy C i) := by
    intro c
    refine ⟨h_loc_21879.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, algebra_map_mul_eq_smul_1, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← algebra_map_mul_eq_smul_1]
    rw [mul_assoc, (ha i).2]
    ring
  have h_loc_20222 := hL.analytic_family_specialization_1 1 (ℂ × ℂ) (ArithmeticProducts.exists_bounded_integer_arrays u Δ) commuting_matrix_polynomial_relation
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω := fun y =>
    h_loc_20222.2.2.2.2.2.1 _ ((orbit_height _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω := borel _
  have : BorelSpace (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, h_lt_965, h_loc_18941⟩ := (hL.mass 1 (ℂ × ℂ) (ArithmeticProducts.exists_bounded_integer_arrays u Δ) commuting_matrix_polynomial_relation).1.2.2.2
  have h_lt_729 : ∀ y : C.ring,
      Measurable fun z : (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have smo_100 : ∀ c : Fin g → ℂ,
      lattice_weight_sum φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [derivative_norm_estimate hsep (fun T hT => (h_le_5388 T).2.2 hT) hx,
      (h_loc_18941 _ ((h_lt_729 _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← smo_100]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ h_loc_11985 hk h_measurable_34 hfm hI (hrep c)).2 (h_loc_17562 c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • weight_pairing_of_twisted_conjugacy C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := rational_eval_of_projective_valuation h_measurable_34 hk h_loc_21879.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let analytic_jet_coordinates : C.ring := (∑ i, c i • a i) * aeval φ D
    have h_loc_7969 : analytic_jet_coordinates ≠ 0 := fun h0 => by
      have h4 : (analytic_jet_coordinates : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [analytic_jet_coordinates, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, h_loc_8439, h_arg_5934⟩ : ∃ z ∈ u.has_100 univ, x z analytic_jet_coordinates ≠ 0 := by
      by_contra eva_108
      push Not at eva_108
      exact h_loc_7969 (house_zero_2 _ eva_108)
    have := h_lt_965
    let W : Set (ArithmeticProducts.exists_bounded_integer_arrays u Δ).Ω := {z | x z.1 analytic_jet_coordinates ≠ 0}
    have h_loc_22970 : IsOpen W := isOpen_ne_fun (hcont analytic_jet_coordinates).domRestrict continuous_const
    have h_mem_119 : W.Nonempty := ⟨⟨z0, h_loc_8439⟩, h_arg_5934⟩
    have h_loc_15165 : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 analytic_jet_coordinates = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [analytic_jet_coordinates]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 analytic_jet_coordinates ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (h_lt_729 (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (h_loc_22970.measure_pos μ h_mem_119) (measure_mono h_loc_15165)
  obtain ⟨H, hH, h_loc_20581⟩ := integral_gram_positive μ w (fun i => h_lt_729 (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (smo_100 c).trans (h_loc_20581 c)⟩
  rw [order_eq_neg_of_laurent_condition h_measurable_34]
  omega

theorem hermitian_ext_quadratic {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have hlo_162 : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := hlo_162.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := hlo_162.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem lattice_weight_sum_equiv {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    lattice_weight_sum (e φ) (e a) D = lattice_weight_sum φ a D := by
  unfold lattice_weight_sum
  congr 1; funext T
  let q : ArithmeticProducts.homogeneous_system_of_integral_extension (e φ) T ≃ ArithmeticProducts.homogeneous_system_of_integral_extension φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [ArithmeticProducts.homogeneous_system_of_integral_extension] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [ArithmeticProducts.homogeneous_system_of_integral_extension] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : ArithmeticProducts.homogeneous_system_of_integral_extension φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem order_eq_of_unit_multiplier {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : Genus_1.has_unit_multiplier μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine dirichlet_series_factorization h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem laurent_pair_equivariance (hL : EquivariantRadialContraction) (hE : ArithmeticProductHypotheses) (hF : DifferentialExactnessHypotheses) (hD : dedekind_arithmetic_condition) (hFE : analytic_differentiability_condition_10)
    {g : ℕ} (C : FixedPairDecomposition ℂ g) (hV : C.theta_value_entry_nonvanishing) (hI : IsIntegrallyClosed C.ring) (C' : FixedPairDecomposition ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.BlockNormalForm)
    (hV' : C'.theta_value_entry_nonvanishing) (h_loc_16911 : C.OrderedFamilyIso C' μ Φ) (hG : compatible_pair_matrix C H) (hG' : compatible_pair_matrix C' H') :
    H.det.re * ‖row_100 C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, localized_indicator_weight_sub_eq C a) * H'.det.re := by
  obtain ⟨φ, D, a, h_loc_11950, hrep, -, -, -⟩ := exists_normal_closure_valuations hL hE hF hD hFE C hV hI
  obtain ⟨hδ, parabolic_lie_automorphism_exp_of_nilpotent_ad, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, h_le_873, -, -⟩ := hF g C' hV'
  obtain ⟨has_deriv_at_radial_eval, hfo⟩ := hiso C' μ Φ h_loc_16911
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h_loc_16911.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have h_le_8739 : ∀ i, weight_pairing_of_twisted_conjugacy C i ∈ filtered_piece_le_homogeneous_image C.ring := fun i => (parabolic_lie_automorphism_exp_of_nilpotent_ad _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1))).coeff (localized_indicator_weight_sub_eq C' b - 1 : ℤ)
  have h_loc_8294 : ∀ i, Φ (weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • weight_pairing_of_twisted_conjugacy C' b :=
    fun i => (h_le_873 _).1 (hfo _ (h_le_8739 i))
  have h_loc_12400 : ∀ c : Fin g → ℂ, Φ (∑ i, c i • weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • weight_pairing_of_twisted_conjugacy C' b := by
    intro c
    simp only [← algebra_map_mul_eq_smul_1, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, h_loc_8294, ← algebra_map_mul_eq_smul_1, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D h_loc_11950 (hrep c)
    have h_loc_13598 : PeriodicSubmodule (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • weight_pairing_of_twisted_conjugacy C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← h_loc_12400, he, he, has_deriv_at_radial_eval, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have h_le_170 : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at h_loc_11950; exact lt_irrefl _ h_loc_11950
    have h_loc_24133 : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, order_eq_of_unit_multiplier h_loc_16911.1 h_le_170]; exact h_loc_11950
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D h_loc_24133 h_loc_13598
    rw [lattice_weight_sum_equiv, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    hermitian_ext_quadratic hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have h_lt_1342 : ∀ i, 1 ≤ localized_indicator_weight_sub_eq C i ∧ localized_indicator_weight_sub_eq C i ∈ C.card_mul_error_le := fun i => by
    have hm' : localized_indicator_weight_sub_eq C i ∈ (C.card_mul_error_le : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : localized_indicator_weight_sub_eq C i ∈ C.card_mul_error_le := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (localized_indicator_weight_sub_eq C i : ℤ) - 1,
      (Φ (weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1))).coeff ((localized_indicator_weight_sub_eq C i : ℤ) - 1) =
        ((μ ^ ((localized_indicator_weight_sub_eq C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    laurent_change_variable_coeff h_loc_16911.1 (weight_pairing_leading_coeff hV hX i (h_lt_1342 i).1 (h_lt_1342 i).2).1
      (weight_pairing_leading_coeff hV hX i (h_lt_1342 i).1 (h_lt_1342 i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (weight_pairing_of_twisted_conjugacy C' b).coeff (localized_indicator_weight_sub_eq C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (weight_pairing_of_twisted_conjugacy C i) * aev_100 (Φ (HahnSeries.single 1 1))).coeff (localized_indicator_weight_sub_eq C r - 1 : ℤ)
  have h_loc_14038 : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (localized_indicator_weight_sub_eq C r - 1 : ℤ)) (h_loc_8294 i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have h_loc_21998 : N.det = (μ : ℂ) ^ (∑ a, localized_indicator_weight_sub_eq C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : localized_indicator_weight_sub_eq C r < localized_indicator_weight_sub_eq C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have h_loc_8800 : row_100 C' C = P.det := by
    rw [row_100, ← Matrix.det_transpose]
    rfl
  have dif_105 : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖row_100 C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, localized_indicator_weight_sub_eq C a) := by
    rw [h_loc_8800, ← norm_mul, ← Matrix.det_mul, h_loc_14038, h_loc_21998, norm_pow]
  have twisted_real_part_cosine_bound : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [dif_105, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [twisted_real_part_cosine_bound, pow_mul', ← hnorm]
  ring

end continuous_measure_property_2

theorem continuous_measure_property_2 : structural_condition_12 := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' h_loc_16911 hG hG' =>
    continuous_measure_property_2.laurent_pair_equivariance hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' h_loc_16911 hG hG'⟩
  obtain ⟨φ, D, a, h_loc_11950, hrep, H, hH, smo_100⟩ := continuous_measure_property_2.exists_normal_closure_valuations hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← smo_100 c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.field_differential_condition.1 g C hV) hI hφ' h_loc_11950 hr (hrep c)

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
