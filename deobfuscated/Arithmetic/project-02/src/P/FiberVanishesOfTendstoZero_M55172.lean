import P.AevalPderivPolynomialAeval_M24923
import P.ExistsProjectiveRelation_M31771
import P.LinearIndependentRestrictedCoordinates_M12911
import P.ResidueSpecializationOfCore_M04026

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open ArithmeticProducts

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem fiber_vanishes_of_tendsto_zero (hb : Dua_100 φ b) (hk : 0 < k)
    (exi_115 : ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ homogeneous_system_of_integral_extension φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.affine_open_field_points β
  obtain ⟨y, hy, hy'⟩ := exists_separator_of_finite_set (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with wed_100
  have h₁ : x (v * a) = 1 := by simp [wed_100, hy, hxa]
  have h₀ : ∀ q ∈ homogeneous_system_of_integral_extension φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | eva_108
    · simp [h₁]
    · simp [wed_100, hy' q ⟨hq, eva_108⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have twisted_real_part_cosine_bound : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, szp_100, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((exi_115.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.exists_nearby_fiber_point β (fun _ : Unit => v * a) hε).and
        (hb.exists_fiber_point_of_card hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, h_loc_19040⟩ := hex hcard
  have hfin := hb.affine_open_field_points T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := szp_100 w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (twisted_real_part_cosine_bound w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have bounded_field_representation_one := twisted_real_part_cosine_bound w₀ x (h_loc_19040 ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at bounded_field_representation_one
  linarith

theorem mem_radical_of_fiber_vanishing (hb : Dua_100 φ b) {β : ℂ} (h : ∀ x ∈ homogeneous_system_of_integral_extension φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.chart_matrix_kernel_eq β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
