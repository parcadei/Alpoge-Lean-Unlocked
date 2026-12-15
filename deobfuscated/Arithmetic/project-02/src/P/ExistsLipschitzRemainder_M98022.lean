import P.SmoothDiscriminantChart_M02967
import P.IntegralFrameRootEstimate_M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : GaloisEquivariantPlaneData k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


private theorem RamifiedBranchData.fst_ne_branch_center (hE : RamifiedBranchData u Δ β e σ r) {z : ℂ × ℂ} (hz : z ∈ u.has_100 univ) : z.1 ≠ β := by
  intro h
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨h ▸ mem_ball_self hE.pos, hz.2⟩
  exact pow_ne_zero _ hs.1 (add_eq_left.1 ((hE.mem i s hs).2.symm.trans h))

private theorem exists_meromorphic_growth_bound {F : ℂ → ℂ} {n : ℕ} (hF : Count_1.complex_function_order_condition F n) :
    ∃ c : ℝ, ∃ ρ > 0, ∀ s ∈ meromorphic_domain n ρ, ‖F s‖ ≤ c * ‖s‖ ^ n := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c, δ ^ n, pow_pos hδ n, fun s hs => ?_⟩
  simpa using h (by simpa using lt_of_pow_lt_pow_left₀ n hδ.le hs.2) hs.1

private theorem RamifiedBranchData.exists_lipschitz_remainder (hE : RamifiedBranchData u Δ β e σ r) {h : ℂ × ℂ → ℂ}
    (hh : ∀ i, Count_1.complex_function_order_condition (fun s => h (σ i s)) (e i)) :
    ∃ ρ > 0, ∃ M, ∀ z ∈ u.has_100 (ball β ρ), ‖h z * (z.1 - β)⁻¹‖ ≤ M := by
  choose c ρ hρ hc using fun i => exists_meromorphic_growth_bound (hh i)
  have exi_115 : ∀ᶠ t in 𝓝 (0 : ℝ), t < r ∧ ∀ i, t < ρ i :=
    (eventually_lt_nhds hE.pos).and (eventually_all.2 fun i => eventually_lt_nhds (hρ i))
  obtain ⟨t, ⟨trace_bound_of_entry_bounds, h_lt_718⟩, ht⟩ := ((exi_115.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  refine ⟨t, ht, ∑ i, |c i|, fun z hz => ?_⟩
  obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, -⟩ := hE.unique z ⟨ball_subset_ball trace_bound_of_entry_bounds.le hz.1, hz.2⟩
  have hn : ‖(σ i s).1 - β‖ = ‖s‖ ^ e i := by rw [(hE.mem i s hs).2, add_sub_cancel_left, norm_pow]
  have hlt : ‖s‖ ^ e i < t := hn ▸ mem_ball_iff_norm.1 hz.1
  rw [norm_mul, norm_inv, hn, mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 hs.1) _)]
  refine (hc i s ⟨hs.1, hlt.trans (h_lt_718 i)⟩).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity))
  exact Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem RamifiedBranchData.exists_rational_derivation_eigenvalue (hE : RamifiedBranchData u Δ β e σ r) (H : SmoothDiscriminantChart φ f b u Δ x) (hM : meromorphic_differential_condition)
    {y : B} (hy : ∀ i, Count_1.complex_function_order_condition (fun s => x (σ i s) y) (e i)) : ∃ y', y = (φ - algebraMap ℂ B β) * y' := by
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, h_loc_24305, -, hinv, -⟩ := hM 1 _ _ H.eventually_transfer_to_alg_closed_fields
  obtain ⟨orbit_height, noe_100⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  have coefficient_linear_map_3 : (exists_bounded_integer_arrays u Δ).is_differentiable_function fun z => z.1 - β :=
    h_loc_24305 _ _ (exists_mvpolynomial_of_bivariate (MvPolynomial.X 0 - MvPolynomial.C β)) fun z _ => by
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rfl
  have hreg : plane_parametrization_condition u Δ fun z => x z y * (z.1 - β)⁻¹ := by
    refine ⟨(h_loc_16034 _ _ orbit_height (hinv _ coefficient_linear_map_3 fun z hz => sub_ne_zero.2 (hE.fst_ne_branch_center hz))).2, fun β' => ?_⟩
    rcases eq_or_ne β' β with rfl | eva_108
    · exact hE.exists_lipschitz_remainder (h := fun z => x z y) hy
    obtain ⟨ρ, hρ, M, h_ne_zero_975⟩ := noe_100 β'
    have hd : 0 < ‖β' - β‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 eva_108))
    refine ⟨min ρ (‖β' - β‖ / 2), lt_min hρ hd, M * (‖β' - β‖ / 2)⁻¹, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz.1)
    have h₃ := h_ne_zero_975 z ⟨mem_ball_iff_norm.2 h₁, hz.2⟩
    have h₄ : ‖β' - β‖ ≤ ‖z.1 - β‖ + ‖z.1 - β'‖ := by
      simpa using norm_sub_le (z.1 - β) (z.1 - β')
    rw [norm_mul, norm_inv]
    exact mul_le_mul h₃ (inv_anti₀ hd (by linarith)) (by positivity) ((norm_nonneg _).trans h₃)
  obtain ⟨y', hy'⟩ := (H.regular _).2 hreg
  refine ⟨y', sub_eq_zero.1 (H.integral_frame_root_estimate fun z hz => ?_)⟩
  have eva_108 := sub_ne_zero.2 (hE.fst_ne_branch_center hz)
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, (H.point z hz).1, ← hy' z hz, Algebra.algebraMap_self_apply,
    mul_left_comm, mul_inv_cancel₀ eva_108, mul_one, sub_self]

theorem RamifiedBranchData.integral_frame_root_estimate (hE : RamifiedBranchData u Δ β e σ r) (H : SmoothDiscriminantChart φ f b u Δ x) (hM : meromorphic_differential_condition)
    {c : Fin k → ℂ} (hc : ∀ i, Count_1.complex_function_order_condition (fun s => ∑ a, c a * x (σ i s) (b a)) (e i)) : c = 0 := by
  obtain ⟨y', hy'⟩ := hE.exists_rational_derivation_eigenvalue H hM (y := ∑ a, aeval φ (C (c a)) * b a) fun i => by
    simpa only [map_sum, map_mul, apply_aeval_eq_eval, eval_C] using hc i
  obtain ⟨q, hq, -⟩ := H.basis y'
  have h : (fun a => C (c a)) = fun a => (X - C β) * q a := H.basis.polynomial_matrix_weight_eq_add_of_gap_bases (by
    rw [hy', hq, Finset.mul_sum]
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_assoc])
  funext a
  simpa using congrArg (eval β) (congrFun h a)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
