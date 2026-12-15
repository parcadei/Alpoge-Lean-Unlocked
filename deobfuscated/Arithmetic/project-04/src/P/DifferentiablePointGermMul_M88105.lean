import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def graded_witt_substitution_bound (t : Fin n → Fin (n + 1)) (p : Space_1 n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma vector_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_gradient_norm_le_pow (p : Space_1 n) :
    ∑ t : Fin n → Fin (n + 1), ‖graded_witt_substitution_bound t p‖ ^ 2 = (1 + exists_bounded_radical_certificate p) ^ n := by
  have h1 : 1 + exists_bounded_radical_certificate p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, exists_bounded_radical_certificate]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [graded_witt_substitution_bound, norm_prod, Finset.prod_pow]

private lemma monomial_norm_sq_le_pow (t : Fin n → Fin (n + 1)) (p : Space_1 n) :
    ‖graded_witt_substitution_bound t p‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate p) ^ n := by
  rw [← sum_gradient_norm_le_pow p]
  exact Finset.single_le_sum (f := fun t => ‖graded_witt_substitution_bound t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma differentiable_point_germ_mul_1 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) :
    U.DifferentiablePointGerm fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiable_coordinate_monomial (t : Fin n → Fin (n + 1)) : Differentiable ℂ (graded_witt_substitution_bound t) := by
  have h : graded_witt_substitution_bound t = ∏ l, fun p : Space_1 n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [graded_witt_substitution_bound, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma coordinate_monomial_germ (U : BoundaryClosedFlags X n) (t : Fin n → Fin (n + 1)) : U.DifferentiablePointGerm fun x => graded_witt_substitution_bound t (U.p x) :=
  fun _ _ hσ => (differentiable_coordinate_monomial t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma radical_certificate_bound (U : BoundaryClosedFlags X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + exists_bounded_radical_certificate (U.p x)) ^ m := by
  unfold BoundaryClosedFlags.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [vector_bound_nonneg (U.p x)])]

omit [TopologicalSpace X] in
private lemma exists_monomial_family_norm_identity (U : BoundaryClosedFlags X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => graded_witt_substitution_bound t (U.p x) * V i x) ∧ ∀ x, sq_le_sum_norm_pow_sq W x = (1 + exists_bounded_radical_certificate (U.p x)) ^ n * sq_le_sum_norm_pow_sq V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => graded_witt_substitution_bound (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  calc ∑ j, ‖graded_witt_substitution_bound (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖graded_witt_substitution_bound q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖graded_witt_substitution_bound q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖graded_witt_substitution_bound t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + exists_bounded_radical_certificate (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, sum_gradient_norm_le_pow]

private lemma weighted_family_comparison_1 (hP : weighted_sq_integral_interpolation) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.derivation_coordinate_valuation (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.exists_spanning_families_of_power_bound (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        sq_le_sum_norm_pow_sq W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + exists_bounded_radical_certificate (U.p x)) ^ n * sq_le_sum_norm_pow_sq W x) := by
  obtain ⟨h_arg_8090, -, map_coefficient_eq, h_loc_2895⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max map_coefficient_eq 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max map_coefficient_eq 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have h_loc_10296 : ∀ x, 0 ≤ sq_le_sum_norm_pow_sq W x := fun x => vector_bound_nonneg _
  have hsq : ∀ x, sq_le_sum_norm_pow_sq (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max map_coefficient_eq 1 ^ (1 / k)) * U.vanishing_of_torsion_vanishing (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by linarith [vector_bound_nonneg (U.p x)]
    unfold BoundaryClosedFlags.vanishing_of_torsion_vanishing
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + exists_bounded_radical_certificate (U.p x)) ^ (n + 1) := by
      unfold BoundaryClosedFlags.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have scaled_root_bound : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max map_coefficient_eq 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max map_coefficient_eq 1 * Real.exp (k * (s * φ x)) := by
        have := h_loc_2895 x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max map_coefficient_eq 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max map_coefficient_eq 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + exists_bounded_radical_certificate (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max map_coefficient_eq 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left scaled_root_bound (by positivity)
      _ = max map_coefficient_eq 1 ^ (1 / k) := by field_simp
  refine ⟨max map_coefficient_eq 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [vector_bound_nonneg (U.p x₀)]) _) (h_loc_10296 x₀))
  obtain ⟨F, ⟨h_arg_1971, hF0, -⟩, dimension_eq, -, h_ne_zero_533⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => h_arg_8090) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.paired_integrals_eq_diagonal (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max map_coefficient_eq 1 ^ (1 / k)) *
        U.paired_integrals_eq_diagonal (fun z => ‖F z‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exists_ad_nilpotent_eigenvector_of_row_pairings x x.2.1) bot_le
  rw [hsq] at h_ne_zero_533
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have tan_101 : 0 ≤ 1 + exists_bounded_radical_certificate (U.p x₀) := by linarith [vector_bound_nonneg (U.p x₀)]
  have hbound : U.paired_integrals_eq_diagonal (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max map_coefficient_eq 1 ^ (1 / k) *
        (max C₀ 0 * (1 + exists_bounded_radical_certificate (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (h_ne_zero_533.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have h_mem_664 : F ∈ U.exists_spanning_families_of_power_bound (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨h_arg_1971, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F h_mem_664 x₀ hx₀
  rw [dimension_eq, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg tan_101 _)) (Real.rpow_nonneg hb.le _)))
      hbound) (h_loc_10296 x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have ten_101 : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [ten_101, Real.rpow_neg hb.le] at *
  rw [ten_101]
  have h3 : 1 ≤ max map_coefficient_eq 1 ^ (1 / k) * max C₀ 0 * ((1 + exists_bounded_radical_certificate (U.p x₀)) ^ n * sq_le_sum_norm_pow_sq W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem radical_criteria_imply_binary_condition : differentiable_transition_condition := by
  intro hL hP hE n X _ U φ hU hφ
  have h_loc_6282 : U.SeparatedBasisData U.α := (hL.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.2.1
  have h_loc_25180 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span h_loc_6282
  obtain ⟨E, c, hlo_107⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact h_loc_25180)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have h_loc_7684 : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h_loc_10797 : U.IsMeromorphicUnitAtCusp (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ h_loc_25180)
  obtain ⟨⟨r, W', h_arg_2847, hW'⟩, -⟩ := hE n X U _ hU h_loc_10797
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with h_arg_13208
  have hV : ∀ i, V i ∈ U.derivation_coordinate_valuation (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => hlo_107 _ h_loc_7684 (W' i) (h_arg_2847 i)
  obtain ⟨r', W, h_arg_11539, h_le_2676⟩ := exists_monomial_family_norm_identity U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, h_loc_6421⟩ := h_arg_11539 j
    obtain ⟨h_loc_15032, hV0, C, hC⟩ := hV i
    rw [h_loc_6421]
    refine ⟨differentiable_point_germ_mul_1 (coordinate_monomial_germ U t) h_loc_15032, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := monomial_norm_sq_le_pow t (U.p x)
    have h2 := hC x hx
    rw [← radical_certificate_bound U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖graded_witt_substitution_bound t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, analytic_geometry, hC⟩ := weighted_family_comparison_1 hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have h_loc_5394 : sq_le_sum_norm_pow_sq V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * sq_le_sum_norm_pow_sq W' x := by
      simp only [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, h_arg_13208, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + exists_bounded_radical_certificate (U.p x)) ^ n * sq_le_sum_norm_pow_sq W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * sq_le_sum_norm_pow_sq W x := by rw [h_le_2676, h_loc_5394]; ring

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
