import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w_arith.Hyperbolic_1.DerivativeEstimates

variable {n : ℕ}

private lemma cont_diff_of_tsupport_subset {Ω : Set (Space_1 n)} {F : Space_1 n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma continuous_mul_of_tsupport_subset_1 {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {F G : Space_1 n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (h_mem_2487.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem analytic_domain_smooth_mul {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u θ : Space_1 n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : analytic_on_domain_1 Ω θ) : analytic_on_domain_1 Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨cont_diff_of_tsupport_subset (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (h_mem_2487.mem_nhds hy)).mul h1.contDiffAt

theorem analytic_on_conjugate {Ω : Set (Space_1 n)} {θ : Space_1 n → ℂ} (hθ : analytic_on_domain_1 Ω θ) :
    analytic_on_domain_1 Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem directional_derivative_conj {θ : Space_1 n → ℂ} {y : Space_1 n} (hθ : DifferentiableAt ℝ θ y) (v : Space_1 n) :
    exists_real_invertible_intertwiner (fun z => conj (θ z)) y v = conj (directional_derivative θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [exists_real_invertible_intertwiner, directional_derivative, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integrable_and_integration_by_parts {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g θ : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : analytic_on_domain_1 Ω θ) (w : Space_1 n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have mem_bot_of_is_algebraic : ContinuousOn g Ω := hg.continuousOn
  have con_105 : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen h_mem_2487 le_rfl).clm_apply continuousOn_const)
  have h_le_5931 : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have ist_101 : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (continuous_mul_of_tsupport_subset_1 h_mem_2487 mem_bot_of_is_algebraic h_le_5931 hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have ite_101 : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (continuous_mul_of_tsupport_subset_1 h_mem_2487 con_105 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have ite_102 : Integrable (fun y => g y * θ y) :=
    (continuous_mul_of_tsupport_subset_1 h_mem_2487 mem_bot_of_is_algebraic h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨ist_101, ite_101, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ite_101 ist_101 ite_102 ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (h_mem_2487.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem integral_directional_derivative_parts {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g θ : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : analytic_on_domain_1 Ω θ) (v : Space_1 n) :
    ∫ y, g y * directional_derivative θ y v = -∫ y, directional_derivative g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_and_integration_by_parts h_mem_2487 hg hθ v
  obtain ⟨evr_100, blm_100, def_100⟩ := integrable_and_integration_by_parts h_mem_2487 hg hθ (I • v)
  have e1 : (fun y => g y * directional_derivative θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [directional_derivative]; ring
  have e2 : (fun y => directional_derivative g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [directional_derivative]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (evr_100.const_mul _), integral_add (a2.const_mul _)
    (blm_100.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, def_100]
  ring

theorem directional_integration_by_parts {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g θ : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : analytic_on_domain_1 Ω θ) (v : Space_1 n) :
    ∫ y, g y * exists_real_invertible_intertwiner θ y v = -∫ y, exists_real_invertible_intertwiner g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_and_integration_by_parts h_mem_2487 hg hθ v
  obtain ⟨evr_100, blm_100, def_100⟩ := integrable_and_integration_by_parts h_mem_2487 hg hθ (I • v)
  have e1 : (fun y => g y * exists_real_invertible_intertwiner θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [exists_real_invertible_intertwiner]; ring
  have e2 : (fun y => exists_real_invertible_intertwiner g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [exists_real_invertible_intertwiner]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (evr_100.const_mul _), integral_add (a2.const_mul _)
    (blm_100.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, def_100]
  ring

private lemma cont_diff_on_directional_derivative {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space_1 n) : ContDiffOn ℝ ∞ (fun y => directional_derivative g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen h_mem_2487 (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [directional_derivative]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma directional_derivative_comm {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : Space_1 n} (hy : y ∈ Ω) (a c : Space_1 n) :
    directional_derivative (fun z => directional_derivative g z c) y a = directional_derivative (fun z => directional_derivative g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (h_mem_2487.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have h_diff_20 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : Space_1 n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply h_diff_20 (differentiableAt_const u)]
    simp
  have hdu : ∀ u : Space_1 n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => h_diff_20.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : Space_1 n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [directional_derivative]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem integral_directional_derivative_product {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {g θ : Space_1 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : analytic_on_domain_1 Ω θ) (j k : Fin n) :
    ∫ y, (directional_derivative g y (drop_nonpos_of_zero_direction k) * directional_derivative θ y (drop_nonpos_of_zero_direction j) - directional_derivative g y (drop_nonpos_of_zero_direction j) * directional_derivative θ y (drop_nonpos_of_zero_direction k)) = 0 := by
  have hk := cont_diff_on_directional_derivative h_mem_2487 hg (drop_nonpos_of_zero_direction k)
  have hj := cont_diff_on_directional_derivative h_mem_2487 hg (drop_nonpos_of_zero_direction j)
  have ist_101 : Integrable (fun y => directional_derivative g y (drop_nonpos_of_zero_direction k) * directional_derivative θ y (drop_nonpos_of_zero_direction j)) := by
    obtain ⟨a1, -, -⟩ := integrable_and_integration_by_parts h_mem_2487 (hk.of_le (by simp)) hθ (drop_nonpos_of_zero_direction j)
    obtain ⟨evr_100, -, -⟩ := integrable_and_integration_by_parts h_mem_2487 (hk.of_le (by simp)) hθ (I • drop_nonpos_of_zero_direction j)
    have : (fun y => directional_derivative g y (drop_nonpos_of_zero_direction k) * directional_derivative θ y (drop_nonpos_of_zero_direction j)) = fun y =>
        (1 / 2 : ℂ) * (directional_derivative g y (drop_nonpos_of_zero_direction k) * fderiv ℝ θ y (drop_nonpos_of_zero_direction j)) +
          (I / 2) * (directional_derivative g y (drop_nonpos_of_zero_direction k) * fderiv ℝ θ y (I • drop_nonpos_of_zero_direction j)) := by
      funext y; simp only [directional_derivative]; ring
    rw [this]; exact (a1.const_mul _).add (evr_100.const_mul _)
  have ite_101 : Integrable (fun y => directional_derivative g y (drop_nonpos_of_zero_direction j) * directional_derivative θ y (drop_nonpos_of_zero_direction k)) := by
    obtain ⟨a1, -, -⟩ := integrable_and_integration_by_parts h_mem_2487 (hj.of_le (by simp)) hθ (drop_nonpos_of_zero_direction k)
    obtain ⟨evr_100, -, -⟩ := integrable_and_integration_by_parts h_mem_2487 (hj.of_le (by simp)) hθ (I • drop_nonpos_of_zero_direction k)
    have : (fun y => directional_derivative g y (drop_nonpos_of_zero_direction j) * directional_derivative θ y (drop_nonpos_of_zero_direction k)) = fun y =>
        (1 / 2 : ℂ) * (directional_derivative g y (drop_nonpos_of_zero_direction j) * fderiv ℝ θ y (drop_nonpos_of_zero_direction k)) +
          (I / 2) * (directional_derivative g y (drop_nonpos_of_zero_direction j) * fderiv ℝ θ y (I • drop_nonpos_of_zero_direction k)) := by
      funext y; simp only [directional_derivative]; ring
    rw [this]; exact (a1.const_mul _).add (evr_100.const_mul _)
  rw [integral_sub ist_101 ite_101, integral_directional_derivative_parts h_mem_2487 (hk.of_le (by simp)) hθ,
    integral_directional_derivative_parts h_mem_2487 (hj.of_le (by simp)) hθ]
  have : (fun y => directional_derivative (fun z => directional_derivative g z (drop_nonpos_of_zero_direction k)) y (drop_nonpos_of_zero_direction j) * θ y) =
      fun y => directional_derivative (fun z => directional_derivative g z (drop_nonpos_of_zero_direction j)) y (drop_nonpos_of_zero_direction k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [directional_derivative_comm h_mem_2487 hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end w_arith.Hyperbolic_1.DerivativeEstimates
