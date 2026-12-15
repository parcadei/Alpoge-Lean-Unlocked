module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def symmetric_matrix_linear_map : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma lattice_linear_map_apply (w : ℂ) :
    symmetric_matrix_linear_map L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [symmetric_matrix_linear_map, Complex.real_smul]

private lemma symmetric_matrix_map_injective : Function.Injective (symmetric_matrix_linear_map L) := by
  intro a b h
  rw [lattice_linear_map_apply, lattice_linear_map_apply] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma period_map_surjective : Function.Surjective (symmetric_matrix_linear_map L) :=
  (LinearMap.injective_iff_surjective (f := (symmetric_matrix_linear_map L : ℂ →ₗ[ℝ] ℂ))).1 (symmetric_matrix_map_injective L)

private lemma det_period_map :
    (symmetric_matrix_linear_map L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lattice_linear_map_apply]

private lemma lattice_coordinates_eq {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = symmetric_matrix_linear_map L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := symmetric_matrix_map_injective L (by rw [← h, lattice_linear_map_apply]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def complex_domain : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def weierstrass_domain : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma is_open_weierstrass_domain : IsOpen complex_domain :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma volume_real_half_domain : volume.real complex_domain = 1 / 2 := by
  have : complex_domain = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [complex_domain, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma volume_domain_diff_eq_zero : volume (weierstrass_domain \ complex_domain) = 0 := by
  have hsub : weierstrass_domain \ complex_domain ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [complex_domain, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def weierstrass_coordinate_2 (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (symmetric_matrix_linear_map L w) - W.b₂ / 12

private lemma cubic_eq_weierstrass_deriv_sq {W : WeierstrassCurve ℂ} (hL : is_period_pair W L) {w : ℂ}
    (hw : symmetric_matrix_linear_map L w ∉ L.lattice) :
    twoCubic_1 W (weierstrass_coordinate_2 L W w) = L.derivWeierstrassP (symmetric_matrix_linear_map L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, weierstrass_coordinate_2, twoCubic_1, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma has_fderiv_at_weierstrass_param (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : symmetric_matrix_linear_map L w ∉ L.lattice) :
    HasFDerivAt (weierstrass_coordinate_2 L W)
      ((L.derivWeierstrassP (symmetric_matrix_linear_map L w) • ContinuousLinearMap.id ℝ ℂ).comp (symmetric_matrix_linear_map L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (symmetric_matrix_linear_map L w)) (symmetric_matrix_linear_map L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (symmetric_matrix_linear_map L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma abs_det_complex_smul_period_map (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (symmetric_matrix_linear_map L)).det| =
      ‖p‖ ^ 2 * |(symmetric_matrix_linear_map L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (symmetric_matrix_linear_map L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma map_not_mem_lattice {w : ℂ} (hw : w ∈ complex_domain) : symmetric_matrix_linear_map L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := lattice_coordinates_eq L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma inj_on_weierstrass_param (hF : sharp_szpiro_conjecture_3) (W : WeierstrassCurve ℂ) :
    InjOn (weierstrass_coordinate_2 L W) complex_domain := by
  intro a ha b hb hab
  have he : L.weierstrassP (symmetric_matrix_linear_map L a) = L.weierstrassP (symmetric_matrix_linear_map L b) := by
    simpa [weierstrass_coordinate_2] using hab
  have ha' := map_not_mem_lattice L ha
  have hb' := map_not_mem_lattice L hb
  obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds, ha4⟩ := ha
  obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := lattice_coordinates_eq L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have form_nonneg_of_mem : n = 0 := by omega
    subst hm0 form_nonneg_of_mem
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := lattice_coordinates_eq L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma compl_period_image_subset_boundary_image (hF : sharp_szpiro_conjecture_3) (W : WeierstrassCurve ℂ) :
    (weierstrass_coordinate_2 L W '' complex_domain)ᶜ ⊆
      weierstrass_coordinate_2 L W '' {w | w ∈ weierstrass_domain \ complex_domain ∧ symmetric_matrix_linear_map L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := period_map_surjective L z
  have key : ∀ v : ℂ, v ∈ weierstrass_domain → symmetric_matrix_linear_map L v ∉ L.lattice →
      L.weierstrassP (symmetric_matrix_linear_map L v) = L.weierstrassP (symmetric_matrix_linear_map L w) →
      x ∈ weierstrass_coordinate_2 L W '' {w | w ∈ weierstrass_domain \ complex_domain ∧ symmetric_matrix_linear_map L w ∉ L.lattice} := by
    intro v wed_100 h_ne_zero_17 hvp
    have hxv : weierstrass_coordinate_2 L W v = x := by rw [weierstrass_coordinate_2, hvp, hzx]; ring
    exact ⟨v, ⟨⟨wed_100, fun h_mem_2323 => hx ⟨v, h_mem_2323, hxv⟩⟩, h_ne_zero_17⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := symmetric_matrix_linear_map L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (symmetric_matrix_linear_map L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have harnack_imaginary_part := Int.fract_lt_one w.re
  have analytic_polynomial_condition_of_special_linear := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have wed_100 : symmetric_matrix_linear_map L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, lattice_linear_map_apply, lattice_linear_map_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, harnack_imaginary_part.le, analytic_polynomial_condition_of_special_linear, hb⟩ ?_ ?_ <;> rw [wed_100]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have wed_100 : symmetric_matrix_linear_map L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, lattice_linear_map_apply, lattice_linear_map_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [wed_100]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma finite_two_cubic_zero_set_1 (W : WeierstrassCurve ℂ) :
    {x | twoCubic_1 W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, twoCubic_1]

private lemma finite_vanishing_hom_set (hF : sharp_szpiro_conjecture_3) {W : WeierstrassCurve ℂ}
    (hL : is_period_pair W L) :
    {w | w ∈ complex_domain ∧ L.derivWeierstrassP (symmetric_matrix_linear_map L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((finite_two_cubic_zero_set_1 W).subset ?_)
    ((inj_on_weierstrass_param L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨h_loc_11357, hw0⟩, rfl⟩
  simp [cubic_eq_weierstrass_deriv_sq L hL (map_not_mem_lattice L h_loc_11357), hw0]

theorem dedekind_weierstrass_identity : sharp_szpiro_conjecture_implication := by
  intro hF W L hL
  have h_loc_13536 : volume (weierstrass_coordinate_2 L W '' complex_domain)ᶜ = 0 :=
    measure_mono_null (compl_period_image_subset_boundary_image L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (has_fderiv_at_weierstrass_param L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) volume_domain_diff_eq_zero))
  have h1 : ∫ x, ‖twoCubic_1 W x‖⁻¹ = ∫ x in weierstrass_coordinate_2 L W '' complex_domain, ‖twoCubic_1 W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 h_loc_13536).symm
  rw [curveArea_1, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    is_open_weierstrass_domain.measurableSet
    (fun w hw => (has_fderiv_at_weierstrass_param L W (map_not_mem_lattice L hw)).hasFDerivWithinAt)
    (inj_on_weierstrass_param L hF W)]
  have int_109 := (finite_vanishing_hom_set L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(symmetric_matrix_linear_map L).det|) is_open_weierstrass_domain.measurableSet ?_]
  · rw [setIntegral_const, volume_real_half_domain, period_pair_height, det_period_map, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 int_109] with w hw h_loc_11357
    have hp : L.derivWeierstrassP (symmetric_matrix_linear_map L w) ≠ 0 := fun h => hw ⟨h_loc_11357, h⟩
    rw [abs_det_complex_smul_period_map, cubic_eq_weierstrass_deriv_sq L hL (map_not_mem_lattice L h_loc_11357), smul_eq_mul, norm_pow]
    field_simp

end Corollaries_1
