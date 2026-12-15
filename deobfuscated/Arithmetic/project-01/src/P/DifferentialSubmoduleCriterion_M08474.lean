module
public import P.SiegelTransformActionLaws_M48005
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def complexify_vector (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def to_unit_add_torus (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def real_coordinate_domain : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def fourier_character_1 (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (complex_of_integer_vector k ⬝ᵥ z))

private lemma continuous_complexify_vector_1 : Continuous (complexify_vector (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma complexify_vector_add_int (x : Fin g → ℝ) (m : Fin g → ℤ) :
    complexify_vector (x + fun j => (m j : ℝ)) = complexify_vector x + complex_of_integer_vector m := by
  funext j; simp [complexify_vector, complex_of_integer_vector]

private lemma is_open_quotient_map_to_torus : IsOpenQuotientMap (to_unit_add_torus (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def torus_function_value (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv is_open_quotient_map_to_torus.surjective t)

private lemma periodic_lift_apply (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    torus_function_value P (to_unit_add_torus x) = P x := by
  set y := Function.surjInv is_open_quotient_map_to_torus.surjective (to_unit_add_torus x)
  have hy : to_unit_add_torus y = to_unit_add_torus x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma continuous_periodic_descent (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (torus_function_value P) := by
  rw [← is_open_quotient_map_to_torus.continuous_comp_iff]
  have h : torus_function_value P ∘ to_unit_add_torus = P := funext (periodic_lift_apply P hP)
  rw [h]
  exact hPc

private lemma measurable_fundamental_cube : MeasurableSet (real_coordinate_domain (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma fourier_coordinate_identity : real_coordinate_domain (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma volume_unit_cell : volume (real_coordinate_domain (g := g)) = 1 := by
  simp [real_coordinate_domain, volume_pi_pi, Real.volume_Ioc]

private lemma integrable_on_unit_cell {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F real_coordinate_domain :=
  (hF.continuousOn.integrableOn_Icc).mono_set fourier_coordinate_identity

private lemma pi_ioc_eq_unit_cell :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = real_coordinate_domain := by
  ext x; simp [real_coordinate_domain]

private lemma integral_periodic_eq_integral_unit_cell (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, torus_function_value P t = ∫ x in real_coordinate_domain, P x := by
  rw [integral_preimage _ 0, pi_ioc_eq_unit_cell]
  congr 1 with x
  exact periodic_lift_apply P hP x

private lemma periodic_integral_translate (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in real_coordinate_domain, P (t + x) = ∫ x in real_coordinate_domain, P x := by
  have h_loc_11712 : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← integral_periodic_eq_integral_unit_cell P hP, ← integral_periodic_eq_integral_unit_cell (fun x => P (t + x)) h_loc_11712]
  have h : ∀ s, torus_function_value (fun x => P (t + x)) s = torus_function_value P (to_unit_add_torus t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := is_open_quotient_map_to_torus.surjective s
    rw [periodic_lift_apply _ h_loc_11712]
    have : to_unit_add_torus t + to_unit_add_torus x = to_unit_add_torus (t + x) := rfl
    rw [this, periodic_lift_apply _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (torus_function_value P) (to_unit_add_torus t)

private lemma single_eq_smul_single_one_1 (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma differentiable_translated_cube_integral (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in real_coordinate_domain, h (complexify_vector x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have is_unit_of_matrix_base_change : Continuous (fun p : (Fin g → ℝ) × ℂ => complexify_vector p.1 + (w + p.2 • e)) :=
    (continuous_complexify_vector_1.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => complexify_vector p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image is_unit_of_matrix_base_change
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (complexify_vector x + (w + s • e))) :=
    fun s => hd.continuous.comp (continuous_complexify_vector_1.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (complexify_vector x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (complexify_vector x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (complexify_vector x + (w + s • e))) s =
        fderiv ℂ h (complexify_vector x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => complexify_vector x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (complexify_vector x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (complexify_vector x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (continuous_complexify_vector_1.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (complexify_vector x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (integrable_on_unit_cell (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem measurable_fundamental_cube).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨fourier_coordinate_identity hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact integrable_on_unit_cell continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma cube_integral_coordinate_shift (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + complex_of_integer_vector m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in real_coordinate_domain, h (complexify_vector x + (w + s • Pi.single j 1)) =
      ∫ x in real_coordinate_domain, h (complexify_vector x + w) := by
  set φ := fun s : ℂ => ∫ x in real_coordinate_domain, h (complexify_vector x + (w + s • Pi.single j 1)) with hφ
  have h_diff_31 := differentiable_translated_cube_integral h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (complexify_vector (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (complexify_vector x + (w + s • Pi.single j 1)) := by
      intro x m; rw [complexify_vector_add_int, add_right_comm, hp]
    have key := periodic_integral_translate (fun x => h (complexify_vector x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have wed_100 : ∀ x : Fin g → ℝ, complexify_vector (Pi.single j t + x) + (w + s • Pi.single j 1) =
        complexify_vector x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [complexify_vector]; ring
      · simp [complexify_vector, hi]
    simp only [wed_100] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (h_diff_31 s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => h_diff_31 s) hderiv s 0
  simpa [hφ] using this

private lemma cube_integral_complex_translate (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + complex_of_integer_vector m) = h z) (w : Fin g → ℂ) :
    ∫ x in real_coordinate_domain, h (complexify_vector x + w) = ∫ x in real_coordinate_domain, h (complexify_vector x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in real_coordinate_domain, h (complexify_vector x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in real_coordinate_domain, h (complexify_vector x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), single_eq_smul_single_one_1,
        cube_integral_coordinate_shift h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma summable_prod_integer_coordinates :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_mem_588 := summable_prod_integer_coordinates g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_mem_588 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_exp_neg_two_pi_abs :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma integer_dot_complexify (k : Fin g → ℤ) (x : Fin g → ℝ) :
    complex_of_integer_vector k ⬝ᵥ complexify_vector x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [complex_of_integer_vector, complexify_vector, dotProduct]

private lemma fourier_character_add (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    fourier_character_1 k (z + z') = fourier_character_1 k z * fourier_character_1 k z' := by
  simp only [fourier_character_1, dotProduct_add, mul_add, exp_add]

private lemma fourier_character_add_freq (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    fourier_character_1 (k + l) z = fourier_character_1 k z * fourier_character_1 l z := by
  have h : complex_of_integer_vector (k + l) = complex_of_integer_vector k + complex_of_integer_vector l := by funext j; simp [complex_of_integer_vector]
  simp only [fourier_character_1, h, add_dotProduct, mul_add, exp_add]

private lemma fourier_character_zero_frequency (z : Fin g → ℂ) : fourier_character_1 0 z = 1 := by
  simp [fourier_character_1, complex_of_integer_vector, dotProduct]

private lemma fourier_character_apply_zero (k : Fin g → ℤ) : fourier_character_1 k 0 = 1 := by
  simp [fourier_character_1]

private lemma fourier_character_neg_mul_1 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    fourier_character_1 (-k) z * fourier_character_1 k z = 1 := by
  rw [← fourier_character_add_freq, neg_add_cancel, fourier_character_zero_frequency]

private lemma fourier_character_integer_vector (k m : Fin g → ℤ) : fourier_character_1 k (complex_of_integer_vector m) = 1 := by
  have h : complex_of_integer_vector k ⬝ᵥ complex_of_integer_vector m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [complex_of_integer_vector, dotProduct]
  rw [fourier_character_1, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma norm_fourier_character (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖fourier_character_1 k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [fourier_character_1, Complex.norm_exp]
  congr 1
  simp [complex_of_integer_vector, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma norm_fourier_character_real (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖fourier_character_1 k (complexify_vector x)‖ = 1 := by
  rw [norm_fourier_character]
  simp [complexify_vector]

private lemma differentiable_fourier_character (k : Fin g → ℤ) : Differentiable ℂ (fourier_character_1 k) := by
  unfold fourier_character_1 dotProduct
  fun_prop

private lemma fourier_torus_eq_character (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (to_unit_add_torus x) = fourier_character_1 k (complexify_vector x) := by
  simp only [mFourier, ContinuousMap.coe_mk, to_unit_add_torus, fourier_coe_apply, fourier_character_1,
    integer_dot_complexify]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def fourier_coefficient (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in real_coordinate_domain, fourier_character_1 (-k) (complexify_vector x) * f (complexify_vector x)

private lemma fourier_integral_translate (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + complex_of_integer_vector m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in real_coordinate_domain, fourier_character_1 (-k) (complexify_vector x) * f (complexify_vector x + w) =
      fourier_character_1 k w * fourier_coefficient f k := by
  have hh : Differentiable ℂ (fun z => fourier_character_1 (-k) z * f z) :=
    (differentiable_fourier_character _).mul hd
  have h_loc_4681 : ∀ z (m : Fin g → ℤ), fourier_character_1 (-k) (z + complex_of_integer_vector m) * f (z + complex_of_integer_vector m) =
      fourier_character_1 (-k) z * f z := by
    intro z m; rw [fourier_character_add, fourier_character_integer_vector, mul_one, hp]
  have key := cube_integral_complex_translate (fun z => fourier_character_1 (-k) z * f z) hh h_loc_4681 w
  simp only [fourier_character_add] at key
  rw [fourier_coefficient, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := fourier_character_neg_mul_1 k w
  linear_combination (-(fourier_character_1 (-k) (complexify_vector x) * f (complexify_vector x + w))) * h1

private lemma fourier_coeff_exponential_decay (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + complex_of_integer_vector m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖fourier_coefficient f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have is_unit_of_matrix_base_change : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      complexify_vector p.1 + I • complexify_vector p.2) :=
    (continuous_complexify_vector_1.comp continuous_fst).add
      ((continuous_complexify_vector_1.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => complexify_vector p.1 + I • complexify_vector p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image is_unit_of_matrix_base_change
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with h_arg_2900
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := fourier_integral_translate f hd hp k (I • complexify_vector y)
  have hc : fourier_coefficient f k = fourier_character_1 (-k) (I • complexify_vector y) *
      ∫ x in real_coordinate_domain, fourier_character_1 (-k) (complexify_vector x) * f (complexify_vector x + I • complexify_vector y) := by
    rw [key, ← mul_assoc, fourier_character_neg_mul_1, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • complexify_vector y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, complexify_vector, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖fourier_character_1 (-k) (I • complexify_vector y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [norm_fourier_character]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in real_coordinate_domain, fourier_character_1 (-k) (complexify_vector x) *
      f (complexify_vector x + I • complexify_vector y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := real_coordinate_domain (g := g))
      (C := M) (by simp [volume_unit_cell]) (f := fun x => fourier_character_1 (-k) (complexify_vector x) *
        f (complexify_vector x + I • complexify_vector y)) fun x hx => by
      rw [norm_mul, norm_fourier_character_real, one_mul]
      exact hM _ ⟨(x, y), ⟨fourier_coordinate_identity hx, hy⟩, rfl⟩
    simpa [Measure.real, volume_unit_cell] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma has_sum_periodic_fourier_series (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + complex_of_integer_vector m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => fourier_coefficient f k * fourier_character_1 k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (complexify_vector x + z) with h_loc_20177
  have hPc : Continuous P := hd.continuous.comp (continuous_complexify_vector_1.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [complexify_vector_add_int, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨torus_function_value P, continuous_periodic_descent P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = fourier_coefficient f k * fourier_character_1 k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [pi_ioc_eq_unit_cell, mul_comm, ← fourier_integral_translate f hd hp k z]
    congr 1 with x
    change mFourier (-k) (to_unit_add_torus x) • torus_function_value P (to_unit_add_torus x) = _
    rw [periodic_lift_apply P hP, fourier_torus_eq_character, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with h_loc_18331
  obtain ⟨M, hM⟩ := fourier_coeff_exponential_decay f hd hp R (by positivity)
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have h_loc_7630 : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (summable_prod_integer_coordinates g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => summable_exp_neg_two_pi_abs).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded h_loc_7630 fun k => ?_
    rw [hcoeff, norm_mul, norm_fourier_character, ← Real.exp_sum]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [h_loc_18331, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖fourier_coefficient f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr parabolic_lie_automorphism_exp_of_nilpotent_ad) first_period_eq
  have key := hasSum_mFourier_series_apply_of_summable hsum (to_unit_add_torus 0)
  have h0 : complexify_vector (0 : Fin g → ℝ) = 0 := by funext j; simp [complexify_vector]
  convert key using 1
  · funext k
    rw [hcoeff, fourier_torus_eq_character, smul_eq_mul, h0, fourier_character_apply_zero, mul_one]
  · change _ = torus_function_value P (to_unit_add_torus 0)
    rw [periodic_lift_apply P hP]
    simp [P, h0]

private lemma theta_fourier_coeff_shift {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : theta_transformation_law_2 a τ f) (k m : Fin g → ℤ) :
    fourier_character_1 k (τ *ᵥ complex_of_integer_vector m) * fourier_coefficient f k =
      exp (-(Real.pi * I * a * (complex_of_integer_vector m ⬝ᵥ τ *ᵥ complex_of_integer_vector m))) *
        fourier_coefficient f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + complex_of_integer_vector m) = f z := fun z m => (hf.2 m z).1
  rw [← fourier_integral_translate f hf.1 hp k, fourier_coefficient, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (complexify_vector x)).2]
  have hm : complex_of_integer_vector (-((a : ℤ) • m)) = -((a : ℂ) • complex_of_integer_vector m) := by
    funext j; simp [complex_of_integer_vector]
  have h1 : fourier_character_1 (-(k + (a : ℤ) • m)) (complexify_vector x) = fourier_character_1 (-k) (complexify_vector x) *
      exp (-(2 * Real.pi * I * a * (complex_of_integer_vector m ⬝ᵥ complexify_vector x))) := by
    rw [neg_add, fourier_character_add_freq]
    congr 1
    rw [fourier_character_1, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma dot_product_mul_vec_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma symmetric_quadratic_form_add_smul {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := dot_product_mul_vec_symm hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def theta_fourier_coefficient (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  fourier_coefficient f k * exp (-(Real.pi * I / a * (complex_of_integer_vector k ⬝ᵥ τ *ᵥ complex_of_integer_vector k)))

private lemma normalized_theta_coeff_periodic {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : theta_transformation_law_2 a τ f) (k m : Fin g → ℤ) :
    theta_fourier_coefficient a τ f (k + (a : ℤ) • m) = theta_fourier_coefficient a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := theta_fourier_coeff_shift hf k m
  set A := Real.pi * I * a * (complex_of_integer_vector m ⬝ᵥ τ *ᵥ complex_of_integer_vector m)
  have hc : fourier_coefficient f (k + (a : ℤ) • m) =
      exp A * fourier_character_1 k (τ *ᵥ complex_of_integer_vector m) * fourier_coefficient f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have wed_100 : complex_of_integer_vector (k + (a : ℤ) • m) = complex_of_integer_vector k + (a : ℂ) • complex_of_integer_vector m := by
    funext j; simp [complex_of_integer_vector]
  rw [theta_fourier_coefficient, theta_fourier_coefficient, hc, wed_100, symmetric_quadratic_form_add_smul hτ, fourier_character_1]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem differential_submodule_criterion : mv_polynomial_filtration_condition := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + complex_of_integer_vector m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have h_loc_5812 : r = r' := by exact_mod_cast h1
    subst h_loc_5812
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have h_loc_5629 : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      theta_fourier_coefficient a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      fourier_coefficient f (idx (u, n)) * fourier_character_1 (idx (u, n)) z := by
    intro z u n
    have h_loc_11713 : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← normalized_theta_coeff_periodic ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← h_loc_11713]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • complex_of_integer_vector (idx (u, n)) := by
      funext j
      simp only [complex_of_integer_vector, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, theta_fourier_coefficient, fourier_character_1, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, theta_fourier_coefficient a τ f (fun j => ((u j : ℕ) : ℤ)) •
      theta_lattice_summand_1 a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := has_sum_periodic_fourier_series f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have hlo_133 : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => fourier_coefficient f k * fourier_character_1 k z) ∘ e) (u, n))
          (theta_fourier_coefficient a τ f (fun j => ((u j : ℕ) : ℤ)) *
            theta_lattice_summand_1 a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [theta_lattice_summand_1, ← tsum_mul_left]
      exact tsum_congr fun n => h_loc_5629 z u n
    have hsum := hs.prod_fiberwise hlo_133
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end w_arith.AbelianHeights_1
