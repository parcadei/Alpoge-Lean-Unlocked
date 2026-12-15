import P.ExistsIntegralAdjointSeparator_M20730
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev is_term_mul (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def thi_100 (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem is_open_quotient_map_frame_matrix : IsOpenQuotientMap (thi_100 (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def affine_lie_morphism_of_torsion_fixed (x : UnitAddTorus d) : d → ℝ := Function.surjInv is_open_quotient_map_frame_matrix.surjective x
theorem siegel_lattice_addition_identity (t : d → ℝ) : ∃ m : d → ℤ, siegel_lattice_integrality (affine_lie_morphism_of_torsion_fixed (thi_100 t)) = siegel_lattice_integrality t + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := by
  have h : thi_100 (affine_lie_morphism_of_torsion_fixed (thi_100 t)) = thi_100 t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, affine_lie_morphism_of_torsion_fixed (thi_100 t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [siegel_lattice_integrality, hm, int_family_apply]⟩
theorem fourier_frame_formula (n : d → ℤ) (t : d → ℝ) : mFourier n (thi_100 t) = ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ siegel_lattice_integrality t) := by
  simp only [mFourier, thi_100, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [int_family_apply, siegel_lattice_integrality, mul_assoc]

def EquivariantAnalyticProjection (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + siegel_lattice_integrality (affine_lie_morphism_of_torsion_fixed x))
def paired_frame_bound_of_det (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂is_term_mul d
variable {G : (d → ℂ) → ℂ}
theorem hat_frame_matrix_mul (hp : EquivariantAnalyticProjection G) (w : d → ℂ) (t : d → ℝ) : hat G w (thi_100 t) = G (w + siegel_lattice_integrality t) := by
  obtain ⟨m, hm⟩ := siegel_lattice_addition_identity t
  rw [hat, hm, ← add_assoc, hp]
theorem hat_jointly_continuous (hc : Continuous G) (hp : EquivariantAnalyticProjection G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap is_open_quotient_map_frame_matrix).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, hat_frame_matrix_mul hp]
  unfold siegel_lattice_integrality; fun_prop
theorem integrable_hat (hc : Continuous G) (hp : EquivariantAnalyticProjection G) (w : d → ℂ) : Integrable (hat G w) (is_term_mul d) :=
  ((hat_jointly_continuous hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem paired_frame_eq_at_zero_of_comparisons (hp : EquivariantAnalyticProjection G) {w : d → ℂ} (hw : arithmetic_compatibility_of_three_comparisons w) : paired_frame_bound_of_det G w = paired_frame_bound_of_det G 0 := by
  rw [paired_frame_bound_of_det, paired_frame_bound_of_det, ← integral_add_right_eq_self (hat G 0) (thi_100 fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := is_open_quotient_map_frame_matrix.surjective x
  have : thi_100 t + (thi_100 fun i => (w i).re) = thi_100 (t + fun i => (w i).re) := by ext i; simp [thi_100]
  rw [this, hat_frame_matrix_mul hp, hat_frame_matrix_mul hp]; congr 1
  ext i; apply Complex.ext <;> simp [siegel_lattice_integrality, hw i, add_comm]
theorem differentiable_paired_frame_along_line (he : complex_function_condition_2 G) (hp : EquivariantAnalyticProjection G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => paired_frame_bound_of_det G (p + ζ • q) := by
  intro h_loc_4676
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (hat_jointly_continuous he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + siegel_lattice_integrality (affine_lie_morphism_of_torsion_fixed x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall h_loc_4676 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := is_term_mul d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds h_loc_4676 one_pos)
    (Eventually.of_forall fun ζ => (integrable_hat he.1 hp _).1) (integrable_hat he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ h_loc_4676
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem paired_frame_eq_at_zero (he : complex_function_condition_2 G) (hp : EquivariantAnalyticProjection G) (w : d → ℂ) : paired_frame_bound_of_det G w = paired_frame_bound_of_det G 0 := by
  have := eq_zero_of_vanishes_on_real ((differentiable_paired_frame_along_line he hp (siegel_lattice_integrality fun i => (w i).re) (siegel_lattice_integrality fun i => (w i).im)).sub_const (paired_frame_bound_of_det G 0))
    (fun x => sub_eq_zero.2 (paired_frame_eq_at_zero_of_comparisons hp fun i => by simp [siegel_lattice_integrality])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [siegel_lattice_integrality]
theorem vanishing_of_translation_law (he : complex_function_condition_2 G) (hp : EquivariantAnalyticProjection G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : paired_frame_bound_of_det G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.analytic_eq_zero_of_vanishing (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (hat_jointly_continuous he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂is_term_mul d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂is_term_mul d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := is_open_quotient_map_frame_matrix.surjective x
      rw [fourier_frame_formula, hat_frame_matrix_mul hp, hat_frame_matrix_mul hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * paired_frame_bound_of_det G w = 0
    rw [paired_frame_eq_at_zero he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (thi_100 fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [hat_frame_matrix_mul hp, zero_add, ← hy.eq] at this
theorem has_sum_zero_frequency_fiber {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n ξ) ⬝ᵥ siegel_lattice_integrality t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := is_open_quotient_map_frame_matrix.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [fourier_frame_formula] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (is_term_mul d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (is_term_mul d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end SiegelGeometry.number_field_prime_condition_16
