module

public import P.SmulEqLeftMulMatrix_M44585
import P.IntegrableMulOnFundamentalInterval_M68411
import P.DistDiscretizationLe_M06609
import P.IsClosedSubmoduleLe_M72803

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone

theorem add_eq_witt_sum (x y : Mri_100 L) : x ⊞₂ y = pol_100 x y := by
  have hx : dist (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact IntegralBounds_1.dist_midpoint_left_1 x y
  have hy : dist (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) y = 1 / 2 * dist x y := by
    rw [filtration_sum_comm, dist_comm, dist_comm x y]; exact IntegralBounds_1.dist_midpoint_left_1 y x
  have h := Had_100.dist_midpoint_sq_le x y (eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y))
  rw [hx, hy] at h
  have hm : Had_100.mid x y = eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := eval_weighted_homogeneous_scale (1 / 2) (pol_100 x y)) (y := Had_100.mid x y)])).symm
  change (2 : ℝ≥0) • Had_100.mid x y = pol_100 x y
  rw [hm, smul_eq_left_mul_matrix, ← weighted_scale_mul]
  norm_num [weighted_scale_one]

theorem sum_step_eq_finset_sup (x y : Mri_100 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [add_eq_witt_sum, sum_split_function]

theorem independent_sum_matrix_estimate (x y : Mri_100 L) : matrix_family_bilinear_form x y = ∫ p, p.1 * p.2 ∂theta_add_two_smul x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = filtration_pairing x y
  rw [IntegralBounds_1.dist_zero_sq_eq_pairing, IntegralBounds_1.dist_zero_sq_eq_pairing, IntegralBounds_1.pairing_sub_self]
  ring

theorem theta_level_add_eq_map (x y : Mri_100 L) : (x ⊞₂ y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => p.1 + p.2 := by
  rw [add_eq_witt_sum]; exact quadratic_error_bound_3 x y

theorem filtration_degree_supermodular (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : Mri_100 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (x ⊞₂ y) := by
  rw [add_eq_witt_sum]
  exact filtration_estimate_of_finite_range deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem lipschitz_scaled_projection (A : ℝ≥0) : LipschitzWith 1 (prime_weight_bound_of_uniform_estimate A : Mri_100 L → Mri_100 L) := IntegralBounds_1.lipschitz_scaled_projection A

theorem dist_truncate_sq (A : ℝ≥0) (x : Mri_100 L) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.exists_computable_theta_level :=
  IntegralBounds_1.dist_truncate_sq A x

theorem dist_discretization_le {δ θ : ℝ} (hδ : 0 < δ) (x : Mri_100 L) : dist x (x.modular_transition δ θ hδ) ≤ δ * √(paired_integrals_eq_diagonal L) :=
  IntegralBounds_1.dist_discretization_le hδ x

theorem supermodular_degree_filtration_comparison (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Mri_100 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [add_eq_witt_sum]
  exact ⟨filtration_estimate_of_finite_range deg P h0 sup hx hy hx' hy', sum_step_mem hx hx' hy'⟩

theorem box_mono_2 {x x' y y' : Mri_100 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [add_eq_witt_sum, add_eq_witt_sum]
  intro c
  rw [sum_split_function, sum_split_function]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem sum_distribution_eq_map_add (x y : Mri_100 L) : theta_add_two_smul x (x ⊞₂ y) = (theta_add_two_smul x y).map fun p => (p.1, p.1 + p.2) := by
  rw [add_eq_witt_sum]; exact filtration_measure_sum x y

theorem scalar_action_add_left (x y : Mri_100 L) (c : ℝ) : x.represents_ultralimit_scalar_action c ⊞₂ y = (x ⊞₂ y).represents_ultralimit_scalar_action c := by
  rw [add_eq_witt_sum, add_eq_witt_sum]
  refine Mri_100.ext (funext fun d => ?_)
  simp only [shift_step, sum_split_function]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem add_const_eq_scalar_action (x : Mri_100 L) (c : ℝ) : x ⊞₂ const c = x.represents_ultralimit_scalar_action c := by
  have hc : (const c : Mri_100 L) = (const 0 : Mri_100 L).represents_ultralimit_scalar_action c :=
    Mri_100.ext (funext fun a => by simp only [shift_step, const_step, sub_nonpos])
  rw [hc, binary_sum_comm, scalar_action_add_left, ← zero_eq_mk_zero, zero_box_add_1]

theorem comp_id_1 (h : ThresholdIndexedPath id) (x : Mri_100 L) : comp id h x = x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [comp_step]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem smul_eq_comp (t : ℝ≥0) (h : ThresholdIndexedPath fun a => t * a) (x : Mri_100 L) : t • x = comp _ h x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [smul_eq_left_mul_matrix, unitriangular_reduction_step, comp_step]
  split_ifs with ht
  · subst ht
    rw [const_step]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem prime_weight_eq_comp (A : ℝ≥0) (h : ThresholdIndexedPath fun a => max (-A) (min A a)) (x : Mri_100 L) :
    prime_weight_bound_of_uniform_estimate A x = comp _ h x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [truncated_filtration_step, comp_step]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem dist_comp_sq_eq_integral (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x : Mri_100 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.exists_computable_theta_level :=
  IntegralBounds_1.dist_comp_sq_eq_integral φ ψ hφ hψ x

theorem lipschitz_with_comp {φ : ℝ → ℝ} (h : ThresholdIndexedPath φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Mri_100 L → Mri_100 L) := IntegralBounds_1.lipschitz_with_comp h hK

theorem tendsto_filtration_approx (x : Mri_100 L) : Tendsto (fun A : ℝ≥0 => prime_weight_bound_of_uniform_estimate A x) atTop (𝓝 x) :=
  IntegralBounds_1.tendsto_filtration_approx x

theorem dist_le_of_mutual_shift {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.represents_ultralimit_scalar_action δ)
    (h₂ : y ≤ x.represents_ultralimit_scalar_action δ) :
    dist x y ≤ δ * √(paired_integrals_eq_diagonal L) := IntegralBounds_1.dist_le_of_mutual_shift hδ h₁ h₂

theorem is_closed_submodule_le : IsClosed {p : Mri_100 L × Mri_100 L | p.1 ≤ p.2} := IntegralBounds_1.is_closed_submodule_le

theorem is_closed_step_membership {S : Set L} (hS : Con_101.is_algebraic_of_mem_adjoin_1 S ⊆ S) :
    IsClosed {x : Mri_100 L | ∀ a, x.step a ∈ S} :=
  IntegralBounds_1.is_closed_step_membership hS

private theorem second_derivative_add {φ ψ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) : ThresholdIndexedPath (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.finrank_span_aeval_le
  obtain ⟨D, hD⟩ := hψ.finrank_span_aeval_le
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem linear_growth_constant_nonneg {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem polynomial_backward_orbit_comp {φ k : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hk : ThresholdIndexedPath k) : ThresholdIndexedPath (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.finrank_span_aeval_le
  obtain ⟨D, hD⟩ := hk.finrank_span_aeval_le
  have analytic_geometry := linear_growth_constant_nonneg hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) analytic_geometry, mul_nonneg analytic_geometry (abs_nonneg a)]

private theorem weighted_norm_smul_2 {e : ℝ} (he : 0 ≤ e) : ThresholdIndexedPath fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem exists_inverse_regularized_function {F : ℝ → ℝ} (hF : ThresholdIndexedPath F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, ThresholdIndexedPath k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have height_linear_forms_le : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, height_linear_forms_le s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (height_linear_forms_le s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) tangent_size_one_of_height_axioms) h1, h2.trans (max_le hK rat_norm_inv_two_le_one)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem comp_congr_1 {φ φ' : ℝ → ℝ} {h : ThresholdIndexedPath φ} {h' : ThresholdIndexedPath φ'} (e : φ = φ') (V : Mri_100 L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem filtration_comp_comp {f g : ℝ → ℝ} (hf : ThresholdIndexedPath f) (hg : ThresholdIndexedPath g) (hgf : ThresholdIndexedPath (g ∘ f)) (V : Mri_100 L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine Mri_100.ext (funext fun a => ?_)
  simp only [comp_step]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem bilinear_form_comp_eq_integral (V z : Mri_100 L) {f : ℝ → ℝ} (hf : ThresholdIndexedPath f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (theta_add_two_smul V z) ∧
      matrix_family_bilinear_form (comp f hf V) z = ∫ p, f p.1 * p.2 ∂theta_add_two_smul V z := by
  have hl : theta_add_two_smul (comp f hf V) z = (theta_add_two_smul V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← comp_id_1 IntegralBounds_1.polynomial_backward_orbit_id z]
    rw [joint_measure_comp]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (theta_add_two_smul V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((theta_add_two_smul V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := IntegralBounds_1.int_101 (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [independent_sum_matrix_estimate, hl, integral_map hm hg]

private theorem pairing_comp_add_1 (V z : Mri_100 L) {φ ψ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ)
    (h : ThresholdIndexedPath (φ + ψ)) :
    matrix_family_bilinear_form (comp φ hφ V) z + matrix_family_bilinear_form (comp ψ hψ V) z = matrix_family_bilinear_form (comp (φ + ψ) h V) z := by
  obtain ⟨ist_101, e1⟩ := bilinear_form_comp_eq_integral V z hφ
  obtain ⟨ite_101, e2⟩ := bilinear_form_comp_eq_integral V z hψ
  rw [e1, e2, (bilinear_form_comp_eq_integral V z h).2, ← integral_add ist_101 ite_101]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem comp_add_distrib (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (x : Mri_100 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : matrix_family_bilinear_form a w + matrix_family_bilinear_form b w = matrix_family_bilinear_form w w := pairing_comp_add_1 x w hφ hψ h
  have ha : matrix_family_bilinear_form a a + matrix_family_bilinear_form b a = matrix_family_bilinear_form w a := pairing_comp_add_1 x a hφ hψ h
  have hb : matrix_family_bilinear_form a b + matrix_family_bilinear_form b b = matrix_family_bilinear_form w b := pairing_comp_add_1 x b hφ hψ h
  have := pairing_self_eq_norm_sq a; have := pairing_self_eq_norm_sq b; have := pairing_self_eq_norm_sq w; have := norm_add_sq_1 a b
  have := matrix_family_pairing_comm a w; have := matrix_family_pairing_comm b w; have := matrix_family_pairing_comm b a
  have e : isi_100 (a ⊞₂ b) ^ 2 = isi_100 w ^ 2 := by linarith
  refine (add_of_eventual_residue_model ?_ ?_).symm
  · nlinarith [matrix_norm_nonneg w, matrix_norm_nonneg (a ⊞₂ b)]
  · linarith

private theorem joint_integral_fst_invariant (V x : Mri_100 L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂theta_add_two_smul V x = ∫ p, G p.1 ∂theta_add_two_smul V V := by
  have h0 : ThresholdIndexedPath fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : Mri_100 L, ∫ p, G p.1 ∂theta_add_two_smul V y = ∫ p, G p.1 ∂theta_add_two_smul V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := Mri_100.ext (funext fun a => by
      rw [comp_step, comp_step]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : theta_add_two_smul V (comp _ h0 y) = (theta_add_two_smul V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← comp_id_1 IntegralBounds_1.polynomial_backward_orbit_id V]
      rw [joint_measure_comp]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem pairing_comp_add (W x : Mri_100 L) {g : ℝ → ℝ} (hg : ThresholdIndexedPath g) :
    matrix_family_bilinear_form (comp g hg W) (W ⊞₂ x) = matrix_family_bilinear_form (comp g hg W) W + matrix_family_bilinear_form (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨ist_101, e1⟩ := bilinear_form_comp_eq_integral W (W ⊞₂ x) hg
  obtain ⟨ite_101, e2⟩ := bilinear_form_comp_eq_integral W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (theta_add_two_smul W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((theta_add_two_smul W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [sum_distribution_eq_map_add] at ist_101 e1
  rw [integral_map hm hf] at e1
  have h_loc_7965 := (integrable_map_measure hf hm).1 ist_101
  have ite_102 : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (theta_add_two_smul W x) :=
    (h_loc_7965.sub ite_101).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂theta_add_two_smul W W = ∫ p, g p.1 * p.1 ∂theta_add_two_smul W x := by
    have := joint_integral_fst_invariant W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, joint_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (bilinear_form_comp_eq_integral W W hg).2, hW, ← integral_add ite_102 ite_101]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem pairing_add_of_complementary (y z : Mri_100 L) : matrix_family_bilinear_form y (y ⊞₂ z) = isi_100 y ^ 2 + matrix_family_bilinear_form y z := by
  have := dist_sq_eq_symm_integral y (y ⊞₂ z)
  rw [dist_add_right_1, norm_add_sq_1] at this
  linarith

private theorem comp_add_assoc (W x : Mri_100 L) {g : ℝ → ℝ} (hg : ThresholdIndexedPath g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have local_valuation_transfer_of_variable_family : ThresholdIndexedPath (g + id) := second_derivative_add hg IntegralBounds_1.polynomial_backward_orbit_id
  have h_loc_17032 := comp_add_distrib g id hg IntegralBounds_1.polynomial_backward_orbit_id local_valuation_transfer_of_variable_family W
  rw [comp_id_1] at h_loc_17032
  have log_height_add_le_of_finrank_le : ∀ z, matrix_family_bilinear_form (comp g hg W ⊞₂ W) z = matrix_family_bilinear_form (comp g hg W) z + matrix_family_bilinear_form W z := fun z => by
    rw [h_loc_17032, ← pairing_comp_add_1 W z hg IntegralBounds_1.polynomial_backward_orbit_id local_valuation_transfer_of_variable_family, comp_id_1]
  set c := comp g hg W
  have hS : matrix_family_bilinear_form c (W ⊞₂ x) = matrix_family_bilinear_form c W + matrix_family_bilinear_form c x := pairing_comp_add W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : isi_100 s ^ 2 =
      isi_100 c ^ 2 + isi_100 W ^ 2 + isi_100 x ^ 2 + 2 * matrix_family_bilinear_form W x + 2 * matrix_family_bilinear_form c W + 2 * matrix_family_bilinear_form c x := by
    rw [norm_add_sq_1, norm_add_sq_1, hS]; ring
  have e2 : isi_100 (c ⊞₂ W ⊞₂ x) ^ 2 =
      isi_100 c ^ 2 + isi_100 W ^ 2 + 2 * matrix_family_bilinear_form c W + isi_100 x ^ 2 + 2 * (matrix_family_bilinear_form c x + matrix_family_bilinear_form W x) := by
    rw [norm_add_sq_1, norm_add_sq_1, ← log_height_add_le_of_finrank_le]
  refine add_of_eventual_residue_model ?_ ?_
  · nlinarith [matrix_norm_nonneg s, matrix_norm_nonneg (c ⊞₂ W ⊞₂ x)]
  · have a1 := log_height_add_le_of_finrank_le s
    have a2 : matrix_family_bilinear_form c s = isi_100 c ^ 2 + matrix_family_bilinear_form c (W ⊞₂ x) := pairing_add_of_complementary c _
    have a3 := pairing_box_add_of_opposite W c (W ⊞₂ x)
    have le_one_sub_inv_mul := pairing_add_of_complementary W x
    have iterate_two_pow_le_ack := pairing_box_add_of_opposite x c (W ⊞₂ x)
    have iterate_ack_le_higher_ack : matrix_family_bilinear_form x (W ⊞₂ x) = isi_100 x ^ 2 + matrix_family_bilinear_form x W := by rw [binary_sum_comm]; exact pairing_add_of_complementary x W
    have := matrix_family_pairing_comm s (c ⊞₂ W); have := matrix_family_pairing_comm s x; have := matrix_family_pairing_comm W c
    have := matrix_family_pairing_comm x c; have := matrix_family_pairing_comm x W
    rw [e2]
    linarith

private theorem regularized_comp_add_assoc {φ ψ : ℝ → ℝ} (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (V x : Mri_100 L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := weighted_norm_smul_2 lie_bracket_eq_zero_of_ne.le
  have hF : ThresholdIndexedPath (ψ + fun t => (e : ℝ) * t) := second_derivative_add hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [smul_eq_comp e hl V]; exact comp_add_distrib ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := exists_inverse_regularized_function hψ lie_bracket_eq_zero_of_ne
  have h_loc_3979 := polynomial_backward_orbit_comp hφ hk
  have h_loc_24996 : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) h_loc_3979 (comp _ hF V) := by
    rw [filtration_comp_comp hF h_loc_3979 (polynomial_backward_orbit_comp h_loc_3979 hF)]; exact comp_congr_1 h_loc_24996.symm V
  rw [hbe, ha]
  exact comp_add_assoc _ x h_loc_3979

theorem comp_add_action (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (h : ThresholdIndexedPath (φ + ψ)) (V x : Mri_100 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← comp_add_distrib φ ψ hφ hψ h V]
  have key := regularized_comp_add_assoc hφ hψ V x
  have valuation_det_le_of_span : ∀ {f g : ℝ≥0 → Mri_100 L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => continuous_pair_add.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    MetricCone.continuous_smul_apply.comp₂ continuous_id continuous_const
  have h_loc_21488 := valuation_det_le_of_span (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((valuation_det_le_of_span continuous_const (valuation_det_le_of_span h_loc_21488 continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((valuation_det_le_of_span (valuation_det_le_of_span continuous_const h_loc_21488) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [MetricCone.nnreal_zero_smul, box_zero_eq_top] at this

end Mri_100

end Ari_102
