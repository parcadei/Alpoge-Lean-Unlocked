import Mathlib
import P.AdjointGeneratingTriple_M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma linear_map_matrix_entry_1 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma analytic_matrix_linear_map (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => linear_map_matrix_entry_1 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma deriv_linear_matrix_entry (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (matrix_directional_derivative ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => linear_map_matrix_entry_1 L (F s) p q,
    linear_map_matrix_entry_1 L (matrix_directional_derivative ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma commutator_invariant_subspace_estimate (dedekind_valuation : dedekind_valuation_condition_1) (double_le_scaled_pow : matrix_inv_and_det_derivative_formulas) (hB0 : constantZero_1)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (h_loc_3358 : IsOpen T) (hme_102 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (analytic_geometry : C 0 = 1) (hC : matrix_analytic_on ℂ C T) (dif_105 : ∀ t ∈ T, (C t).det ≠ 0)
    (h_mem_2487 : ∀ t ∈ T, Ω t ∈ 𝔥) (h_analytic_30 : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, matrix_directional_derivative ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have uniformizer_ne_zero_1 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have h_surj_33 : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have height_bound_prod := (dedekind_valuation ℂ ℂ T).1
  have h_loc_17455 : matrix_analytic_on ℂ (fun t => (C t)⁻¹) T := ((dedekind_valuation ℂ ℂ T).2.2 n C hC).2.2 dif_105
  have hbc : matrix_analytic_on ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have h_loc_3918 : matrix_analytic_on ℂ (fun t => C t * b) T := (height_bound_prod n n n C (fun _ => b) hC hbc).1
  have hP : matrix_analytic_on ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (height_bound_prod n n n (fun t => C t * b) (fun t => (C t)⁻¹) h_loc_3918 h_loc_17455).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have h_lt_573 : ∀ t ∈ T, matrix_directional_derivative ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have h_le_350 : matrix_analytic_on ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (double_le_scaled_pow ℂ ℂ n C t 1 h_le_350 (dif_105 t ht)).1
    have h_loc_12429 : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dif_105 t ht))
    have e1 : matrix_directional_derivative ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = matrix_directional_derivative ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [matrix_directional_derivative]
    have hconst : matrix_directional_derivative ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [matrix_directional_derivative]
    rw [e1, (height_bound_prod n n n _ _ h_loc_3918 h_loc_17455).2 t ht 1, (height_bound_prod n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [h_loc_12429, mul_one]
  have h_loc_22933 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [h_loc_3358.mem_nhds h0] with t ht k
    rw [deriv_linear_matrix_entry π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, h_lt_573 t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, uniformizer_ne_zero_1]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (h_mem_2487 t ht)) (hV _ (h_mem_2487 t ht) _ (hY ▸ h_surj_33 _))
    rw [hdiff]
    have hL := linear_map_matrix_entry_1
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h_loc_5927 : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := analytic_matrix_linear_map
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      h_analytic_30 k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have h_loc_8421 : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [analytic_geometry]
  have exi_115 := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => analytic_matrix_linear_map π (fun i j => hz i j 0 h0) k.1 k.2) h_loc_5927 h_loc_22933 h_loc_8421
  intro t ht
  rw [← uniformizer_ne_zero_1]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => analytic_matrix_linear_map π (fun i j => hz i j s hs) p q) hme_102 h0
    (exi_115.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem analytic_regularity_property : analytic_composition_condition_2 := by
  intro dedekind_valuation double_le_scaled_pow hB0 finite_type_condition_12 d n _ _ _ _ c D 𝔥 h_loc_19411 h_loc_1476 hc dif_105 hom hw1 w hw
  obtain ⟨tez_100, h_arg_3921, hc1⟩ := hw1
  refine ⟨dif_105 w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => tez_100 + t • (w - tez_100) := ⟨_, rfl⟩
  have h_loc_1200 : ∀ t i, ℓ t i = tez_100 i + t * (w i - tez_100 i) := fun t i => by simp [hℓ]
  have h_analytic_49 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have h_cont_3 : Continuous ℓ := by rw [hℓ]; fun_prop
  have h_ne_zero_134 : ℓ 0 = tez_100 := by simp [hℓ]
  have h_le_7570 : ℓ 1 = w := by simp [hℓ]
  have has_deriv_at_radial_eval : ∀ t i, deriv (fun s => ℓ s i) t = w i - tez_100 i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - tez_100 i)).const_add (tez_100 i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => tez_100 i + s * (w i - tez_100 i) from funext fun s => h_loc_1200 s i]
    exact h.deriv
  have adj_101 : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_ne_zero_134]; exact h_arg_3921
  have pol_110 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_le_7570]; exact hw
  have hme_102 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := h_loc_1476 hx hy ha he hae
    have h_loc_1162 : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, h_loc_1200, Complex.real_smul]
    linear_combination (-(tez_100 i)) * h_loc_1162
  have hC : matrix_analytic_on ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (h_analytic_49 t)
  obtain ⟨h_arg_7354, -, hchain⟩ := finite_type_condition_12 d n c D h_loc_19411 hc dif_105
  have h_mem_2487 : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - tez_100 i) • exists_integral_adjoint_separator c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have h_analytic_30 : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - tez_100 i) • exists_integral_adjoint_separator c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - tez_100 i) • exists_integral_adjoint_separator c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - tez_100 i) * exists_integral_adjoint_separator c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((h_arg_7354 i p q (ℓ 0) adj_101).comp (h_analytic_49 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, matrix_directional_derivative ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - tez_100 i) • exists_integral_adjoint_separator c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (h_analytic_49 t) ht]
    simp only [has_deriv_at_radial_eval]
  have key := commutator_invariant_subspace_estimate dedekind_valuation double_le_scaled_pow hB0 hV hb (h_loc_19411.preimage h_cont_3)
    hme_102.isPreconnected adj_101 (by rw [h_ne_zero_134]; exact hc1) hC (fun t ht => dif_105 _ ht) h_mem_2487 h_analytic_30 hd 1 pol_110
  rwa [h_le_7570] at key

end SiegelGeometry.holds_for_admissible_forms
