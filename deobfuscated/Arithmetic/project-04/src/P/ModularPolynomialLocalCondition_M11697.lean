module
public import P.IsScalarMatrix_M39924
import P.AnalyticValuationBound_M80836
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open UpperHalfPlane
open scoped Topology

private lemma eval_smul_homogeneous_2 {φ : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval (t • x) φ = t ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n = d 0 + d 1 := by
    rw [hφ.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum,
      Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hn, pow_add]
  ring

theorem modular_polynomial_local_condition {K : Subfield ℂ} (P : MvPolynomial (Fin 2) K) (τ₁ τ₂ : ℍ)
    (c : Fin 2 → K) (hc₁ : (c 0 : ℂ) = modular_discriminant τ₁) (hc₂ : (c 1 : ℂ) = modular_discriminant τ₂)
    (h₁ : modular_discriminant τ₁ ≠ 0 ∧ modular_discriminant τ₁ ≠ 1728) (h₂ : modular_discriminant τ₂ ≠ 0 ∧ modular_discriminant τ₂ ≠ 1728) (M : ℕ)
    (hP : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] (MvPolynomial.map K.subtype P)‖ ≤ C * ε ^ M)
    (e : Fin 2 →₀ ℕ)
    (he : (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c k)) P).coeff e ≠ 0) :
    M ≤ e 0 + e 1 := by
  classical
  obtain ⟨C, r₀, hr₀, hPb⟩ := hP
  set G : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval
    (fun k => MvPolynomial.X k + MvPolynomial.C (c k : ℂ)) (MvPolynomial.map K.subtype P) with h_loc_7129
  have h_loc_7814 : G = MvPolynomial.map K.subtype
      (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c k)) P) := by
    have ring_hom_ext_of_surjective_mod := MvPolynomial.ringHom_ext
      (f := (MvPolynomial.aeval (R := ℂ) (fun k : Fin 2 => MvPolynomial.X k +
        MvPolynomial.C (c k : ℂ))).toRingHom.comp (MvPolynomial.map K.subtype))
      (g := (MvPolynomial.map K.subtype).comp (MvPolynomial.aeval (R := K) (fun k : Fin 2 =>
        MvPolynomial.X k + MvPolynomial.C (c k))).toRingHom)
      (fun r => by simp) (fun i => by simp)
    exact congrArg (fun f => f P) ring_hom_ext_of_surjective_mod
  have h_loc_10555 : G.coeff e ≠ 0 := by
    rw [h_loc_7814, MvPolynomial.coeff_map]
    exact fun h => he (by simpa using h)
  have hG : ∀ x : Fin 2 → ℂ, MvPolynomial.eval x G =
      MvPolynomial.eval (fun i => (c i : ℂ) + x i) (MvPolynomial.map K.subtype P) := by
    intro x
    change MvPolynomial.aeval x G = MvPolynomial.aeval (fun i => (c i : ℂ) + x i) _
    rw [h_loc_7129, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    congr 2
    funext i
    simp [add_comm]
  have hcomp : MvPolynomial.homogeneousComponent e.degree G ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff e) h
    exact h_loc_10555 (by simpa [MvPolynomial.coeff_homogeneousComponent] using this)
  have hex : ∃ k, MvPolynomial.homogeneousComponent k G ≠ 0 := ⟨_, hcomp⟩
  set d₀ := Nat.find hex with hd₀
  have h_ne_zero_306 : MvPolynomial.homogeneousComponent d₀ G ≠ 0 := Nat.find_spec hex
  have h_le_237 : d₀ ≤ e.degree := Nat.find_min' hex hcomp
  have hei_109 : ∀ k < d₀, MvPolynomial.homogeneousComponent k G = 0 :=
    fun k hk => not_not.1 (Nat.find_min hex hk)
  have h_le_1550 : d₀ ≤ G.totalDegree := by
    by_contra h
    exact h_ne_zero_306 (MvPolynomial.homogeneousComponent_eq_zero _ _ (not_le.1 h))
  have exists_weighted_homogeneous_monic_relation : e.degree = e 0 + e 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  suffices hM : M ≤ d₀ by
    calc M ≤ d₀ := hM
      _ ≤ e.degree := h_le_237
      _ = e 0 + e 1 := exists_weighted_homogeneous_monic_relation
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin 2 → ℂ,
      MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) ≠ 0 := by
    by_contra h
    exact h_ne_zero_306 (MvPolynomial.funext fun x => by simp [not_not.1 (not_exists.1 h x)])
  set τ : Fin 2 → ℍ := ![τ₁, τ₂] with hτ
  have hjc : ∀ i, modular_discriminant (τ i) = (c i : ℂ) := fun i => by
    fin_cases i
    · exact hc₁.symm
    · exact hc₂.symm
  have h_loc_11950 : ∀ i, analyticOrderAt (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant (τ i)) (τ i : ℂ) =
      ((1 : ℕ) : ℕ∞) := by
    intro i
    have eva_108 : modular_discriminant (τ i) ≠ 0 ∧ modular_discriminant (τ i) ≠ 1728 := by
      fin_cases i
      · exact h₁
      · exact h₂
    rw [analytic_valuation_bound_1 (τ i)]
    simp [eva_108.1, eva_108.2]
  have hfac : ∀ i, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (τ i : ℂ) ∧ φ (τ i : ℂ) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (τ i : ℂ), modular_discriminant (ofComplex z) - modular_discriminant (τ i) = (z - τ i) ^ 1 • φ z := by
    intro i
    have han : AnalyticAt ℂ (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant (τ i)) (τ i : ℂ) := by
      by_contra hna
      have := h_loc_11950 i
      rw [analyticOrderAt_of_not_analyticAt hna] at this
      simp at this
    exact han.analyticOrderAt_eq_natCast.1 (h_loc_11950 i)
  choose φ hφ h_le_170 hfg using hfac
  set u : Fin 2 → ℂ := fun i => xs i / φ i (τ i) with h_arg_9824
  have hu : ∀ i, u i * φ i (τ i) = xs i := fun i => div_mul_cancel₀ _ (h_le_170 i)
  set w : Fin 2 → ℝ → ℂ := fun i s => (τ i : ℂ) + (s : ℂ) * u i with hw
  set y : ℝ → Fin 2 → ℂ := fun s i => u i * φ i (w i s) with hy
  have hwc : ∀ i, Continuous (w i) := fun i =>
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw0 : ∀ i, w i 0 = τ i := fun i => by simp [w]
  have hwt : ∀ i, Filter.Tendsto (w i) (𝓝 0) (𝓝 (τ i : ℂ)) := fun i => by
    have := (hwc i).tendsto 0
    rwa [hw0 i] at this
  have hyc : ContinuousAt y 0 := by
    refine continuousAt_pi.2 fun i => continuousAt_const.mul ?_
    exact (hφ i).continuousAt.comp_of_eq (hwc i).continuousAt (hw0 i)
  have hy0 : y 0 = xs := by
    funext i
    show u i * φ i (w i 0) = xs i
    rw [hw0, hu]
  set Φ : ℝ → ℂ := fun s => ∑ k ∈ Finset.range (G.totalDegree + 1),
    (s : ℂ) ^ (k - d₀) * MvPolynomial.eval (y s) (MvPolynomial.homogeneousComponent k G)
    with hΦ
  have h_loc_1929 : ∀ s : ℝ, (s : ℂ) ^ d₀ * Φ s = MvPolynomial.eval ((s : ℂ) • y s) G := by
    intro s
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
    rw [map_sum]
    show _ * ∑ k ∈ Finset.range (G.totalDegree + 1), _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_smul_homogeneous_2 (MvPolynomial.homogeneousComponent_isHomogeneous k G)]
    by_cases hk : k < d₀
    · simp [hei_109 k hk]
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hk)]
  have h_loc_3015 : Φ 0 = MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) := by
    show ∑ k ∈ Finset.range (G.totalDegree + 1), ((0 : ℝ) : ℂ) ^ (k - d₀) *
      MvPolynomial.eval (y 0) (MvPolynomial.homogeneousComponent k G) = _
    rw [hy0, Complex.ofReal_zero, Finset.sum_eq_single d₀]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · simp [hei_109 k hk]
      · rw [zero_pow (Nat.sub_ne_zero_of_lt hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_1550)) h
  have h_cont_19 : Filter.Tendsto Φ (𝓝 0) (𝓝 (Φ 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    refine Filter.Tendsto.mul ?_ ?_
    · exact ((Complex.continuous_ofReal.pow _).tendsto 0)
    · exact ((MvPolynomial.continuous_eval _).continuousAt.comp hyc).tendsto
  set transfer_of_algebraic_independent_images : Fin 2 → ℝ := fun i => 2 * ‖u i‖ / (τ i).im with h_le_515
  set is_admissible_complex_vector : ℝ := transfer_of_algebraic_independent_images 0 + transfer_of_algebraic_independent_images 1 + 1 with hKc
  have h_loc_16638 : ∀ i, 0 ≤ transfer_of_algebraic_independent_images i := fun i => by have := (τ i).im_pos; positivity
  have h_le_3857 : ∀ i, transfer_of_algebraic_independent_images i ≤ is_admissible_complex_vector := by
    intro i
    have h0 := h_loc_16638 0
    have h1 := h_loc_16638 1
    fin_cases i
    · show transfer_of_algebraic_independent_images 0 ≤ transfer_of_algebraic_independent_images 0 + transfer_of_algebraic_independent_images 1 + 1
      linarith
    · show transfer_of_algebraic_independent_images 1 ≤ transfer_of_algebraic_independent_images 0 + transfer_of_algebraic_independent_images 1 + 1
      linarith
  have exi_115 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖Φ s‖ ≤ |C| * is_admissible_complex_vector ^ M * s := by
    have e1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
        modular_discriminant (ofComplex (w i s)) - modular_discriminant (τ i) = (w i s - τ i) ^ 1 • φ i (w i s) :=
      Filter.eventually_all.2 fun i => (hwt i).eventually (hfg i)
    have e2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, (τ i).im / 2 < (w i s).im :=
      Filter.eventually_all.2 fun i =>
        ((Complex.continuous_im.tendsto _).comp (hwt i)).eventually
          (lt_mem_nhds (show (τ i).im / 2 < (τ i : ℂ).im by
            have := (τ i).im_pos
            change (τ i).im / 2 < (τ i).im
            linarith))
    have spe_100 : ∀ᶠ s : ℝ in 𝓝 0, is_admissible_complex_vector * s < r₀ := by
      have ht : Filter.Tendsto (fun s : ℝ => is_admissible_complex_vector * s) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => is_admissible_complex_vector * s)
      exact ht.eventually (gt_mem_nhds hr₀)
    have finite_prime_condition_of_max_valuation_diff : ∀ᶠ s : ℝ in 𝓝 0, s < 1 := gt_mem_nhds one_pos
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds spe_100,
      nhdsWithin_le_nhds finite_prime_condition_of_max_valuation_diff, self_mem_nhdsWithin] with s h1 h2 h3 h4 h5
    have h5 : 0 < s := h5
    have hpos : ∀ i, 0 < (w i s).im := fun i =>
      lt_trans (by linarith [(τ i).im_pos]) (h2 i)
    set z : Fin 2 → ℍ := fun i => ofComplex (w i s) with hz
    have bounded_integral_weighted_coeff : ∀ i, (z i : ℂ) = w i s := fun i => by
      show ((ofComplex (w i s) : ℍ) : ℂ) = w i s
      rw [ofComplex_apply_of_im_pos (hpos i)]
    have hdist : ∀ i, dist (z i) (τ i) ≤ is_admissible_complex_vector * s := by
      intro i
      refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
      have hzi : (z i).im = (w i s).im := by rw [UpperHalfPlane.im, bounded_integral_weighted_coeff]
      rw [bounded_integral_weighted_coeff, hzi]
      have hτi := (τ i).im_pos
      have hsq : (τ i).im / 2 ≤ √((w i s).im * (τ i).im) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [h2 i]
      have hd : dist (w i s) (τ i : ℂ) = s * ‖u i‖ := by
        rw [dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h5]
      calc dist (w i s) (τ i : ℂ) / √((w i s).im * (τ i).im)
          ≤ dist (w i s) (τ i : ℂ) / ((τ i).im / 2) :=
            div_le_div_of_nonneg_left dist_nonneg (by positivity) hsq
        _ = transfer_of_algebraic_independent_images i * s := by
          rw [hd, div_div_eq_mul_div]
          simp only [transfer_of_algebraic_independent_images]
          ring
        _ ≤ is_admissible_complex_vector * s := mul_le_mul_of_nonneg_right (h_le_3857 i) h5.le
    have hj : ∀ i, modular_discriminant (z i) = (c i : ℂ) + ((s : ℂ) • y s) i := by
      intro i
      have hi := h1 i
      have hws : w i s - τ i = (s : ℂ) * u i := by simp [w]
      rw [hws, smul_eq_mul, hjc i] at hi
      show modular_discriminant (ofComplex (w i s)) = (c i : ℂ) + (s : ℂ) * (u i * φ i (w i s))
      rw [← sub_eq_iff_eq_add', hi]
      ring
    have h_ne_126 : ![modular_discriminant (z 0), modular_discriminant (z 1)] = fun i => (c i : ℂ) + ((s : ℂ) • y s) i := by
      funext i
      fin_cases i
      · exact hj 0
      · exact hj 1
    have hb := hPb (z 0) (z 1) (is_admissible_complex_vector * s) h3 (hdist 0) (hdist 1)
    rw [h_ne_126, ← hG, ← h_loc_1929, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h5.le] at hb
    have ten_101 : s ^ M ≤ s ^ d₀ * s := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one h5.le h4.le hlt
    have hA : 0 < s ^ d₀ := by positivity
    have hfin : s ^ d₀ * ‖Φ s‖ ≤ s ^ d₀ * (|C| * is_admissible_complex_vector ^ M * s) :=
      calc s ^ d₀ * ‖Φ s‖ ≤ C * (is_admissible_complex_vector * s) ^ M := hb
        _ ≤ |C| * (is_admissible_complex_vector * s) ^ M := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * is_admissible_complex_vector ^ M * s ^ M := by rw [mul_pow]; ring
        _ ≤ |C| * is_admissible_complex_vector ^ M * (s ^ d₀ * s) := mul_le_mul_of_nonneg_left ten_101 (by positivity)
        _ = s ^ d₀ * (|C| * is_admissible_complex_vector ^ M * s) := by ring
    exact le_of_mul_le_mul_left hfin hA
  have hlim : Filter.Tendsto (fun s => ‖Φ s‖) (𝓝[>] 0) (𝓝 ‖Φ 0‖) :=
    h_cont_19.norm.mono_left nhdsWithin_le_nhds
  have h_loc_13659 : Filter.Tendsto (fun s : ℝ => |C| * is_admissible_complex_vector ^ M * s) (𝓝[>] 0) (𝓝 0) := by
    have ht : Filter.Tendsto (fun s : ℝ => |C| * is_admissible_complex_vector ^ M * s) (𝓝 0) (𝓝 (|C| * is_admissible_complex_vector ^ M * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hlim h_loc_13659 exi_115
  have eva_108 : Φ 0 ≠ 0 := by rw [h_loc_3015]; exact hxs
  exact eva_108 (norm_le_zero_iff.1 hle)

end Corollaries_1.SubspaceDegree
