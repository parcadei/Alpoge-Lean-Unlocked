import P.ExistsBoundedReductionOfLocalBounds_M42699
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace LieComparisonWitness
variable {n : ℕ}
def cross_ratios_in_subfield (Y : Matrix (Fin n) (Fin n) ℂ) : GeneratedDegreeBound n →ₗ[ℂ] GeneratedDegreeBound n := ∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : GeneratedDegreeBound n) ∘ₗ (pderiv i : Derivation ℂ (GeneratedDegreeBound n) (GeneratedDegreeBound n)).toLinearMap)
theorem matrix_action_eq_sum_partial_derivatives (Y : Matrix (Fin n) (Fin n) ℂ) (G : GeneratedDegreeBound n) : cross_ratios_in_subfield Y G = ∑ i, ∑ j, Y i j • (X j * pderiv i G) := by
  simp [cross_ratios_in_subfield, LinearMap.sum_apply]
theorem cross_ratios_add_smul (Y Z : Matrix (Fin n) (Fin n) ℂ) (m : ℂ) (G : GeneratedDegreeBound n) : cross_ratios_in_subfield (Y + m • Z) G = cross_ratios_in_subfield Y G + m • cross_ratios_in_subfield Z G := by
  simp only [matrix_action_eq_sum_partial_derivatives, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem cross_ratios_mem_tangent (Y : Matrix (Fin n) (Fin n) ℂ) (G : GeneratedDegreeBound n) : cross_ratios_in_subfield Y G ∈ tangent_1 G := by
  rw [matrix_action_eq_sum_partial_derivatives]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
theorem exists_cross_ratio_of_tangent {G ξ : GeneratedDegreeBound n} (h : ξ ∈ tangent_1 G) : ∃ Y, ξ + cross_ratios_in_subfield Y G = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (neg_mem h)
  refine ⟨Matrix.of fun i j => c (j, i), ?_⟩
  rw [matrix_action_eq_sum_partial_derivatives, Finset.sum_comm, add_eq_zero_iff_neg_eq, ← hc, Fintype.sum_prod_type]
  rfl
theorem homogeneous_cross_ratios {d : ℕ} (hd : 1 ≤ d) (Y : Matrix (Fin n) (Fin n) ℂ) {G : GeneratedDegreeBound n} (h : G.IsHomogeneous d) : (cross_ratios_in_subfield Y G).IsHomogeneous d := by
  rw [matrix_action_eq_sum_partial_derivatives, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have := (isHomogeneous_X ℂ j).mul (h.pderiv (i := i))
  rwa [Nat.add_sub_cancel' hd] at this
theorem tendsto_coeff_sum_smul {T I : Type} {l : Filter T} (s : Finset I) (v : I → GeneratedDegreeBound n) {a : T → I → ℂ} {b : I → ℂ} (h : ∀ α, Tendsto (a · α) l (𝓝 (b α))) (β : Fin n →₀ ℕ) :
    Tendsto (fun t => (∑ α ∈ s, a t α • v α).coeff β) l (𝓝 ((∑ α ∈ s, b α • v α).coeff β)) := by
  show Tendsto (fun t => lcoeff ℂ β (∑ α ∈ s, a t α • v α)) l (𝓝 (lcoeff ℂ β (∑ α ∈ s, b α • v α)))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ fun α _ => (h α).mul_const _
end LieComparisonWitness
open LieComparisonWitness in
theorem lift_of_encoding_bounds : SearchEncodingBounds → form_perturbation_gradient_bound → Lift := by
  intro sl definable_of_prime_presentations n d r c θ F hd hm hF
  obtain ⟨s1, ⟨s, hs, ex⟩, mul_vec_eq_zero_of_det_ne_zero, -⟩ := sl n d
  obtain ⟨δ, δ0, ε, -, op⟩ := definable_of_prime_presentations n d F hd hF
  have z0 : ∀ G : GeneratedDegreeBound n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hc
  have key : ∀ k : ℕ, ∃ G ξ : GeneratedDegreeBound n, G.IsHomogeneous d ∧ ξ.IsHomogeneous d ∧ size (G - F) ≤ 1 / (k + 1 : ℝ) ∧ size ξ ≤ 2 ∧ ‖θ G ξ‖ ≤ 1 / (k + 1 : ℝ) ∧ ∀ Y, 1 ≤ size (ξ + cross_ratios_in_subfield Y G) := fun k => by
    have com_109 : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨G, ξ, hG, hδ, hξ, hY⟩ : ∃ G ξ : GeneratedDegreeBound n, G.IsHomogeneous d ∧ size (G - F) < min δ (1 / (k + 1 : ℝ)) ∧ ξ.IsHomogeneous d ∧ ∀ Y, (k + 1 : ℝ) * ‖θ G ξ‖ < size (ξ + cross_ratios_in_subfield Y G) := by
      by_contra hn
      refine hc ⟨min δ (1 / (k + 1 : ℝ)), lt_min δ0 (by positivity), k + 1, com_109.le, fun G ξ a b e => ?_⟩
      by_contra hy
      exact hn ⟨G, ξ, a, b, e, fun Y => not_le.1 fun h => hy ⟨Y, by rwa [matrix_action_eq_sum_partial_derivatives] at h⟩⟩
    have evaluate_relation_family : IsForm_1 d G := by
      have := (op (G - F) (hG.sub hF.1) (hδ.trans_le (min_le_left _ _))).1
      rwa [add_sub_cancel] at this
    have t0 : 0 < ‖θ G ξ‖ := norm_pos_iff.2 fun h => by
      obtain ⟨Y, e⟩ := exists_cross_ratio_of_tangent ((hm.ker G ξ evaluate_relation_family hξ).1 h)
      have := hY Y
      rw [e, h, norm_zero, mul_zero] at this
      simp [size] at this
    obtain ⟨m, hm1, par_101, Y₀, thr_100⟩ : ∃ m : ℝ, (k + 1 : ℝ) * ‖θ G ξ‖ ≤ m ∧ (∀ Y, m ≤ size (ξ + cross_ratios_in_subfield Y G)) ∧ ∃ Y, size (ξ + cross_ratios_in_subfield Y G) < 2 * m := by
      have a := le_ciInf fun Y => (hY Y).le
      refine ⟨_, a, fun Y => ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => z0 _⟩ Y, exists_lt_of_ciInf_lt ?_⟩
      linarith [mul_pos com_109 t0]
    have m0 : 0 < m := (mul_pos com_109 t0).trans_le hm1
    have com_124 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
    have nm : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg m0.le]
    refine ⟨G, (m : ℂ)⁻¹ • (ξ + cross_ratios_in_subfield Y₀ G), hG, (mem_homogeneousSubmodule _ _).1 (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hξ.add (homogeneous_cross_ratios hd Y₀ hG)))),
      (hδ.trans_le (min_le_right _ _)).le, ?_, ?_, fun Y => ?_⟩
    · rw [(s1 _ 0 _ 0).2.2, nm, inv_mul_le_iff₀ m0]; linarith
    · rw [map_smul, map_add, (hm.ker G _ evaluate_relation_family (homogeneous_cross_ratios hd Y₀ hG)).2 (cross_ratios_mem_tangent Y₀ G), add_zero, norm_smul, nm, inv_mul_le_iff₀ m0, mul_one_div, le_div_iff₀ com_109]
      linarith
    · have e : (m : ℂ)⁻¹ • (ξ + cross_ratios_in_subfield Y₀ G) + cross_ratios_in_subfield Y G = (m : ℂ)⁻¹ • (ξ + cross_ratios_in_subfield (Y₀ + (m : ℂ) • Y) G) := by
        rw [cross_ratios_add_smul, ← add_assoc, smul_add _ (ξ + _), inv_smul_smul₀ com_124]
      rw [e, (s1 _ 0 _ 0).2.2, nm, le_inv_mul_iff₀ m0, mul_one]
      exact par_101 _
  choose G ξ hG hξ h1 h2 h3 h4 using key
  let U := hyperfilter ℕ
  have t0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have polynomial_atlas_data : tends_to_order d U G F := (mul_vec_eq_zero_of_det_ne_zero ℕ U G F hF.1 (.of_forall hG)).2 (squeeze_zero (fun _ => z0 _) h1 t0)
  choose b _ hb using fun α => (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map fun k => (ξ k).coeff α)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 ((s1 (ξ k) 0 0 α).1.trans (h2 k)))))
  have h_mem_445 : tends_to_order d U ξ (∑ α ∈ s, b α • monomial α (1 : ℂ)) := ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (hs α hα)), .of_forall hξ,
    fun β => (tendsto_coeff_sum_smul s (fun α => monomial α (1 : ℂ)) (a := fun k α => (ξ k).coeff α) hb β).congr fun k => by rw [← (ex _ (hξ k)).1]⟩
  generalize (∑ α ∈ s, b α • monomial α (1 : ℂ) : GeneratedDegreeBound n) = η at h_mem_445
  have e0 : θ F η = 0 := by
    have a := (hm.cont ℕ U G ξ ξ F η η hF.2 polynomial_atlas_data h_mem_445 h_mem_445).norm
    have a2 : Tendsto (fun k => ‖θ (G k) (ξ k)‖) U (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) h3 t0
    have a3 := le_of_tendsto_of_tendsto' a (a2.mul a2) fun k => norm_inner_le_norm _ _
    rw [mul_zero, norm_le_zero_iff] at a3
    exact inner_self_eq_zero.1 a3
  obtain ⟨Y, hY⟩ := exists_cross_ratio_of_tangent ((hm.ker F η hF h_mem_445.1).1 e0)
  have hh : ∀ k, (ξ k + cross_ratios_in_subfield Y (G k)).IsHomogeneous d := fun k => (hξ k).add (homogeneous_cross_ratios hd Y (hG k))
  have tripotent_period_estimate : ∀ H : GeneratedDegreeBound n, H.IsHomogeneous d → ∑ α ∈ s, H.coeff α • cross_ratios_in_subfield Y (monomial α (1 : ℂ)) = cross_ratios_in_subfield Y H := fun H h => by
    conv_rhs => rw [(ex H h).1]
    simp only [map_sum, map_smul]
  have tendsto_padic_of_pow_dvd_sub := (mul_vec_eq_zero_of_det_ne_zero ℕ U (fun k => ξ k + cross_ratios_in_subfield Y (G k)) 0 (isHomogeneous_zero _ _ _) (.of_forall hh)).1 ⟨isHomogeneous_zero _ _ _, .of_forall hh, fun β => by
    have a := tendsto_coeff_sum_smul s (fun α => cross_ratios_in_subfield Y (monomial α (1 : ℂ))) (a := fun k α => (G k).coeff α) polynomial_atlas_data.2.2 β
    simp only [tripotent_period_estimate F hF.1, tripotent_period_estimate _ (hG _)] at a
    rw [← hY]
    show Tendsto (fun k => lcoeff ℂ β (ξ k + cross_ratios_in_subfield Y (G k))) _ (𝓝 (lcoeff ℂ β (η + cross_ratios_in_subfield Y F)))
    simp only [map_add]
    exact (h_mem_445.2.2 β).add a⟩
  simp only [sub_zero] at tendsto_padic_of_pow_dvd_sub
  exact absurd (ge_of_tendsto' tendsto_padic_of_pow_dvd_sub fun k => h4 k Y) (by norm_num)
end SmoothHypersurfaces_1.centralizes_rational_vector
