import P.AnalyticLocalSection_M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces_1 Filter
namespace ProjectiveVarieties_1
namespace assemble_complex_blocks
variable {N c : ℕ} {J : Type} {G : J → GeneratedDegreeBound N} {z : Fin N → ℂ}

theorem exists_computable_phase_bound (h : ∀ j, eval z (G j) = 0) {f : GeneratedDegreeBound N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem mab_100 {f : GeneratedDegreeBound N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem gen_mono_of_span_le (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem hol_100 (exists_monic_division_degree_bound : polynomial_generation_over_subrings) (cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound c G) (hz : z ∈ con_100 G) (f g : GeneratedDegreeBound N) {y : (Fin N → ℂ) → ℂ} (ana_103 : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[con_100 G] z, eval w f = eval w g * y w) : ∃ u f' : GeneratedDegreeBound N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := cont_diff_at_smul_fderiv_apply ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => exists_computable_phase_bound hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := exists_monic_division_degree_bound N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 ana_103 (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, mab_100 n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (exists_computable_phase_bound k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, gen_mono_of_span_le ι b⟩

theorem pol_102 (lp : analytic_relation_condition) (cont_diff_at_smul_fderiv_apply : polynomial_map_family_bound c G) (hz : z ∈ con_100 G) :
    ∃ (P : Ideal (GeneratedDegreeBound N)) (h : GeneratedDegreeBound N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := cont_diff_at_smul_fderiv_apply ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => exists_computable_phase_bound hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (GeneratedDegreeBound N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (gen_mono_of_span_le ι (ht g (s g hg)))
end assemble_complex_blocks
open assemble_complex_blocks

theorem finite_index_condition_of_integrality : polynomial_system_jacobian_and_base_change → analytic_relation_condition → polynomial_generation_over_subrings → analytic_bound_condition → analytic_polynomial_condition_3 := by
  intro _ lp exists_monic_division_degree_bound mul_idempotent_both N c k J _ G y B cont_diff_at_smul_fderiv_apply ho norm_sq_mul_pow_le_sum_of_squares x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := pol_102 lp cont_diff_at_smul_fderiv_apply hx
  have vp : ∀ w ∈ con_100 G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (exists_computable_phase_bound hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : GeneratedDegreeBound N) ≠ 0 → w ∈ con_100 G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, symmetric_shear_conjugation, fg⟩ := mul_idempotent_both N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v wed_100 => sub v wed_100.1 wed_100.2)⟩)
    fun w a b => norm_sq_mul_pow_le_sum_of_squares w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := hol_100 exists_monic_division_degree_bound cont_diff_at_smul_fderiv_apply hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (mab_100 h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have matrix_reduction_of_auxiliary_bounds : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', h_loc_12120, m'⟩ := hol_100 exists_monic_division_degree_bound cont_diff_at_smul_fderiv_apply hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (mab_100 n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (matrix_reduction_of_auxiliary_bounds.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := exists_computable_phase_bound d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact h_loc_12120 (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right symmetric_shear_conjugation))

end ProjectiveVarieties_1
