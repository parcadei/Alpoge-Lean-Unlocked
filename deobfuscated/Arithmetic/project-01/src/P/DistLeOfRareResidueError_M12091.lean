import P.PairedRepresentationBounds_M43912
import P.WittCoordinateLift_M63017
import P.AnalyticGrowthOfLocalBounds_M57287
set_option autoImplicit false

namespace HomogeneousFieldForms.CompatibleValuationFamily
open ValuedFieldExtensions_3.CompatibleValuationFamily
open MvPolynomial Filter ValuedFieldExtensions_6 E291425

theorem exists_limit_polynomial_system (σ : RationalUltrascale) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, HomogeneousCoordinateMap (M := M) affineHeight_1 δ e (n i)) :
    Nonempty (ModularDivisibilityData σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, b, c⟩ := exists_uniform_homogeneous_coordinates (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.coe_rep, fun _ _ => Germ.coe_eq⟩ two n hn affine_height_nonneg_2 A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, fun x h => a7 x fun P p => h p⟩, κ, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem dist_le_of_rare_residue_error : valuation_reduction_principle := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        WeightedIrreducibilityBounds Height.logHeight (exists_ball_eventually_regular f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.iff_exists_bounded_block_data x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := analytic_growth_of_local_bounds two f x.rep
    refine WeightedIrreducibilityBounds.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := exists_uniform_homogeneous_map_bound (k := base_field) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    exists_limit_polynomial_system _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.eq_zero_of_residue_pairings a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using hL
      refine (norm_kernel_descent P scaled_corrections_mem_valuation_subring).imp fun C hC x => ?_
      rw [show L (ValuedFieldExtensions_3.CompatibleValuationFamily.exists_ring_model_of_product_independence fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomial_1 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((affine_height_prod_le_sum _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => affine_height_eq_normalized_log_height (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end HomogeneousFieldForms.CompatibleValuationFamily
