import P.InseparableResidueComparison_M45289
import P.FgAdjoinAndIsTranscendenceBasis_M44991
import P.MapPowAndAevalOfMapMulRight_M79828
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open MvPolynomial

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem matrix_bound_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_integrality_condition_18 := by
  intro o e
  have eventually_one_le_weighted_norm_sq : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.primitive_recursive _ _).2 Computable.succ Computable.succ).2.1
  have isa_101 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.primitive_recursive _ _).2 Computable.succ eventually_one_le_weighted_norm_sq).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.primitive_recursive _ _).2 isa_101 isa_101).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have shifted_commutator_sandwich_eq_zero : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have mul_106 : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos shifted_commutator_sandwich_eq_zero)
  have scaled_product_le_scaled_sq : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := shifted_commutator_sandwich_eq_zero.trans (Nat.lt_pow_self (by omega)).le
  have connected_invariant_open_comparison : Fintype.card (relation_monomials s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((PolynomialCoefficients_7.card s N d).trans mul_106)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.matrix_action_on_polynomial s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, dot_product_singleton_words⟩ := (o.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (PolynomialCoefficients_7.fg_adjoin_and_is_transcendence_basis (dot_product_singleton_words d hF.multiadditive_extension) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (LocalDegree.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans (Nat.le_succ _))) (Nat.succ_le_succ (scaled_product_le_scaled_sq.trans (Nat.le_mul_self A))))
  choose u u0 u1 mem_subfield_of_algebraic_sequence using fun α : relation_monomials s N d => (h α.1).1
  have t1 := LocalDegree.cast_prod_le_pow_card u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (LocalDegree.up H1 c1 (connected_invariant_open_comparison.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ relation_monomials s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (mem_subfield_of_algebraic_sequence ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.multiadditive_extension z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (LocalDegree.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul connected_invariant_open_comparison scaled_product_le_scaled_sq)))

end ProjectiveVarieties_1.E
