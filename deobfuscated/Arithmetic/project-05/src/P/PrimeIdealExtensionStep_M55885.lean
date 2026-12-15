module

public import P.IntegralBlockFormInjective_M84051
public import P.Core_M77016

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidues_4

theorem cone_distance_bound_of_pairing {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : MetricCone.isi_100 h ≤ k * r) (hz : MetricCone.isi_100 z = r) (matrix_family_bilinear_form : k * r ^ 2 - e ≤ MetricCone.matrix_family_bilinear_form h z) (mab_100 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ MetricCone.matrix_family_bilinear_form u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ MetricCone.matrix_norm_nonneg z
  constructor
  · have exists_eval_growth_lipschitz := MetricCone.pairing_sub_le_dist_mul_norm z h u
    rw [MetricCone.matrix_family_pairing_comm z h, MetricCone.matrix_family_pairing_comm z u, hz, dist_comm] at exists_eval_growth_lipschitz
    linarith [mul_le_mul_of_nonneg_left mab_100 hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right mab_100 pos.le
    · have norm : (MetricCone.isi_100 h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (MetricCone.matrix_norm_nonneg h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ MetricCone.matrix_family_bilinear_form h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_left, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev prime_ideal_extension_step (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem linear_fraction_pair_apply {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = cast_int_matrix K (prime_ideal_extension_step N)) (s₁ s₂ : ℤ) : D.polynomial_expression_bound_map_of_monomials v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, cast_int_matrix, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n k : ℕ}

theorem reduce_mod_prime_int_cast (hn : 0 < n) (x : ℤ) : reduce_mod_prime (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduce_mod_prime, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem injective_of_injective_mod : Function.Injective (residue_point_over_closure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem metric_cone_of_uniformizations {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) (hle_121 : siegel_uniformization_1 fun ω α => E' α ω) (a) :
    MetricCone.isi_100 (ζ E a) = MetricCone.isi_100 (ζ E' a) := by
  rw [← sq_eq_sq₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _), ← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, h.gram E a a hE,
    h.gram E' a a hle_121]

omit [NeZero p] in
theorem finite_fiber_of_polynomial_criterion (D : weighted_atlas_transform.Data_1 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = cast_int_matrix _ (prime_ideal_extension_step (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.uniform_polynomial_criterion (s₁, s₂)) :
    D.exi_113 (s₁, s₂) = perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) D.z (residue_point_over_closure ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • weighted_atlas_transform.field_range_le_of_ratios_generate (residue_point_over_closure ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [weighted_atlas_transform.field_range_le_of_ratios_generate, residue_point_over_closure, mul_div_cancel₀ _ h₂']
  have exists_complementary_rank_minor : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • weighted_atlas_transform.projective_point_matrix (residue_point_over_closure (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, weighted_atlas_transform.projective_point_matrix, residue_point_over_closure, cast_int_matrix]⟩
  have scalar := weighted_atlas_transform.data_reindex_shift D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (weighted_atlas_transform.field_range_le_of_ratios_generate (residue_point_over_closure ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [affine_pair_value_eq_1 W.mass p (N := fun v => residue_point_over_closure (N v : ZMod p)) (injective_of_injective_mod.comp hN) fun v => ⟨_, D.int v⟩,
    affine_pair_value_eq W.mass D _ exists_complementary_rank_minor (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate, residue_point_over_closure]), ← D.fiber_value_eq_of_criterion off, point, scalar]
  simp
end Field

theorem residue_specialization_bound {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {N : Fin k → ℤ} (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = prime_ideal_extension_step (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (weierstrass_polynomial : ∀ E', E.IsValuationRingSpecialization P E' → E'.uniform_polynomial_criterion (s₁, s₂) → dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁, s₂)))) (E'.exi_113 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁, s₂)))) (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (fun v => residue_point_over_closure (N v : ZMod P))
      (fun v => A.map_105 P (E.z v)) (residue_point_over_closure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : prime_field_alg_closure P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P _).1 e))
  obtain ⟨E', red⟩ := E.exists_valuation_ring_specialization P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have exists_complementary_rank_minor : ∀ v, E'.g v = cast_int_matrix _ (prime_ideal_extension_step (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.uniform_polynomial_criterion (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (linear_fraction_pair_apply E' (exists_complementary_rank_minor v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← finite_fiber_of_polynomial_criterion (W := A.res P) E' exists_complementary_rank_minor hN h₂ off]
  exact weierstrass_polynomial E' red off

end Ari_102.number_field_zeta_condition.PrimeResidues_4
