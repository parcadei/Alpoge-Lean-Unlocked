module

public import P.EventuallyLeOfRatioLimit_M92612
import P.ExistsWeightedOrbitPoint_M71062

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {u : ℕ → ℕ}

theorem mem_support_of_order_ne_zero {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ ultrametric_theta_torsion_criterion m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem weighted_norm_pos {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ ultrametric_theta_torsion_criterion m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (mem_support_of_order_ne_zero.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem sum_factorization_mul_log (m : ℕ) : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem torus_coordinate_gap_nonneg (n n' : S.TorusCoordinateRealization) (i : ℕ) : 0 ≤ S.torus_coordinate_gap u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (weighted_norm_pos h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem torus_coordinate_gap_triangle (n n' n'' : S.TorusCoordinateRealization) (i : ℕ) : S.torus_coordinate_gap u n n'' i ≤ 2 * S.torus_coordinate_gap u n n' i + 2 * S.torus_coordinate_gap u n' n'' i := by
  simp only [torus_coordinate_gap, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have exi_200 := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := exi_200.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (weighted_norm_pos h).le]

theorem factorization_log_sq_le_gap (n n' : S.TorusCoordinateRealization) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.torus_coordinate_gap u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (ultrametric_theta_torsion_criterion (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (weighted_norm_pos h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using weighted_norm_pos h
    field_simp
  · rw [sum_factorization_mul_log, torus_coordinate_gap]
    field_simp

theorem _root_.Ari_102.number_field_zeta_condition.exists_supported_prime_family {A : DenseRationalPlaceSystem} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).compact_chart_density_gluing (n k ℓ) = 0) :
    ∃ (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ ultrametric_theta_torsion_criterion (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ ultrametric_theta_torsion_criterion (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ ultrametric_theta_torsion_criterion (v k') → ℓ ∈ ultrametric_theta_torsion_criterion (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ ultrametric_theta_torsion_criterion (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => ultrametric_theta_torsion_criterion (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun eventually_distance_bound_of_rationality f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjoint_span_image_1 : Pairwise fun k k' => Disjoint (ultrametric_theta_torsion_criterion (v k)) (ultrametric_theta_torsion_criterion (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (eventually_distance_bound_of_rationality h).disjoint_primeFactors (mem_support_of_order_ne_zero.1 h₁) (mem_support_of_order_ne_zero.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjoint_span_image_1 h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjoint_span_image_1 h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
include hu

theorem tendsto_log_ratio_and_depth_nonneg :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R)) :=
  hu.2.1.tendsto_log_ratio_and_nonneg.1

theorem initial_coordinate_eq : S.torus_sequence_condition u (fun _ _ => ProjectiveKobayashiChain.o) ∧ (S.exists_alg_closed_valuation_extension (.fin u)).ν 0 = S.field_range_le_of_ratios_generate u fun _ _ => ProjectiveKobayashiChain.o := by
  simpa only [MetricCone.smul_zero_1, Place_1.valuation_transform_zero] using (S.filter_of_affine_relations hu).submodule_limit_compatibility 0 _ zero_section_action

theorem torus_coordinate_fixed_by_stabilizer (Γ : ℕ → Subgroup configuration_permutation_subgroup) (p : (S.exists_alg_closed_valuation_extension (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties_1, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.torus_sequence_condition u n ∧ S.field_range_le_of_ratios_generate u n = p ∧ ∀ i, ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.filter_of_affine_relations hu
  obtain ⟨n, norm_sq_mul_pow_le_sum_of_squares, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => Had_100.exists_weighted_orbit_point (G := Γ i) (X := S.A.X) (ultrametric_theta_torsion_criterion (u i)) (fun _ => weighted_norm_pos)
    (fun ℓ => (S.A.pl ℓ).density_fiber_closed_convex) (fun _ => ProjectiveKobayashiChain.o) (fun g ℓ => (S.A.density_smul ℓ g.1 ProjectiveKobayashiChain.o).2) (n i)
    fun g ℓ => ⟨S.A.pointwise_refl ℓ ▸ Set.mem_univ _, (S.A.density_smul ℓ g.1 _).1.trans (norm_sq_mul_pow_le_sum_of_squares.1 i ℓ)⟩
  choose n' h mem fix mab_100 using one
  obtain ⟨exists_bounded_adjoint_weights, common_divisor_coordinates⟩ := link.invariant_siegel_family_comparison_2 (fun i => h i) n norm_sq_mul_pow_le_sum_of_squares
  have exists_full_root_presentation := link.dist_eq_sqrt_sum_sq _ _ exists_bounded_adjoint_weights norm_sq_mul_pow_le_sum_of_squares
  rw [← common_divisor_coordinates, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at exists_full_root_presentation
  have close : Tendsto (S.torus_coordinate_gap u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.torus_coordinate_gap_nonneg _ _) (fun i => ?_) (by simpa using exists_full_root_presentation.const_mul 2)
    rw [torus_coordinate_gap, torus_coordinate_gap, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mab_100 i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have exists_uniform_period_bound_1 : S.torus_sequence_condition u n' := by
    obtain ⟨C, hC⟩ := norm_sq_mul_pow_le_sum_of_squares.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.torus_coordinate_gap_triangle (u := u) n' n (fun _ _ => ProjectiveKobayashiChain.o) i]
  refine ⟨n', exists_uniform_period_bound_1, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.dist_eq_sqrt_sum_sq _ _ exists_uniform_period_bound_1 norm_sq_mul_pow_le_sum_of_squares) close))

theorem normalized_torus_ratio_tendsto {x : S.X} {y} {n : S.TorusCoordinateRealization} (hy : S.SubmoduleLimitModel y x.1) (hn : S.torus_sequence_condition u n) :
    Tendsto (fun i => (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension (.fin u)).modular_matrix_entry x (S.field_range_le_of_ratios_generate u n))) := by
  refine ((tendsto_log_ratio_and_depth_nonneg hu).mul ((S.filter_of_affine_relations hu).tendsto_of_limit_model x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem eventually_torus_distance_sum_le {n : S.TorusCoordinateRealization} (hn : S.torus_sequence_condition u n) {a : ℝ}
    (ha : (PadicComplexValuation.fin u).depth R * dist (S.field_range_le_of_ratios_generate u n) ((S.exists_alg_closed_valuation_extension (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), dist (n i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (PadicComplexValuation.fin u).depth R * dist (S.field_range_le_of_ratios_generate u n) ((S.exists_alg_closed_valuation_extension (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_log_ratio_and_nonneg.2 dist_nonneg
  have lim := ((tendsto_log_ratio_and_depth_nonneg hu).pow 2).mul ((S.filter_of_affine_relations hu).dist_eq_sqrt_sum_sq _ _ hn (S.initial_coordinate_eq hu).1)
  rw [← (S.initial_coordinate_eq hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.exists_level_assignment]
    with i hi h2 ⟨hl, blo_104, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.factorization_log_sq_le_gap (u := u) n (fun _ _ => ProjectiveKobayashiChain.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
