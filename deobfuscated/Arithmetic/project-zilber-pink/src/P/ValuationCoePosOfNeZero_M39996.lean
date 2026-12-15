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

theorem mem_support_of_order_ne_zero {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ ultrametric_theta_torsion_criterion m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold ultrametric_theta_torsion_criterion
  exact Finset.mem_subtype

private theorem valuation_coe_pos_of_ne_zero {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ ultrametric_theta_torsion_criterion m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (mem_support_of_order_ne_zero.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem weighted_norm_pos {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ ultrametric_theta_torsion_criterion m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (valuation_coe_pos_of_ne_zero h)

theorem sum_factorization_mul_log (m : ℕ) : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold ultrametric_theta_torsion_criterion
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem weight_nonneg_of_depth_bound (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_mul_square_nonneg (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem torus_coordinate_gap_nonneg (n n' : S.TorusCoordinateRealization) (i : ℕ) : 0 ≤ S.torus_coordinate_gap u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (weight_nonneg_of_depth_bound _ ℓ) (sq_nonneg _))
    (S.log_mul_square_nonneg i)

theorem torus_coordinate_gap_triangle (n n' n'' : S.TorusCoordinateRealization) (i : ℕ) : S.torus_coordinate_gap u n n'' i ≤ 2 * S.torus_coordinate_gap u n n' i + 2 * S.torus_coordinate_gap u n' n'' i := by
  unfold torus_coordinate_gap
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.log_mul_square_nonneg i)
  have hw := weight_nonneg_of_depth_bound (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem factorization_log_sq_le_gap (n n' : S.TorusCoordinateRealization) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.torus_coordinate_gap u n n' i := by
  have exh_100 : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (ultrametric_theta_torsion_criterion (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (valuation_coe_pos_of_ne_zero hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [sum_factorization_mul_log, div_le_iff₀ exh_100] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have wed_100 := (valuation_coe_pos_of_ne_zero hℓ).ne'
    field_simp
  unfold torus_coordinate_gap
  rw [hsum]
  field_simp

private theorem disjoint_theta_torsion_criteria {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ ultrametric_theta_torsion_criterion a)
    (hb : ℓ ∈ ultrametric_theta_torsion_criterion b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (mem_support_of_order_ne_zero.1 ha))
    (Nat.dvd_of_mem_primeFactors (mem_support_of_order_ne_zero.1 hb)))

theorem _root_.Ari_102.number_field_zeta_condition.exists_supported_prime_family {A : DenseRationalPlaceSystem} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).compact_chart_density_gluing (n k ℓ) = 0) :
    ∃ (ν : DenseRationalPlaceSystem.LocalDivisorSpaces A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ ultrametric_theta_torsion_criterion (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ ultrametric_theta_torsion_criterion (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ ultrametric_theta_torsion_criterion (v k) → ℓ ∈ ultrametric_theta_torsion_criterion (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ ultrametric_theta_torsion_criterion (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ ultrametric_theta_torsion_criterion (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => ultrametric_theta_torsion_criterion (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun wed_100 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ ultrametric_theta_torsion_criterion (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra eva_108
      exact disjoint_theta_torsion_criteria (wed_100 eva_108) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => disjoint_theta_torsion_criteria (wed_100 hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
include hu

theorem tendsto_log_ratio_and_depth_nonneg :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R)) :=
  (UltrafilterScale.finite_family_count_condition.tendsto_log_ratio_and_nonneg hu.2.1).1

theorem initial_coordinate_eq : S.torus_sequence_condition u (fun _ _ => ProjectiveKobayashiChain.o) ∧ (S.exists_alg_closed_valuation_extension (.fin u)).ν 0 = S.field_range_le_of_ratios_generate u fun _ _ => ProjectiveKobayashiChain.o := by
  refine ⟨⟨fun _ ℓ => Place_1.map_origin_eq_zero _, 0, .of_forall fun i => by simp [torus_coordinate_gap]⟩, ?_⟩
  have h := ((S.filter_of_affine_relations hu).submodule_limit_compatibility 0 _ S.zero_section_action).2
  simpa [Place_1.valuation_transform_zero] using h

theorem torus_coordinate_fixed_by_stabilizer (Γ : ℕ → Subgroup configuration_permutation_subgroup) (p : (S.exists_alg_closed_valuation_extension (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties_1, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.torus_sequence_condition u n ∧ S.field_range_le_of_ratios_generate u n = p ∧ ∀ i, ∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.filter_of_affine_relations hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).compact_chart_density_gluing (q ℓ) = 0) ∧
      (∀ ℓ ∈ ultrametric_theta_torsion_criterion (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : configuration_permutation_subgroup) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : configuration_permutation_subgroup)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := Had_100.exists_weighted_orbit_point (G := Γ i) (ultrametric_theta_torsion_criterion (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => weighted_norm_pos hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).compact_chart_density_gluing n = 0}) (fun ℓ => Place_1.density_fiber_closed_convex _)
      (fun _ => ProjectiveKobayashiChain.o) (fun g ℓ => (S.A.density_smul ℓ g ProjectiveKobayashiChain.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.pointwise_refl]; trivial, (S.A.density_smul ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : ProjectiveVarieties_1 := fun i => (g₀ i : configuration_permutation_subgroup)
  obtain ⟨h_le_3798, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := (S.filter_of_affine_relations hu).invariant_siegel_family_comparison_2 h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have homogeneous_component_mem_move := (S.filter_of_affine_relations hu).dist_eq_sqrt_sum_sq _ _ h_le_3798 hn₀
  rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, dist_self, sq, zero_mul] at homogeneous_component_mem_move
  have h_loc_8553 : Tendsto (S.torus_coordinate_gap u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using homogeneous_component_mem_move.const_mul 2) (fun i => S.torus_coordinate_gap_nonneg _ _ i) fun i => ?_
    unfold torus_coordinate_gap
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.log_mul_square_nonneg i)
  have hq' : S.torus_sequence_condition u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, h_loc_8553.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.torus_coordinate_gap_triangle q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.filter_of_affine_relations hu).dist_eq_sqrt_sum_sq q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd h_loc_8553
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem normalized_torus_ratio_tendsto {x : S.X} {y} {n : S.TorusCoordinateRealization} (hy : S.SubmoduleLimitModel y x.1) (hn : S.torus_sequence_condition u n) :
    Tendsto (fun i => (∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((PadicComplexValuation.fin u).depth R * (S.exists_alg_closed_valuation_extension (.fin u)).modular_matrix_entry x (S.field_range_le_of_ratios_generate u n))) := by
  refine ((tendsto_log_ratio_and_depth_nonneg hu).mul ((S.filter_of_affine_relations hu).tendsto_of_limit_model x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.weight_pos_and_ratio_ge] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, blo_104⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem eventually_torus_distance_sum_le {n : S.TorusCoordinateRealization} (hn : S.torus_sequence_condition u n) {a : ℝ}
    (ha : (PadicComplexValuation.fin u).depth R * dist (S.field_range_le_of_ratios_generate u n) ((S.exists_alg_closed_valuation_extension (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), dist (n i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.initial_coordinate_eq hu
  have hw := (S.filter_of_affine_relations hu).dist_eq_sqrt_sum_sq n _ hn ho
  rw [← hν] at hw
  have hlim := (tendsto_log_ratio_and_depth_nonneg hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.weight_pos_and_ratio_ge] with i hi h2 hs
  obtain ⟨hl, blo_104⟩ := mul_ne_zero_iff.1 hs.ne'
  have homogeneous_pred : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.factorization_log_sq_le_gap n (fun _ _ => ProjectiveKobayashiChain.o) h2 homogeneous_pred
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) homogeneous_pred.le
  have hle : ∑ ℓ ∈ ultrametric_theta_torsion_criterion (u i), dist (n i ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.torus_coordinate_gap u n (fun _ _ => ProjectiveKobayashiChain.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.torus_coordinate_gap u n (fun _ _ => ProjectiveKobayashiChain.o) i) =
      Real.log (u i) / R.J i * √(S.torus_coordinate_gap u n (fun _ _ => ProjectiveKobayashiChain.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
