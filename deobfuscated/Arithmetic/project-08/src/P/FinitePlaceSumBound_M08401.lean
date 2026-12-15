module

public import P.MemPrimeFactorsIff_M08528
import P.ExistsThresholdForLogBound_M45441

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102
open MetricCone

theorem SubspaceDegree.finite_place_vanishing_bound {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).compact_chart_density_gluing (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (hz : weighted_atlas_transform.is_bounded_integral_filtration z ρ) :
    d.profile_distance y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift := scale_radius_one_iff.2 hz
  have part := (d.summable_log_prime_weights one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.local_gradient_error_le one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace number_field_zeta_condition

def PadicComplexValuation.finite_place_sum_bound : PadicComplexValuation → ℕ → Finset Nat.Primes
  | .fin u, i => ResidueDerivationData.ultrametric_theta_torsion_criterion (u i)
  | .inf _, _ => ∅
def PadicComplexValuation.finite_place_indicator : PadicComplexValuation → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem PadicComplexValuation.places_coprime.eventually_disjoint_of_place_ne {R : UltrafilterScale} : ∀ {𝔭 𝔮 : PadicComplexValuation}, 𝔭.places_coprime R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.finite_place_sum_bound i) (𝔮.finite_place_sum_bound i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (ResidueDerivationData.mem_prime_factors_iff.1 h₁) (ResidueDerivationData.mem_prime_factors_iff.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem weighted_place_sum_limit : ∀ {𝔭 : PadicComplexValuation}, 𝔭.AffineRelationSystem R → ∀ p : (S.exists_alg_closed_valuation_extension 𝔭).B, ∃ n : S.TorusCoordinateRealization,
    (∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.SubmoduleLimitModel y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.finite_place_sum_bound i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finite_place_indicator * (𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.filter_of_affine_relations h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [PadicComplexValuation.finite_place_indicator, one_mul]
    exact S.tendsto_normalized_scale_ratio h ((S.filter_of_affine_relations h).tendsto_of_limit_model x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => ProjectiveKobayashiChain.o, fun _ ℓ => (S.A.pl ℓ).map_origin_eq_zero, fun x y _ => by simp [PadicComplexValuation.finite_place_sum_bound, PadicComplexValuation.finite_place_indicator]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem profile_distance_comparison (hy : S.SubmoduleLimitModel y x.1) (hy' : S.SubmoduleLimitModel y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.profile_distance (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.index_tendsto_at_top
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.eventually_one_le_scales] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (scale_radius_one_iff.2 (int i))
    (scale_radius_one_iff.2 (is_integral_of_jet_coordinates i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have height_margin_inequality := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem bounded_filtration_comparison_1 {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) {u} (hu : 𝔭 = .inf u) (p : (S.exists_alg_closed_valuation_extension 𝔭).B)
    (hy : S.SubmoduleLimitModel y x.1) (hy' : S.SubmoduleLimitModel y' z.1)
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.profile_distance (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x p + (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry z p - (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' lie_bracket_eq_zero_of_ne => ?_
  have ev := (S.tendsto_normalized_log_ratio h hd he).eventually_lt_const lie_bracket_eq_zero_of_ne
  subst hu
  have col := (S.filtered_limit_of_affine_relation h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.eventually_log_pos, S.eventually_one_le_scales] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, is_integral_of_jet_coordinates i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem sum_le_error_add_weighted_sum {ι : Type} [Fintype ι] {𝔭 : ι → PadicComplexValuation} (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finite_place_indicator * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, PadicComplexValuation.finite_place_indicator, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').places_coprime R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [PadicComplexValuation.finite_place_indicator, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [PadicComplexValuation.finite_place_indicator, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → PadicComplexValuation} (h : ∀ a, (𝔭 a).AffineRelationSystem R)
  (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a')) (p : ∀ a, (S.exists_alg_closed_valuation_extension (𝔭 a)).B)
include h hd

theorem local_entry_le_degree_defect {a₀ : ℝ≥0} (hx : x ∈ S.derivation_coordinate_valuation a₀) (hz : z ∈ S.derivation_coordinate_valuation a₀) :
    ∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := exists_bounded_height_family hx hc
  obtain ⟨y', hy', ht', is_integral_of_jet_coordinates⟩ := exists_bounded_height_family hz hc
  have hw : S.SubmoduleLimitModel (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n compact_chart_density_gluing lim using fun a => S.weighted_place_sum_limit (h a) (p a)
  have disjoint_span_image_1 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).finite_place_sum_bound i) ((𝔭 a').finite_place_sum_bound i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).eventually_disjoint_of_place_ne
  have hE := disjoint_span_image_1.mono fun i hi =>
    S.d.finite_place_vanishing_bound hi (fun a => n a i) (fun a => compact_chart_density_gluing a i) (hy.1.fin i) (hy'.1.fin i) (int i) (is_integral_of_jet_coordinates i)
  have he := ((((SmallRangeSequence.tendsto_height_and_nonneg hy.1).1.add (SmallRangeSequence.tendsto_height_and_nonneg hy'.1).1).sub (SmallRangeSequence.tendsto_height_and_nonneg hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sum_le_error_add_weighted_sum hd _ (profile_distance_comparison hy hy' (Nat.le_add_left _ _) int is_integral_of_jet_coordinates hE he)
    fun a u ha => bounded_filtration_comparison_1 (h a) ha (p a) hy hy' int is_integral_of_jet_coordinates hE he
  linarith [S.degree_le_height_of_limit_model hw]

theorem modular_entry_sum_le_degree_defect (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.prime_weight_bound_of_uniform_estimate A x ⊞ S.prime_weight_bound_of_uniform_estimate A z) atTop (𝓝 (x ⊞ z)) :=
    (MetricConeWithPairing.continuous_pair_add.tendsto (x, z)).comp (f := fun A => (S.prime_weight_bound_of_uniform_estimate A x, S.prime_weight_bound_of_uniform_estimate A z))
      ((S.tendsto_approx_self x).prodMk_nhds (S.tendsto_approx_self z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing (S.tendsto_approx_self x) (tendsto_const_nhds (x := p a))).add
      ((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing (S.tendsto_approx_self z) (tendsto_const_nhds (x := p a)))).sub
      ((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lower_semicontinuous_functional _ r hr)] with A hA
  linarith [local_entry_le_degree_defect h hd p (prime_weight_mem_filtration A x) (prime_weight_mem_filtration A z), S.distance_nonincreasing A x, S.distance_nonincreasing A z]

end ResidueDerivationData
end number_field_zeta_condition
end Ari_102
