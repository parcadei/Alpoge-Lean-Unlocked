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
  have dedekind_valuation_over_parameter : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.local_gradient_error_le one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have disjoint_span_image_1 : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.summable_log_prime_weights one_pos exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (DenseRationalPlaceSystem.scale_expression_nonneg ℓ y z)
  rw [Finset.sum_biUnion disjoint_span_image_1] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => dedekind_valuation_over_parameter a
  simp only [SubspaceDegree.profile_distance]
  linarith

namespace number_field_zeta_condition

def PadicComplexValuation.finite_place_sum_bound : PadicComplexValuation → ℕ → Finset Nat.Primes
  | .fin u, i => ResidueDerivationData.ultrametric_theta_torsion_criterion (u i)
  | .inf _, _ => ∅
def PadicComplexValuation.finite_place_indicator : PadicComplexValuation → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem PadicComplexValuation.places_coprime.eventually_disjoint_of_place_ne {R : UltrafilterScale} : ∀ {𝔭 𝔮 : PadicComplexValuation}, 𝔭.places_coprime R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.finite_place_sum_bound i) (𝔮.finite_place_sum_bound i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [PadicComplexValuation.finite_place_sum_bound]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (ResidueDerivationData.mem_prime_factors_iff.1 h1)
        (ResidueDerivationData.mem_prime_factors_iff.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [PadicComplexValuation.finite_place_sum_bound]
  | .inf _, _, _ => .of_forall fun _ => by simp [PadicComplexValuation.finite_place_sum_bound]

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

theorem weighted_place_sum_limit : ∀ {𝔭 : PadicComplexValuation}, 𝔭.AffineRelationSystem R → ∀ p : (S.exists_alg_closed_valuation_extension 𝔭).B, ∃ n : S.TorusCoordinateRealization,
    (∀ i ℓ, (S.A.pl ℓ).compact_chart_density_gluing (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.SubmoduleLimitModel y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.finite_place_sum_bound i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finite_place_indicator * (𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.filter_of_affine_relations h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [PadicComplexValuation.finite_place_indicator, PadicComplexValuation.finite_place_sum_bound] using S.tendsto_normalized_scale_ratio h ((S.filter_of_affine_relations h).tendsto_of_limit_model x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).exists_fixed_tripotent_of_idempotent 0, fun _ ℓ => ((S.A.pl ℓ).filtration_projection_properties 0 0).2.1,
      fun _ _ _ => by simp [PadicComplexValuation.finite_place_indicator, PadicComplexValuation.finite_place_sum_bound]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem profile_distance_comparison (hy : S.SubmoduleLimitModel y x.1) (hy' : S.SubmoduleLimitModel y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.profile_distance (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.eventually_one_le_scales] with i hi ⟨hl, blo_104⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (scale_radius_one_iff.2 (int i)) (scale_radius_one_iff.2 (is_integral_of_jet_coordinates i))
    push_cast at box hr
    rw [div_one] at box
    have exh_100 : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left exh_100
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.blo_104.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem bounded_filtration_comparison_1 {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) {u} (hu : 𝔭 = .inf u) (p : (S.exists_alg_closed_valuation_extension 𝔭).B)
    (hy : S.SubmoduleLimitModel y x.1) (hy' : S.SubmoduleLimitModel y' z.1)
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (c * S.lam i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.profile_distance (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x p + (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry z p - (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry (x ⊞ z) p) ≤ e := by
  subst hu
  have finrank_rat_cast_pos : 0 < (PadicComplexValuation.inf u).depth R := h.2.2 u rfl
  have lim := S.tendsto_normalized_log_ratio h finrank_rat_cast_pos he
  have field_tower_derivation_property_of_uniformity : (S.exists_alg_closed_valuation_extension (.inf u)).modular_matrix_entry x p + (S.exists_alg_closed_valuation_extension (.inf u)).modular_matrix_entry z p -
      (S.exists_alg_closed_valuation_extension (.inf u)).modular_matrix_entry (x ⊞ z) p ≤ e / (PadicComplexValuation.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (PadicComplexValuation.inf u).depth R) hε))
    have hb := (S.filtered_limit_of_affine_relation h).col x z y y' c (e / (PadicComplexValuation.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.eventually_log_pos, S.eventually_one_le_scales] with i hi exi_115 exh_100 hs
    refine ⟨int i, is_integral_of_jet_coordinates i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((PadicComplexValuation.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) exh_100
    exact ((div_lt_iff₀ pos).1 exi_115).le
  calc _ ≤ (PadicComplexValuation.inf u).depth R * (e / (PadicComplexValuation.inf u).depth R) := mul_le_mul_of_nonneg_left field_tower_derivation_property_of_uniformity finrank_rat_cast_pos.le
    _ = e := by field_simp

theorem sum_le_error_add_weighted_sum {ι : Type} [Fintype ι] {𝔭 : ι → PadicComplexValuation} (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finite_place_indicator * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).finite_place_indicator * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [PadicComplexValuation.finite_place_indicator, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).places_coprime R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [PadicComplexValuation.finite_place_indicator]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).finite_place_indicator * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).finite_place_indicator * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).finite_place_indicator = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → PadicComplexValuation} (h : ∀ a, (𝔭 a).AffineRelationSystem R)
  (hd : Pairwise fun a a' => (𝔭 a).places_coprime R (𝔭 a')) (p : ∀ a, (S.exists_alg_closed_valuation_extension (𝔭 a)).B)
include h hd

theorem local_entry_le_degree_defect {a₀ : ℝ≥0} (hx : x ∈ S.derivation_coordinate_valuation a₀) (hz : z ∈ S.derivation_coordinate_valuation a₀) :
    ∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, h_loc_18247, h_loc_19286⟩ := S.exists_bounded_height_family hx hc
  obtain ⟨y', hy', h_loc_5031, h_arg_5471⟩ := S.exists_bounded_height_family hz hc
  have hb : S.SubmoduleLimitModel (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (ResidueDerivationData.SubmoduleLimitModel.box hy hy').1
  choose n form_nonneg_of_mem h_arg_3905 using fun a => S.weighted_place_sum_limit (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).finite_place_sum_bound i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.profile_distance (y i) (y' i) ≤ E i := by
    have disjoint_span_image_1 : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).finite_place_sum_bound i) ((𝔭 a').finite_place_sum_bound i) := by
      simp only [Filter.eventually_all]
      intro a a' idempotent_1
      exact (hd idempotent_1).eventually_disjoint_of_place_ne
    filter_upwards [disjoint_span_image_1] with i hi
    exact S.d.finite_place_vanishing_bound hi (fun a => n a i) (fun a => form_nonneg_of_mem a i) (hy.1.fin i) (hy'.1.fin i)
      (h_loc_19286 i) (h_arg_5471 i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).finite_place_indicator * f a)) := by
    have t1 := (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hy.1).1
    have t2 := (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hy'.1).1
    have matrix_submodule_bound_combined := (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg hb.1).1
    have residue_approximation_of_discrete_norm := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((h_arg_3905 a x y hy).add (h_arg_3905 a z y' hy')).sub (h_arg_3905 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub matrix_submodule_bound_combined).sub residue_approximation_of_discrete_norm using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := profile_distance_comparison hy hy' hc1 h_loc_19286 h_arg_5471 hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    bounded_filtration_comparison_1 (h a) hu (p a) hy hy' h_loc_19286 h_arg_5471 hE lim
  have tot := sum_le_error_add_weighted_sum hd f e0 real
  have least := S.degree_le_height_of_limit_model hb
  rw [h_loc_18247, h_loc_5031] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem modular_entry_sum_le_degree_defect (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have complex_of_rooted_direction_system := S.tendsto_approx_self x
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := S.tendsto_approx_self z
  have h_loc_14217 : Tendsto (fun t => S.prime_weight_bound_of_uniform_estimate t x ⊞ S.prime_weight_bound_of_uniform_estimate t z) atTop (𝓝 (x ⊞ z)) :=
    (MetricConeWithPairing.continuous_pair_add.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.prime_weight_bound_of_uniform_estimate t x, S.prime_weight_bound_of_uniform_estimate t z))
      (complex_of_rooted_direction_system.prodMk_nhds prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate t x) (p a) +
      (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate t z) (p a) - (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (S.prime_weight_bound_of_uniform_estimate t x ⊞ S.prime_weight_bound_of_uniform_estimate t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.exists_alg_closed_valuation_extension _).modular_matrix_entry x (p a) + (S.exists_alg_closed_valuation_extension _).modular_matrix_entry z (p a) -
        (S.exists_alg_closed_valuation_extension _).modular_matrix_entry (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing complex_of_rooted_direction_system tendsto_const_nhds).add
      ((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing prime_dvd_of_deriv_eq_zero_of_residue_eq_zero tendsto_const_nhds)).sub
      ((S.exists_bihomogeneous_coordinates (h a)).tendsto_normalized_local_pairing h_loc_14217 tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have eventually_rank_ge := S.lower_semicontinuous_functional (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((h_loc_14217.eventually eventually_rank_ge).mono fun t ht => ?_)
  have hb := local_entry_le_degree_defect h hd p (S.prime_weight_mem_filtration t x) (S.prime_weight_mem_filtration t z)
  have := S.distance_nonincreasing t x
  have := S.distance_nonincreasing t z
  linarith

end ResidueDerivationData
end number_field_zeta_condition
end Ari_102
