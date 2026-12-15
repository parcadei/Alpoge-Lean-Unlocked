module

public import P.OriginMemUnitCone_M48294
public import P.ReachableVertexLift_M18967

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

def principal_part_locus : Set B.T.toCommensurableSublatticeFamily.X := {m | B.exists_alg_closed_valuation_extension.compact_chart_density_gluing m = 0}

def tower_subset : Set B.T.toCommensurableSublatticeFamily.X := {n | B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0 ∧ TrivialPolynomialReduction B.T n.pt.1}

variable {B}

namespace PrimeIdeal

theorem change_point_density_zero {n : B.T.toCommensurableSublatticeFamily.X} (h : TrivialPolynomialReduction B.T n.pt.1) (hn : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing n = 0)
    {m : B.T.toCommensurableSublatticeFamily.X} (hm : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing m = 0) :
    (B.prime_condition_change_point n.pt.1 h).exists_alg_closed_valuation_extension.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m) = 0 := by
  have h1 := Closed_1.chart_density_difference h ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 = B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 :=
    congrArg B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (comap_symm_point h m)
  have h3 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing m.pt.1 = 0 := hm
  have h4 : B.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 := hn
  show (B.T.prime_condition_change_point n.pt.1 h).toCommensurableSublatticeFamily.compact_chart_density_gluing ((trdeg_of_independent_coordinate_polynomials h).symm m).pt.1 = 0
  linarith

theorem comap_height_origin {n : B.T.toCommensurableSublatticeFamily.X} (h : TrivialPolynomialReduction B.T n.pt.1) : trdeg_of_independent_coordinate_polynomials h ProjectiveKobayashiChain.o = n :=
  ProjectiveKobayashiChain.ext (Subtype.ext (reduction_origin_lattice h))

theorem valuation_fixed_of_admissible {z : M.F} (hz : admissible_field_set z) : z.exists_maximal_ideal_of_valuation = z := by
  unfold Mri_100.exists_maximal_ideal_of_valuation
  rw [show z.mul_volume_ball_le_lintegral_of_circle_average = 0 from hz, neg_zero, Mri_100.scalar_action_zero]

theorem geodesic_eq_of_dist {X : Type*} [MetricSpace X] [Had_100 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    Had_100.exists_iterate_stable_prime_subset x y t = p := by
  have hc := Had_100.dist_sq_geodesic_le x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (Had_100.exists_iterate_stable_prime_subset x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem dist_height_map_eq {n : B.T.toCommensurableSublatticeFamily.X} (h : TrivialPolynomialReduction B.T n.pt.1) (x : (B.T.prime_condition_change_point n.pt.1 h).toCommensurableSublatticeFamily.X) :
    dist (trdeg_of_independent_coordinate_polynomials h x) n = dist x ProjectiveKobayashiChain.o := by
  have l := (trdeg_of_independent_coordinate_polynomials h).dist_eq x ProjectiveKobayashiChain.o
  rwa [comap_height_origin h] at l

end PrimeIdeal

theorem difference_eq_threshold {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) : difference_eq_sum_self_pairings B n 0 = n := by
  rw [valuation_image_identity hn.2, Place_1.valuation_transform_zero]
  exact PrimeIdeal.comap_height_origin hn.2

theorem dist_pairing_difference_le {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {z z' : M.F} (hz : admissible_field_set z)
    (hz' : admissible_field_set z') : dist (difference_eq_sum_self_pairings B n z) (difference_eq_sum_self_pairings B n z') ≤ dist z z' := by
  rw [valuation_image_identity hn.2, valuation_image_identity hn.2]
  refine ((trdeg_of_independent_coordinate_polynomials hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.filtration_projection_properties z z').1
  rw [PrimeIdeal.valuation_fixed_of_admissible hz, PrimeIdeal.valuation_fixed_of_admissible hz'] at l
  exact l

theorem dist_translate_eq_local_test {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {z : M.F} (hz : admissible_field_set z) :
    dist (difference_eq_sum_self_pairings B n z) n = isi_100 z := by
  rw [valuation_image_identity hn.2]
  exact (PrimeIdeal.dist_height_map_eq hn.2 _).trans
    (((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value z).trans (by rw [PrimeIdeal.valuation_fixed_of_admissible hz]))

theorem bilinear_form_le_self_pairing {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {y z : M.F} (hy : admissible_field_set y)
    (hz : admissible_field_set z) : B.exists_alg_closed_valuation_extension.b y n + matrix_family_bilinear_form y z ≤ B.exists_alg_closed_valuation_extension.b y (difference_eq_sum_self_pairings B n z) := by
  have hm : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (difference_eq_sum_self_pairings B n z) = 0 := (self_pairing_chart_identity hn.2 z).trans hn.1
  have e1 := change_point_value hn.2 hn.1 y hm
  have spe_100 : (trdeg_of_independent_coordinate_polynomials hn.2).symm (difference_eq_sum_self_pairings B n z) = (B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z := by
    rw [valuation_image_identity hn.2]
    exact (trdeg_of_independent_coordinate_polynomials hn.2).symm_apply_apply _
  rw [spe_100] at e1
  have e2 := ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le y z).1
  rw [PrimeIdeal.valuation_fixed_of_admissible hy, PrimeIdeal.valuation_fixed_of_admissible hz] at e2
  linarith

theorem dist_sq_le_weight_difference {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {m : B.T.toCommensurableSublatticeFamily.X}
    (hm : m ∈ principal_part_locus B) {y : M.F} (hy : admissible_field_set y) :
    dist m (difference_eq_sum_self_pairings B n y) ^ 2 ≤ dist m n ^ 2 + isi_100 y ^ 2 - 2 * (B.exists_alg_closed_valuation_extension.b y m - B.exists_alg_closed_valuation_extension.b y n) := by
  have hm0 : B.exists_alg_closed_valuation_extension.compact_chart_density_gluing m = 0 := hm
  have hm' := PrimeIdeal.change_point_density_zero hn.2 hn.1 hm0
  have e1 := change_point_value hn.2 hn.1 y hm0
  have e2 := ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le y y).2 _ hm'
  rw [PrimeIdeal.valuation_fixed_of_admissible hy, e1] at e2
  have d1 : dist m (difference_eq_sum_self_pairings B n y) = dist ((trdeg_of_independent_coordinate_polynomials hn.2).symm m) ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y) := by
    rw [valuation_image_identity hn.2]
    calc dist m (trdeg_of_independent_coordinate_polynomials hn.2 ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y))
        = dist (trdeg_of_independent_coordinate_polynomials hn.2 ((trdeg_of_independent_coordinate_polynomials hn.2).symm m)) (trdeg_of_independent_coordinate_polynomials hn.2 ((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y)) := by
          rw [(trdeg_of_independent_coordinate_polynomials hn.2).apply_symm_apply]
      _ = _ := (trdeg_of_independent_coordinate_polynomials hn.2).dist_eq _ _
  have d2 : dist m n = dist ((trdeg_of_independent_coordinate_polynomials hn.2).symm m) ProjectiveKobayashiChain.o := by
    have l := PrimeIdeal.dist_height_map_eq hn.2 ((trdeg_of_independent_coordinate_polynomials hn.2).symm m)
    rwa [(trdeg_of_independent_coordinate_polynomials hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem abs_mixed_difference_le {m m' : B.T.toCommensurableSublatticeFamily.X} (hm : m ∈ principal_part_locus B) (hm' : m' ∈ principal_part_locus B)
    {y y' : M.F} (hy : admissible_field_set y) (hy' : admissible_field_set y') :
    |(B.exists_alg_closed_valuation_extension.b y m - B.exists_alg_closed_valuation_extension.b y' m) - (B.exists_alg_closed_valuation_extension.b y m' - B.exists_alg_closed_valuation_extension.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.exists_alg_closed_valuation_extension.filtration_projection_properties y y').2.2.2.2 m m' hm hm'
  rwa [PrimeIdeal.valuation_fixed_of_admissible hy, PrimeIdeal.valuation_fixed_of_admissible hy'] at l

theorem base_coefficient_zero {m : B.T.toCommensurableSublatticeFamily.X} (hm : m ∈ principal_part_locus B) : B.exists_alg_closed_valuation_extension.b 0 m = 0 := by
  have l := B.exists_alg_closed_valuation_extension.bound_smul 0 0 0 m
  rw [Mri_100.scalar_action_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem valuation_coeff_smul {m : B.T.toCommensurableSublatticeFamily.X} (hm : m ∈ principal_part_locus B) (ξ : ℝ≥0) {y : M.F}
    (hy : admissible_field_set y) : B.exists_alg_closed_valuation_extension.b (ξ • y) m = ξ * B.exists_alg_closed_valuation_extension.b y m := by
  have l := B.exists_alg_closed_valuation_extension.bound_smul ξ 0 y m
  rwa [Mri_100.scalar_action_zero] at l

theorem weight_along_scaled_ray {n : B.T.toCommensurableSublatticeFamily.X} (hn : n ∈ tower_subset B) {y z : M.F} (hy : admissible_field_set y)
    (hz : admissible_field_set z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.exists_alg_closed_valuation_extension.b y (difference_eq_sum_self_pairings B n (s.toNNReal • z)) := by
  have h_mem_2089 : Had_100.curve_growth_condition_1 (fun ξ : ℝ≥0 => difference_eq_sum_self_pairings B n (ξ • z)) (isi_100 z.exists_maximal_ideal_of_valuation) := by
    intro s t
    show dist (difference_eq_sum_self_pairings B n (s • z)) (difference_eq_sum_self_pairings B n (t • z)) = _
    rw [valuation_image_identity hn.2, valuation_image_identity hn.2]
    exact ((trdeg_of_independent_coordinate_polynomials hn.2).dist_eq _ _).trans (((B.prime_condition_change_point n.pt.1 hn.2).exists_alg_closed_valuation_extension.filtration_projection_properties z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have h_ne_zero_1215 : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : difference_eq_sum_self_pairings B n (((1 - b) • s + b • s').toNNReal • z) =
      Had_100.exists_iterate_stable_prime_subset (difference_eq_sum_self_pairings B n (s.toNNReal • z)) (difference_eq_sum_self_pairings B n (s'.toNNReal • z)) b := by
    symm
    apply PrimeIdeal.geodesic_eq_of_dist hb1
    · have r1 := h_mem_2089 (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := h_mem_2089 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_ne_zero_1215,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := h_mem_2089 (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := h_mem_2089 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_ne_zero_1215,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.exists_alg_closed_valuation_extension.b y (difference_eq_sum_self_pairings B n (s.toNNReal • z)) + b • B.exists_alg_closed_valuation_extension.b y (difference_eq_sum_self_pairings B n (s'.toNNReal • z)) ≤
    B.exists_alg_closed_valuation_extension.b y (difference_eq_sum_self_pairings B n (((1 - b) • s + b • s').toNNReal • z))
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, smul_eq_mul, smul_eq_mul]
  exact B.exists_alg_closed_valuation_extension.busemann_function_condition y _ _ b hb1

variable (B)

def PrimeIdealModel.rank_measure_tower_data : MetricApproximationData (M.Sub Unit) B.T.toCommensurableSublatticeFamily.X where
  Z := principal_part_locus B
  AnalyticParametrization := tower_subset B
  R := difference_eq_sum_self_pairings B
  b := B.exists_alg_closed_valuation_extension.b
  parametrization_subset := fun _ hn => hn.1
  maps_into_target := fun n hn z _ => by
    show B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (difference_eq_sum_self_pairings B n z) = 0
    rw [self_pairing_chart_identity hn.2]
    exact hn.1
  parametrization_closed := fun n hn z _ a ha => ⟨by
    show B.exists_alg_closed_valuation_extension.compact_chart_density_gluing (difference_eq_sum_self_pairings B n z) = 0
    rw [self_pairing_chart_identity hn.2]
    exact hn.1, translated_point_trivial_reduction hn.2 ha⟩
  eq_zero_iff_of_rel := fun _ hn => difference_eq_threshold hn
  nonexpansive_on := fun _ hn _ _ hz hz' => dist_pairing_difference_le hn hz hz'
  dist_le_dist := fun _ hn _ hn' z _ => dist_pairing_map_le hn.2 hn'.2 hn.1 hn'.1 z
  dist_transform_eq := fun _ hn _ hz => dist_translate_eq_local_test hn hz
  add_bilinear_le_transform := fun _ hn _ _ hy hz => bilinear_form_le_self_pairing hn hy hz
  cmp := fun _ hn _ hm _ hy => dist_sq_le_weight_difference hn hm hy
  abs_sub_le_mul_dist := fun _ hm _ hm' _ _ hy hy' => abs_mixed_difference_le hm hm' hy hy'
  eq_zero_of_derivation_relation := fun _ hm => base_coefficient_zero hm
  bound_smul := fun _ hm ξ _ hy => valuation_coeff_smul hm ξ hy
  finite_valuation_condition_2 := fun _ hn _ _ hy hz => weight_along_scaled_ray hn hy hz

end ExtendedRiemannHypothesis_1.Sub_100
