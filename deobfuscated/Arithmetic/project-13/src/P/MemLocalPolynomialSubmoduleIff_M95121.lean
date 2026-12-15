import P.MemLocalPolynomialSubmoduleIff_M76373
import P.LocalSqErrorCutoffEstimate_M31250

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses
  ConstantTuple_1.submodule_growth_condition
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
variable [Pol_100]

namespace differential_height_criterion

theorem map_mem_of_monomials_mem_1 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section CMFieldProperties_1
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_ring p}

def lattice_pair_polynomial_space (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → witt_vector_ring p)
    (w : BoundedLatticePairs (SevenIndexConstraint L V)) :
    Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) :=
  (dual_lattice_submodule_1 p dep N y w).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype

omit [Fintype L] in
theorem mem_local_polynomial_submodule_iff {w : BoundedLatticePairs (SevenIndexConstraint L V)} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep} :
    Q ∈ lattice_pair_polynomial_space p dep N y w ↔ lattice_polynomial_condition p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem submodule_inf_eq_sup_1 (w w' : BoundedLatticePairs (SevenIndexConstraint L V)) :
    lattice_pair_polynomial_space p dep N y (w ⊓ w') = lattice_pair_polynomial_space p dep N y w ⊔ lattice_pair_polynomial_space p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem mem_polynomial_space_of_mem {w : BoundedLatticePairs (SevenIndexConstraint L V)} {l : List (BoundedLatticePairs (SevenIndexConstraint L V))}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep}
    (h : Q ∈ lattice_pair_polynomial_space p dep N y w) (hl : ∀ x ∈ l, Q ∈ lattice_pair_polynomial_space p dep N y x) :
    Q ∈ lattice_pair_polynomial_space p dep N y (.fold_lattice_pairs w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_local_polynomial_submodule_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_local_polynomial_submodule_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_local_polynomial_submodule_iff.2 ⟨h1, h2, h3⟩
end CMFieldProperties_1

theorem paired_coordinate_of_lt {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → witt_vector_ring p} (x : PairedCoordinateIndices ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y (coordinate_lattice_pair κ n x j) ≤
        lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y (iterated_lattice_inf κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [iterated_lattice_inf]
    split_ifs with h'
    · rw [submodule_inf_eq_sup_1]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [iterated_lattice_inf]
    split_ifs
    · rw [submodule_inf_eq_sup_1]
      exact le_sup_of_le_left ih
    · exact ih

end differential_height_criterion

open differential_height_criterion

theorem differential_height_criterion_holds : differential_height_criterion := by
  intro h_le_3634 h_arg_3696 h_arg_2509 h_arg_7721 h_arg_7848 h_arg_13831 ι κ _ _ n s k c1 c2 integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds h_loc_21703 p _ z ρ pl g τ γ x N hA hρ _ hN _
  have valuation_extension_of_approximation := h_loc_21703.le
  have hk : 1 ≤ k := by omega
  have curve_point_vanishing_of_fiber_hypotheses : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := complex_transform_pos (s := s) hk
  have h_le_4186 : 3 ≤ period_point_functional k s * N := h_loc_21703.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have lie_103 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : centralizer_commute_image k = k * k + k := by rw [centralizer_commute_image]; ring
  have h_le_515 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨matrix_relation_complexity_bound, generated_algebra_coordinate_derivation⟩ := h_arg_2509 ι κ n s k p ρ pl integer_ring_criterion_of_saturation hk hρ
  obtain ⟨r, hr⟩ : ∃ r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n), r = witt_polynomial_lift p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n,
    U = fun j (_ : Unit) => disjoint_average_norm_dist_bounds p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ Unit s → witt_vector_ring p,
    y' = witt_operator_eval (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := h_arg_7721 h_le_3634 ι κ n s k c1 c2 integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation p z ρ pl N hρ
  have hπ := h_arg_7848 h_le_3634 ι κ n s k c1 c2 integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation p z ρ pl N
  have hcp := h_arg_13831 h_le_3634 ι κ n s k c1 c2 integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation p z ρ pl N
  have h_loc_11894 := h_arg_3696 ι κ Unit n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at generated_algebra_coordinate_derivation hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (polynomial_scale_index k s (j + 1) N : ℝ) ≤ tot_100 k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (degree_coeff_bound_pos hk j) lie_103).le
  have height_bound_prod : ∀ (j : ℕ) (P : Fin (polynomial_scale_index k s (j + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n),
      (∀ a, P a ∈ witt_coordinate_submodule_1 p n k r τ γ U j) →
      ∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ weight_filtration_1 p (summand_degree ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, polynomial_arithmetic_growth]
    refine wef_100 ?_ (pow_le_weight_filtration (witt_coordinates_le_weight_filtration j) _ (prod_mem_ideal_pow_sum hP))
    have h1 := mul_le_mul_of_nonneg_right (scaled_degree_le_quarter (s := s) hk (j + 1)) lie_103.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ centralizer_commute_image k by linarith) (by linarith)
        (mul_pos (degree_coeff_bound_pos hk j) lie_103).le
    linarith
  have hI : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r ≤ weight_filtration_1 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine map_mem_of_monomials_mem_1 (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r) fun a ha =>
        wef_100 ?_ (polynomial_arithmetic_growth.1 (generated_algebra_coordinate_derivation a))
    exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (polynomial_scale_index k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n,
          (∀ a, P a ∈ witt_coordinate_submodule_1 p n k r τ γ U i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s),
          R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (degree_weight_2 k s (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (polynomial_weight k s (i + 1) * N) →
        (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (coordinate_lattice_pair κ n x i) from
    fun i P hP R h1 h2 => mem_local_polynomial_submodule_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_le_389
  subst hij
  have hs : 0 < s := i.pos
  have denominator_ne_zero_and_spec := mul_le_mul_of_nonneg_right (sqrt_error_le_log_bound hk hs (show (i : ℕ) + 1 ≤ s from i.2)) lie_103.le
  have h_loc_2383 := mul_le_mul_of_nonneg_right (sqrt_error_le_log_bound hk hs i.2.le) lie_103.le
  have hqm : centralizer_commute_image k * polynomial_scale_index k s (i + 1) N + polynomial_weight k s (i + 1) * N ≤ polynomial_weight k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (centralizer_image_pos hk).le
    rw [degree_bound_recurrence i.2]
    linarith
  have h_loc_22810 : (∏ a, exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ uniform_projective_property p (summand_degree ι κ Unit n s)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (height_bound_prod i P hP) h_le_389) (by linarith)
  refine mem_polynomial_space_of_mem (mem_local_polynomial_submodule_iff.2 ⟨h_loc_22810, h_loc_11894 i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨determinant_equations_of_special_linear, mat_106, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 mat_106
  obtain ⟨h_loc_16674, extend_with_witnesses⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace h_loc_16674 : (x.2.2.1 i f : ℕ) = g i := h_loc_16674
  have BoundedAnalyticChart : g i ≤ k := h_loc_16674 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_loc_6513 : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 extend_with_witnesses
  have h_loc_17659 : (g i : ℝ) ≤ k := Nat.cast_le.2 BoundedAnalyticChart
  show _ ∈ lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (((iterated_lattice_inf κ n x i ⊓ map_111 κ n i) ⊓ level_operator_lattice_pairs κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) + period_point_functional k s)))
  rw [submodule_inf_eq_sup_1, submodule_inf_eq_sup_1, submodule_inf_eq_sup_1, h_loc_16674]
  obtain ⟨Z₀, h_le_8020⟩ : ∃ Z₀, Z₀ = lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (iterated_lattice_inf κ n x i) ⊔
    lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (map_111 κ n i) ⊔ lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y'
        (level_operator_lattice_pairs κ n) ⊔
    lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (real_polynomial_complexity_bound k s (i + 1) (g i) + period_point_functional k s))) :=
          ⟨_, rfl⟩
  have block_witt_lift : lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (iterated_lattice_inf κ n x i) ≤ Z₀ :=
    h_le_8020 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_le_4112 : lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (map_111 κ n i) ≤ Z₀ :=
    h_le_8020 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have h_le_8102 : lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y' (level_operator_lattice_pairs κ n) ≤ Z₀ :=
      h_le_8020 ▸ le_sup_of_le_left le_sup_right
  have nonpos_of_binary_coordinates : lattice_pair_polynomial_space p (summand_degree ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (real_polynomial_complexity_bound k s (i + 1) (g i) + period_point_functional k s))) ≤ Z₀ :=
    h_le_8020 ▸ le_sup_right
  rw [← h_le_8020]
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← int_109]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * period_point_functional k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, polynomial_scale_index k s (a + 1) N := ⟨_, rfl⟩
  have evr_100 : 3 * period_point_functional k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have blm_100 : (b : ℝ) ≤ 3 * period_point_functional k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * period_point_functional k s * N by positivity)]
  have h_loc_22604 : (c : ℝ) ≤ 1 + 2 * tot_100 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (degree_bound_le_twice hk i.2.le) lie_103.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : tot_100 k s (i + 1) * N < polynomial_scale_index k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := twelve_mul_degree_le_succ hk i.2
  have s2 := automorphic_norm_le hk i.2
  have h_loc_5923 := mul_le_mul_of_nonneg_right s1 lie_103.le
  have h_loc_12199 := mul_le_mul_of_nonneg_right s2 lie_103.le
  obtain ⟨E, hE⟩ : ∃ E, polynomial_scale_index k s (i + 1) N = E + b + c := by
    have : b + c ≤ polynomial_scale_index k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ polynomial_scale_index k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨polynomial_scale_index k s (i + 1) N - (b + c), by omega⟩
  have hle_121 : (polynomial_scale_index k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have inverse_matrix_relations : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have exi_122 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hle_121, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ associated_submodule_2 p _ n k r ⊔ null p _ n k r τ γ U i) * weight_filtration_1
      p _ _ 1 k) ^
      polynomial_scale_index k s (i + 1) N ≤ Z := by
    rw [hE]
    refine exists_dual_tangent_expansion (y := k * k) ?_ hI ((null_le_weight_filtration i).trans (wef_100 h_le_515)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact wef_100 (mul_le_mul_of_nonneg_right h_loc_17659 (by linarith))
          (pow_mem_weight_filtration_4 (polynomial_arithmetic_growth.1 (matrix_relation_complexity_bound i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((int_109 _).2 ?_)
      have hg : real_polynomial_complexity_bound k s (i + 1) (g i) = g i *
          (tot_100 k s (i + 1) - 2 * tot_100 k s i - 4 * period_point_functional k s) - 4 * period_point_functional k s := by
        rw [real_polynomial_complexity_bound, scaled_degree_difference_correction, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            tot_100 k s (i + 1) - 2 * tot_100 k s i - 4 * period_point_functional k s by linarith) h_loc_6513
        linarith
      have := mem_local_polynomial_submodule_iff.2 (hπ i (real_polynomial_complexity_bound k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (tot_100 k s (i + 1) - 2 * tot_100 k s i - 4 * period_point_functional k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mul_mem_weight_filtration_add_2 (polynomial_arithmetic_growth.2 hC) h_le_389) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_17659 inverse_matrix_relations)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodule_inf_eq_sup_1] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_le_4112 nonpos_of_binary_coordinates this
    · rw [associated_submodule_2, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine map_mem_of_monomials_mem_1 (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (int_109 _).2 ?_
      have h1 := mem_filtration_iff_support.1 (pow_le_weighted_submodule_1 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 (pow_le_weight_filtration inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := mem_local_polynomial_submodule_iff.2 (hY i a _ _ (by linarith) (mul_mem_weight_filtration_add_2 (polynomial_arithmetic_growth.2 hC) h_le_389)
          (by push_cast; linarith))
      rw [submodule_inf_eq_sup_1] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_le_4112 h_le_8102 this
    · rw [hc]
      refine iterated_product_mem_weight_filtration (fun a => polynomial_scale_index k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le_of_prod_mem (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (int_109 _).2 ?_) ha
      have hC' : C ∈ weight_filtration_1 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine wef_100 ?_ hC
        have := mul_le_mul_of_nonneg_left h_le_515 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mul_mem_weight_filtration_add_2 (height_bound_prod j P' hP') h_le_389)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (exists_map_of_aeval_eq_zero_iff p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J blo_104 => ?_)).1 (h_le_4112 (mem_local_polynomial_submodule_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine block_witt_lift (paired_coordinate_of_lt x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ (⟨j, hjs⟩ : Fin s))) (degree_weight_2 k s (i + 1) * N) :=
            mem_iff_support_weight_le.2 fun a ha =>
          (adjoint_bound_mono (coefficient_valuation_antitone (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_iff_support_weight_le.1 hR1 a ha)
        refine wef_100 ?_ (mul_mem_weight_filtration_add_2 ((hS J blo_104).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (degree_weight_gap hk (show j + 1 < i + 1 by omega) i.2) lie_103.le
        show _ ≤ degree_weight_2 k s (j + 1) * N
        linarith
      · refine wef_100 ?_ (mul_mem_weight_filtration_add_2 (hS J blo_104).2.1 h_le_389)
        have := mul_le_mul_of_nonneg_right (polynomial_weight_antitone hk (show j + 1 ≤ i from hj) i.2.le) lie_103.le
        show _ ≤ polynomial_weight k s (j + 1) * N
        linarith
  exact hle (prod_mem_ideal_pow_sum fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
