import P.NumberFieldPolynomialProperty_M65210
import P.WeightSingle_M81211
import P.NullSuccEqSup_M42359

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

section h_arg_11848
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem polynomial_arithmetic_growth {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n} {x : ℝ} :
    ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_filtration_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)
        _ 1 x ↔ Q ∈ weight_filtration_1 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_iff_support_weight_le.2 fun a ha => ?_, fun hQ => MultivariatePolynomials_1.rename_mem_weight_filtration h (ω := 1) hQ⟩
  have inj : Function.Injective (ArithmeticGrowth.lift_relation_term_to_ball_iteration (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (ArithmeticGrowth.lift_relation_term_to_ball_iteration (κ := κ) (φ := φ) (s := s) n v).1.2 = (ArithmeticGrowth.lift_relation_term_to_ball_iteration (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_iff_support_weight_le.1 hQ (Finsupp.mapDomain (ArithmeticGrowth.lift_relation_term_to_ball_iteration n) a) (by
    rw [ArithmeticGrowth.padic_atlas_map, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (MultivariatePolynomials_1.weight_rename_of_proportional h 1 a).symm.trans_le this

private theorem coefficient_valuation_antitone {i j : Fin s} (h : j ≤ i) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
    (ArithmeticGrowth.level_indices κ j) l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
    (ArithmeticGrowth.level_indices κ i) l := by
  have sub : l ∈ ArithmeticGrowth.level_indices (ι := ι) (φ := φ) κ j → l ∈ ArithmeticGrowth.level_indices (ι := ι)
      (φ := φ) κ i := by
    simp only [ArithmeticGrowth.level_indices, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem earlier_coordinate_mem_submodule {N : ℝ} {y : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) →
    ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ}
    (x : indexed_polynomial_data ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y (indexed_lattice_pair_1 κ n x j)
        ≤ ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y
        (iterated_lattice_inf_1 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [iterated_lattice_inf_1, dif_pos j.2, ArithmeticGrowth.submodule_inf_eq_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [iterated_lattice_inf_1]
    split_ifs
    · rw [ArithmeticGrowth.submodule_inf_eq_sup]
      exact le_sup_of_le_left ih
    · exact ih
end h_arg_11848


theorem weighted_filtration_estimate : weighted_filtration_condition_1 := by
  intro h1f h_arg_3696 h_arg_2509 h_arg_7721 h_arg_7848 h_arg_13831 ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds h_loc_21703 z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have valuation_extension_of_approximation := h_loc_21703.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := ArithmeticGrowth.real_place_factor_pos_2 (s := s) hk
  have h_le_4186 : 3 ≤ ArithmeticGrowth.real_place_factor_1 k s * N := h_loc_21703.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have lie_103 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : ArithmeticGrowth.poly_growth_constant k = k * k + k := by rw [ArithmeticGrowth.poly_growth_constant]; ring
  have h_le_515 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨matrix_relation_complexity_bound, generated_algebra_coordinate_derivation⟩ := h_arg_2509 ι κ φ n s k ρ u p integer_ring_criterion_of_saturation hρ hu
  obtain ⟨r, hr⟩ : ∃ r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n),
    r = fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n,
    U = fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := h_arg_7721 h1f ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hρ hy
  have hπ := h_arg_7848 h1f ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hu hy
  have hcp := h_arg_13831 h1f ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hy
  have h_loc_11894 := h_arg_3696 ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation g τ γ x p N hA hN
  rw [← hr] at generated_algebra_coordinate_derivation hY ⊢
  rw [← hU]
  have hm : ∀ j, (ArithmeticGrowth.filtration_cutoff k s (j + 1) N : ℝ) ≤ ArithmeticGrowth.polynomial_weight_1 k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (ArithmeticGrowth.polynomial_weight_succ_pos hk j) lie_103).le
  have height_bound_prod : ∀ (j : ℕ) (P : Fin (ArithmeticGrowth.filtration_cutoff k s (j + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
      fun _ : ι => n),
      (∀ a, P a ∈ ArithmeticGrowth.relation_filtration_submodule p n k r τ γ U j) →
      ∏ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weight_filtration_1 p (ArithmeticGrowth.finite_ball_iteration_bound
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, polynomial_arithmetic_growth]
    refine ArithmeticGrowth.mem_filtration_of_le_2 ?_ (ArithmeticGrowth.pow_le_weight_filtration_1 (ArithmeticGrowth.tower_submodule_le_filtration j) _ (prod_mem_ideal_pow_sum
        hP))
    have h1 := mul_le_mul_of_nonneg_right (ArithmeticGrowth.growth_mul_weight_le_quarter (s := s) hk (j + 1))
        lie_103.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ ArithmeticGrowth.poly_growth_constant k
            by linarith) (by linarith) (mul_pos (ArithmeticGrowth.polynomial_weight_succ_pos hk j) lie_103).le
    linarith
  have hI : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k r ≤ weight_filtration_1 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine map_mem_of_support_monomials_mem_1 (ev (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (fun _ : κ => n) r) fun a ha => ArithmeticGrowth.mem_filtration_of_le_2 ?_
        (polynomial_arithmetic_growth.1 (generated_algebra_coordinate_derivation a))
    exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (ArithmeticGrowth.filtration_cutoff k s (i + 1) N) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n, (∀ a,
          P a ∈ ArithmeticGrowth.relation_filtration_submodule p n k r τ γ U i) →
      ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s), R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
          (ArithmeticGrowth.level_indices κ i)) (ArithmeticGrowth.coefficient_growth_factor_1 k s
          (i + 1) * N) →
        R ∈ weight_filtration_1 p _ _ 1 (ArithmeticGrowth.filtration_exponent k s (i + 1) * N) →
        (∏ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ ArithmeticGrowth.padic_polynomial_atlas_1
            p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y'
            (indexed_lattice_pair_1 κ n x i) from
    fun i P hP R h1 h2 => ArithmeticGrowth.padic_transform_mem_1.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 h_le_389
  subst hij
  have hs : 0 < s := i.pos
  have denominator_ne_zero_and_spec := mul_le_mul_of_nonneg_right (ArithmeticGrowth.weight_tail_le_two_thirds hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      lie_103.le
  have h_loc_2383 := mul_le_mul_of_nonneg_right (ArithmeticGrowth.weight_tail_le_two_thirds hk hs i.2.le) lie_103.le
  have hqm : ArithmeticGrowth.poly_growth_constant k * ArithmeticGrowth.filtration_cutoff k s (i + 1) N + ArithmeticGrowth.filtration_exponent k s (i + 1)
      * N ≤ ArithmeticGrowth.filtration_exponent k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (ArithmeticGrowth.poly_growth_constant_pos hk).le
    rw [ArithmeticGrowth.weight_tail_eq_succ_add i.2]
    linarith
  have h_loc_22810 : (∏ a, ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ uniform_projective_property p
      (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
    MultivariatePolynomials_1.mem_weight_filtration_of_lt_1 (mul_mem_weight_filtration_add_2 (height_bound_prod i P hP) h_le_389) (by linarith)
  refine ArithmeticGrowth.mem_submodule_fold_lattice_pairs (ArithmeticGrowth.padic_transform_mem_1.2 ⟨h_loc_22810, h_loc_11894 i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, mat_106, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 mat_106
  obtain ⟨h_loc_16674, extend_with_witnesses⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have BoundedAnalyticChart : g i f ≤ k := h_loc_16674 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h_loc_6513 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 extend_with_witnesses
  have h_loc_17659 : (g i f : ℝ) ≤ k := Nat.cast_le.2 BoundedAnalyticChart
  show _ ∈ ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (((iterated_lattice_inf_1 κ n x i ⊓
      coordinate_lattice_pairs κ n i) ⊓ ArithmeticGrowth.bounded_parameter_pairs κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (x.2.2.1 i
        f) + ArithmeticGrowth.real_place_factor_1 k s)))
  rw [ArithmeticGrowth.submodule_inf_eq_sup, ArithmeticGrowth.submodule_inf_eq_sup, ArithmeticGrowth.submodule_inf_eq_sup, h_loc_16674]
  obtain ⟨Z₀, h_le_8020⟩ : ∃ Z₀, Z₀ = ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y'
      (iterated_lattice_inf_1 κ n x i) ⊔ ArithmeticGrowth.padic_polynomial_atlas_1 p
      (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (coordinate_lattice_pairs κ n i) ⊔
    ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (ArithmeticGrowth.bounded_parameter_pairs κ n) ⊔
        ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (g i f) +
          ArithmeticGrowth.real_place_factor_1 k s))) := ⟨_,
          rfl⟩
  have block_witt_lift : ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (iterated_lattice_inf_1 κ n x i) ≤ Z₀ :=
    h_le_8020 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_le_4112 : ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (coordinate_lattice_pairs κ n i) ≤ Z₀ := h_le_8020 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have h_le_8102 : ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y' (ArithmeticGrowth.bounded_parameter_pairs κ n) ≤
      Z₀ := h_le_8020 ▸ le_sup_of_le_left le_sup_right
  have nonpos_of_binary_coordinates : ArithmeticGrowth.padic_polynomial_atlas_1 p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1)
          (g i f) + ArithmeticGrowth.real_place_factor_1 k s))) ≤ Z₀ := h_le_8020 ▸ le_sup_right
  rw [← h_le_8020]
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (ArithmeticGrowth.padic_atlas_map (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← int_109]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * ArithmeticGrowth.real_place_factor_1 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, ArithmeticGrowth.filtration_cutoff k s (a + 1) N := ⟨_, rfl⟩
  have evr_100 : 3 * ArithmeticGrowth.real_place_factor_1 k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have blm_100 : (b : ℝ) ≤ 3 * ArithmeticGrowth.real_place_factor_1 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * ArithmeticGrowth.real_place_factor_1 k s * N by positivity)]
  have h_loc_22604 : (c : ℝ) ≤ 1 + 2 * ArithmeticGrowth.polynomial_weight_1 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (ArithmeticGrowth.sum_weights_le_twice_last hk i.2.le) lie_103.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : ArithmeticGrowth.polynomial_weight_1 k s (i + 1) * N < ArithmeticGrowth.filtration_cutoff k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := ArithmeticGrowth.twelve_mul_weight_le_succ hk i.2
  have s2 := ArithmeticGrowth.real_place_factor_mul_le_weight hk i.2
  have h_loc_5923 := mul_le_mul_of_nonneg_right s1 lie_103.le
  have h_loc_12199 := mul_le_mul_of_nonneg_right s2 lie_103.le
  obtain ⟨E, hE⟩ : ∃ E, ArithmeticGrowth.filtration_cutoff k s (i + 1) N = E + b + c := by
    have : b + c ≤ ArithmeticGrowth.filtration_cutoff k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ ArithmeticGrowth.filtration_cutoff k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨ArithmeticGrowth.filtration_cutoff k s (i + 1) N - (b + c), by omega⟩
  have hle_121 : (ArithmeticGrowth.filtration_cutoff k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have inverse_matrix_relations : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have exi_122 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hle_121, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ associated_submodule_2 p _ n k r ⊔ null p _ n k r τ γ U i) * weight_filtration_1 p _ _ 1 k) ^
      ArithmeticGrowth.filtration_cutoff k s (i + 1) N ≤ Z := by
    rw [hE]
    refine ArithmeticGrowth.mul_weight_filtration_le (y := k * k) ?_ hI ((ArithmeticGrowth.null_submodule_le_weight_filtration i).trans
        (ArithmeticGrowth.mem_filtration_of_le_2 h_le_515)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact ArithmeticGrowth.mem_filtration_of_le_2 (mul_le_mul_of_nonneg_right h_loc_17659
          (by linarith)) (pow_mem_weight_filtration_4 (polynomial_arithmetic_growth.1 (matrix_relation_complexity_bound i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((int_109 _).2 ?_)
      have hg : ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (g i f) = g i f * (ArithmeticGrowth.polynomial_weight_1 k s
          (i + 1) - 2 * ArithmeticGrowth.polynomial_weight_1 k s i - 4 * ArithmeticGrowth.real_place_factor_1 k s) - 4 *
              ArithmeticGrowth.real_place_factor_1 k s := by
        rw [ArithmeticGrowth.polynomial_family_evaluation_bound_1, ArithmeticGrowth.polynomial_growth_factor, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ ArithmeticGrowth.polynomial_weight_1 k s
            (i + 1) - 2 * ArithmeticGrowth.polynomial_weight_1 k s i - 4 * ArithmeticGrowth.real_place_factor_1 k s by linarith) h_loc_6513
        linarith
      have := ArithmeticGrowth.padic_transform_mem_1.2 (hπ i f (ArithmeticGrowth.polynomial_family_evaluation_bound_1 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (ArithmeticGrowth.polynomial_weight_1 k s (i + 1) - 2 * ArithmeticGrowth.polynomial_weight_1 k s i - 4 *
            ArithmeticGrowth.real_place_factor_1 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_weight_filtration_add_2 (polynomial_arithmetic_growth.2 hC) h_le_389) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_17659 inverse_matrix_relations)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [ArithmeticGrowth.submodule_inf_eq_sup] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_le_4112 nonpos_of_binary_coordinates this
    · rw [associated_submodule_2, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine map_mem_of_support_monomials_mem_1 (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (int_109 _).2 ?_
      have h1 := mem_filtration_iff_support.1 (ArithmeticGrowth.pow_le_weighted_submodule inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 (ArithmeticGrowth.pow_le_weight_filtration_1 inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := ArithmeticGrowth.padic_transform_mem_1.2 (hY i a _ _
          (by linarith) (mul_mem_weight_filtration_add_2 (polynomial_arithmetic_growth.2 hC) h_le_389) (by push_cast; linarith))
      rw [ArithmeticGrowth.submodule_inf_eq_sup] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_le_4112 h_le_8102 this
    · rw [hc]
      refine ArithmeticGrowth.iterated_filtration_bound
          (fun a => ArithmeticGrowth.filtration_cutoff k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine submodule_pow_le_of_prod (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (int_109 _).2 ?_) ha
      have hC' : C ∈ weight_filtration_1 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine ArithmeticGrowth.mem_filtration_of_le_2 ?_ hC
        have := mul_le_mul_of_nonneg_left h_le_515 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mul_mem_weight_filtration_add_2 (height_bound_prod j P' hP') h_le_389) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (ArithmeticGrowth.padic_atlas_map p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J blo_104 => ?_)).1 (h_le_4112 (ArithmeticGrowth.padic_transform_mem_1.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine block_witt_lift (earlier_coordinate_mem_submodule x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (ArithmeticGrowth.level_indices κ (⟨j, hjs⟩ : Fin s))) (ArithmeticGrowth.coefficient_growth_factor_1
          k s (i + 1) * N) :=
          mem_iff_support_weight_le.2 fun a ha =>
          (adjoint_bound_mono (coefficient_valuation_antitone (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_iff_support_weight_le.1 hR1 a ha)
        refine ArithmeticGrowth.mem_filtration_of_le_2 ?_ (mul_mem_weight_filtration_add_2 ((hS J blo_104).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (ArithmeticGrowth.auxiliary_index_step_le hk (show j + 1 < i + 1
            by omega) i.2) lie_103.le
        show _ ≤ ArithmeticGrowth.coefficient_growth_factor_1 k s (j + 1) * N
        linarith
      · refine ArithmeticGrowth.mem_filtration_of_le_2 ?_ (mul_mem_weight_filtration_add_2 (hS J blo_104).2.1 h_le_389)
        have := mul_le_mul_of_nonneg_right (ArithmeticGrowth.weight_tail_antitone hk (show j + 1 ≤ i from hj)
            i.2.le) lie_103.le
        show _ ≤ ArithmeticGrowth.filtration_exponent k s (j + 1) * N
        linarith
  exact hle (prod_mem_ideal_pow_sum fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ExplicitBounds_1.FinitePolynomialData
