import Mathlib
import P.FieldRangeLeOfRatiosGenerate_M36557
import P.PolynomialExpressionBoundMapOfMonomial_M39928

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15
open Matrix MvPolynomial
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion valuation_subring_cover_condition valuation_comparison_at_level derivation_field_condition exists_common_zero_with_prescribed_values intermediate_field_valuation_condition_19

section
variable (D : IsHypersurfacePresentation)

theorem differentiable_point_germ_const_1 (c : ℂ) : D.DifferentiablePointGerm (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem differentiable_germ_add {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem differentiable_germ_sub {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem differentiable_germ_mul_2 {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem tripotent_decomposition_zero (M k : ℕ) : D.OrthogonalTripotentDecomposition M k (fun _ => 0) :=
  ⟨⟨differentiable_point_germ_const_1 D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem tripotent_decomposition_add {M k : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.OrthogonalTripotentDecomposition M k f) (hg : D.OrthogonalTripotentDecomposition M k g) :
    D.OrthogonalTripotentDecomposition M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨differentiable_germ_add D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have h_loc_13298 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') h_loc_13298).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem tripotent_decomposition_smul {M k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} (c : ℂ) (hf : D.OrthogonalTripotentDecomposition M k f) :
    D.OrthogonalTripotentDecomposition M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨differentiable_germ_mul_2 D (differentiable_point_germ_const_1 D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem tripotent_decomposition_mul_1 {M k k' : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.OrthogonalTripotentDecomposition M k f) (hg : D.OrthogonalTripotentDecomposition M k' g) :
    D.OrthogonalTripotentDecomposition M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨differentiable_germ_mul_2 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem tripotent_decomposition_sub_1 {M k : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.OrthogonalTripotentDecomposition M k f) (hg : D.OrthogonalTripotentDecomposition M k g) :
    D.OrthogonalTripotentDecomposition M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact tripotent_decomposition_add hf (tripotent_decomposition_smul (-1) hg)

theorem tripotent_decomposition_sum_2 {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → complex_coordinate_condition D.n ℝ → ℂ) (hf : ∀ i, D.OrthogonalTripotentDecomposition M k (f i)) :
    D.OrthogonalTripotentDecomposition M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tripotent_decomposition_zero (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact tripotent_decomposition_add (hf i) ih

theorem tripotent_decomposition_dot_product {M k r : ℕ} {u : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.OrthogonalTripotentDecomposition M k (u · l)) (x : Fin r → ℂ) :
    D.OrthogonalTripotentDecomposition M k (fun y => x ⬝ᵥ u y) := by
  show D.OrthogonalTripotentDecomposition M k (fun y => ∑ l, x l * u y l)
  exact tripotent_decomposition_sum_2 Finset.univ (fun l y => x l * u y l) (fun l => tripotent_decomposition_smul (x l) (hu l))
end

theorem weighted_ratio_eq_coordinate_ratio {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem exists_factor_of_proportional_coordinates (D : IsHypersurfacePresentation) {n : ℕ} (H V : complex_coordinate_condition D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.DifferentiablePointGerm (H · j))
    (hV : ∀ j, D.DifferentiablePointGerm (V · j)) (eva_108 : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : complex_coordinate_condition D.n ℝ → ℂ, D.DifferentiablePointGerm ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ h_loc_15386 using hH
  choose χ hχ h_mem_1785 using hV
  replace h_loc_15386 : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := h_loc_15386
  replace h_mem_1785 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := h_mem_1785
  let Φ : complex_coordinate_condition D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← h_loc_15386 _ y hy, ← h_mem_1785 _ y hy]
    exact weighted_ratio_eq_coordinate_ratio (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact eva_108 y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← h_loc_15386 j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z int_109 h_le_7113
      obtain ⟨y', hy', rfl⟩ := h_le_7113
      have h_ne_zero_123 : H y' j₀ ≠ 0 := by rw [h_loc_15386 j₀ y' hy']; exact int_109
      rw [key y' hy' j₀ h_ne_zero_123, div_eq_mul_inv, h_loc_15386 j₀ y' hy', h_mem_1785 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, h_loc_15386 j₀ y hy, h_mem_1785 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem quadratic_parameter_estimate_1 (n₀ N h_arg_1196 Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : h_arg_1196 ≤ n₀)
    (h_le_8461 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ h_arg_1196) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have curve_point_vanishing_of_fiber_hypotheses : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have polynomial_relation_iff : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast h_le_8461) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have h_le_5528 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_arg_1196 := by exact_mod_cast hr'
  have h_loc_23409 : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_arg_1196 := h1
      _ ≤ T * T ^ N ^ 2 * T ^ h_arg_1196 := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (Nat.pow_le_pow_left hN 2)) adj_101)
            (pow_le_pow_right₀ pol_110 hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn h_loc_23409 (by positivity) adj_101
      _ = T ^ e := by rw [he]; ring
  have h_loc_17865 : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ pol_110 (by rw [he]; omega)
  have h_lt_505 : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have integral_base_eq : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_3322 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) h_le_3322
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem continuous_differentiability_1 : analytic_continuation_of_valued_polynomial := by
  intro h_arg_272 n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ h_exists_127 h_le_8461 hE k r' n u h g k' S B hB0 hS hu hli hg h_loc_23285 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : differential_anticommutes_with_action D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_arg_272 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ differential_anticommutes_with_action D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantH_1 : ∀ j, D.OrthogonalTripotentDecomposition M k' (g · j) := fun j => (hg j).1
  choose directional_valuation_bounds idempotent_1 using fun j => (hg j).2
  let H : complex_coordinate_condition D.n ℝ → Fin n → ℂ := fun y j => directional_valuation_bounds j ⬝ᵥ u y
  have h_loc_9366 : ∀ j, D.OrthogonalTripotentDecomposition M k (H · j) := fun j => tripotent_decomposition_dot_product hu (directional_valuation_bounds j)
  have finite_place_matrix_height : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => idempotent_1 j y hy
  have h_ne_zero_784 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => finite_place_matrix_height y hy ▸ (h_loc_23285 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_loc_23285 y hy).2
    exact ⟨t, fun i => by rw [ht, finite_place_matrix_height y hy]; rfl⟩
  have finite_family_of_valuation_bound : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, BoundedAlgebraicInteger B (t * u y l) := fun y => (hH y y.2).1.2
  have polynomial_growth_of_matrix_bounds : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, BoundedAlgebraicInteger B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (IntegralLinearIndependence.exists_bounded_local_ideal_expansion : BoundedAlgebraicInteger B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose exists_injective_matrix_extension h_le_3305 finite_family_of_valuation_bound using finite_family_of_valuation_bound
  choose tg h_arg_7264 polynomial_growth_of_matrix_bounds using polynomial_growth_of_matrix_bounds
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2)
  have h_le_1608 : ∀ p q, BoundedAlgebraicInteger (B + B) (R p q) := by
    intro p q
    show BoundedAlgebraicInteger (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact IntegralLinearIndependence.exists_bounded_local_ideal_expansion
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact IntegralLinearIndependence.mul (polynomial_growth_of_matrix_bounds _ _) (finite_family_of_valuation_bound _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using IntegralLinearIndependence.root_weight_of_positive_form (IntegralLinearIndependence.mul (polynomial_growth_of_matrix_bounds p.1 p.2.2) (finite_family_of_valuation_bound p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact IntegralLinearIndependence.exists_bounded_local_ideal_expansion
  let V : ((Fin n × Fin r') → ℂ) → complex_coordinate_condition D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_loc_5932 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * exists_injective_matrix_extension p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => directional_valuation_bounds q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_loc_5932]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * exists_injective_matrix_extension p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hlo_136 := IntegralLinearIndependence.integral_linear_independence (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_le_1608 hrank x₀ hx₀
  obtain ⟨v, ⟨h_mem_2323, h_loc_12225⟩, y₂, hy₂, j₂, h_ne_zero_1148⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, BoundedAlgebraicInteger (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v wed_100 => show v ∈ Z from hc v wed_100) hlo_136
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_ne_zero_784 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_loc_12097 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_mem_2323 (⟨y, hy⟩, i, j)
      rw [h_loc_5932] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_arg_7264 ⟨y, hy⟩ hg0) (h_le_3305 ⟨y, hy⟩))
      · exact h4
  have h_loc_4486 : ∀ j, D.OrthogonalTripotentDecomposition M k (V v · j) := fun j => tripotent_decomposition_dot_product hu (fun l => v (j, l))
  have h_loc_13280 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.OrthogonalTripotentDecomposition M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      tripotent_decomposition_sub_1 (tripotent_decomposition_mul_1 (constantH_1 i) (h_loc_4486 j)) (tripotent_decomposition_mul_1 (constantH_1 j) (h_loc_4486 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_loc_12097 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : complex_coordinate_condition D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_le_8158 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have exc_101 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_loc_13280 y hy i j
      rw [ht i, ht j] at h5
      have abv_100 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 abv_100).resolve_left exc_101
    have exists_homogeneous_specialization : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_le_8158 y hy hgy]; ring
    have h_loc_17746 : D.DifferentiablePointGerm (fun y => 1 + m y) := differentiable_germ_add D (differentiable_point_germ_const_1 D 1)
      (differentiable_germ_sub D (differentiable_germ_mul_2 D (h_loc_9366 i).1.1 (h_loc_4486 j).1.1) (differentiable_germ_mul_2 D (h_loc_9366 j).1.1 (h_loc_4486 i).1.1))
    rcases hE.valuation_bound_of_matrix_estimates k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantH_1 l₁) (constantH_1 l₁) h_loc_17746 exists_homogeneous_specialization with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have spe_100 : m y₁ = 0 := h_le_8158 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + spe_100
  obtain ⟨ψ, hψ, h_loc_7902⟩ := exists_factor_of_proportional_coordinates D H (V v) (fun j => (h_loc_9366 j).1.1) (fun j => (h_loc_4486 j).1.1) h_ne_zero_784
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_ne_zero_1148 (by rw [h_loc_7902 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.valuation_bound_of_matrix_estimates k (V v · j₂) (H · j₂) ψ (h_loc_4486 j₂) (h_loc_9366 j₂) hψ (fun y hy => h_loc_7902 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_1148
      rw [h_loc_7902 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact IntegralLinearIndependence.mono (h_loc_12225 (j, l)) (quadratic_parameter_estimate_1 n₀ D.n (differential_anticommutes_with_action D) Δ M k n r' B hB0 h_exists_127 (hde.trans h_exists_127) h_le_8461 hr')
    · intro y hy j
      rw [idempotent_1 j y hy, ← hc y hy]
      exact (h_loc_7902 y hy j).symm

end finite_scale_index.polynomial_differential_condition_15
