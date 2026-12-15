import P.RankedValueSpace_M16746
import P.AlgebraicIndependentOfAdjoinEqTop_M22744
import P.ExistsApproxOfDecompositionInvariant_M36474
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedFieldPolynomials.Y
open MvPolynomial IntermediateField DynamicalSetting_1 Set UniformBounds_1.IntermediateAlgebras
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)
open UniformPoints_1.W (AdicFiberLiftingHypotheses has_normalized_inverse_data adic_fiber_bound_mono)

theorem card_le_pow_of_binary_map_height_bound {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e X) → UniformPoints_1.complex_realization_condition c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (nat_matrix_cast : CutOutInWeight_1 δ Z) (dom : ∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ poi_100 (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, int_109⟩ := nat_matrix_cast
  obtain ⟨h_arg_10762, h_mem_2487⟩ : ∃ h_arg_10762 : Set (MvPolynomial (Fin N) k), h_arg_10762 = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ poi_100 (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ h_arg_10762, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ h_arg_10762, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [int_109]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := exists_approx_of_decomposition_invariant (Ω := adjoin ℚ t) A
      have mul_pair_indexed_matrix_apply : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ h_arg_10762 := fun i => by
        rw [h_mem_2487]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (int_109 ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (eval_linear_combination_eq_zero_iff li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (mul_pair_indexed_matrix_apply i), mul_zero]
    obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := H Z ⟨h_arg_10762, fun A hA => (h_mem_2487 ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, projection_eq_of_bracket_eq_zero⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [h_mem_2487] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def recursive_degree_bound_1 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (recursive_degree_bound_1 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + recursive_degree_bound_1 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem bounded_decomposition_of_component_bounds {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight_1 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 (c₁ δ) Z)
    (exists_universal_support_polynomial : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), CutOutInWeight_1 δ Z → (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ poi_100 Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight_1 δ X → (∀ Z, Irred_1 X Z → (N : ℕ∞) < (vanishing_ideal_1 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ recursive_degree_bound_1 c₁ c₂ n δ ∧ poi_100 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 (recursive_degree_bound_1 c₁ c₂ n δ) Z ∧ ∀ e, ¬ UniformBounds_1.GeneralPosition_1.Dominates_1 e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z int_109 => ((h Z (h3 Z int_109).1).not_ge ?_).elim⟩
    simpa using height_irreducible_le (h3 Z int_109).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = recursive_degree_bound_1 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : recursive_degree_bound_1 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ poi_100 Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred_1 X Y ∧ CutOutInWeight_1 (B₁ + B₃) Y ∧ ∀ e, ¬ UniformBounds_1.GeneralPosition_1.Dominates_1 e Y := fun Z int_109 => by
      obtain ⟨iZ, nat_matrix_cast⟩ := unit_equation_ratio_height_le Z int_109
      by_cases q : ∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, projection_eq_of_bracket_eq_zero⟩ := exists_universal_support_polynomial B₁ n₁ Z (local_mean_square_mono l₁ nat_matrix_cast) q
        rw [← e₂] at p1
        obtain ⟨𝒴, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := nat_matrix_cast
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_prime_of_irreducible iZ
            have := vanishing_ideal_prime_of_irreducible iY
            have lt : vanishing_ideal_1 Z < vanishing_ideal_1 Y := ⟨fun A hA => mem_vanishing_ideal_iff.2 fun y hy => mem_vanishing_ideal_iff.1 hA y (irreducible_subset iY hy).1,
              fun le => p2 (mem_vanishing_ideal_iff.1 (le (mem_vanishing_ideal_iff.2 fun y hy => (irreducible_subset iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at mixed_anticommutator_eq_scaled_delta h_le_4472
        refine ⟨𝒴, mixed_anticommutator_eq_scaled_delta.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, projection_eq_of_bracket_eq_zero y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, weierstrass_coordinate_data, log_growth_bound_1⟩ := h_le_4472 Y hY
        refine ⟨⟨?_, iY.2⟩, local_mean_square_mono (Nat.le_add_left _ _) weierstrass_coordinate_data, log_growth_bound_1⟩
        obtain ⟨T, -, hT⟩ := weierstrass_coordinate_data
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨irreducible_subset iZ (irreducible_subset iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, local_mean_square_mono (l₁.trans (Nat.le_add_right _ _)) nat_matrix_cast, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 map_ring_bifiltration_exp_mul_exp using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_bi_union_le_mul (finite_of_encard_le_coe map_zeta_ratio_inv_action) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (map_zeta_ratio_inv_action.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, int_109, hermitian_lie_family⟩ := determinant_product_equations_of_fintype.ge hx.1
      obtain ⟨Y, hY, index_weight_2⟩ := f2 Z int_109 ⟨hermitian_lie_family, hx.2⟩
      exact ⟨Y, mem_biUnion int_109 hY, index_weight_2⟩
    · obtain ⟨Z, int_109, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, weierstrass_coordinate_data, q⟩ := map_ring_bifiltration_exp_mul_exp Z int_109 Y hY
      exact ⟨iY, local_mean_square_mono (Nat.le_add_left _ _) weierstrass_coordinate_data, q⟩

theorem degree_bound_le_adic_lifting_bound {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ AdicFiberLiftingHypotheses 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ AdicFiberLiftingHypotheses 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, recursive_degree_bound_1 c₁ c₂ n δ ≤ AdicFiberLiftingHypotheses 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (adic_fiber_bound_mono (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = recursive_degree_bound_1 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : recursive_degree_bound_1 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : has_normalized_inverse_data 20 1000000 δ B₁ := e₁ ▸ has_normalized_inverse_data.max (has_normalized_inverse_data.measure_singleton_eq_zero le_rfl) ((b₁ δ).trans (adic_fiber_bound_mono (by norm_num) (by norm_num) le_rfl))
    have h2 : has_normalized_inverse_data 20 1000100 δ (c₂ B₁) := has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : has_normalized_inverse_data 20 1000100 δ B₂ := e₂ ▸ has_normalized_inverse_data.max (has_normalized_inverse_data.mono h1 (by norm_num)) h2
    have h4 : has_normalized_inverse_data 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ has_normalized_inverse_data.cont_diff_at_complex_linear_apply (ih B₂) h3 le_rfl
    have h5 : has_normalized_inverse_data 20 (1000200 * (n + 1) + 1000100) δ B₁ := has_normalized_inverse_data.mono h1 (by omega)
    rw [eB]
    exact has_normalized_inverse_data.mono (has_normalized_inverse_data.add (has_normalized_inverse_data.mul (has_normalized_inverse_data.mono h5 (Nat.le_succ _)) (has_normalized_inverse_data.resolution_step_of_smooth h4 (by norm_num) (by norm_num)) (by norm_num)) (has_normalized_inverse_data.mono (has_normalized_inverse_data.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem local_orbit_comparison (uniform_polynomial_condition_of_prime_bounds : UniformPoints_1.Y.number_field_subextension_criterion) (real_linear_combination_period_formula : UniformPoints_1.Y.component_and_linear_image_closure_bounds) : UniformPoints_1.Y.matrix_growth_condition_1 := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := uniform_polynomial_condition_of_prime_bounds v w
  obtain ⟨c₁, b₁, h₁⟩ := real_linear_combination_period_formula
  refine ⟨fun s => recursive_degree_bound_1 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X total_degree_X_and_coeff_le_one => ?_⟩
  · have n1 : has_normalized_inverse_data 21 1 s 250 := has_normalized_inverse_data.exists_exponential_counting_parameters (j := 0) (by norm_num) (by norm_num)
    have power_growth_estimate_of_le_pow : has_normalized_inverse_data 21 2 s (250 * 250) := has_normalized_inverse_data.mul n1 n1 (by norm_num)
    have polynomial_bound_by_sixth_power : has_normalized_inverse_data 21 3 s (250 * 250 * 250) := has_normalized_inverse_data.mul power_growth_estimate_of_le_pow (has_normalized_inverse_data.mono n1 (by norm_num)) (by norm_num)
    have s2 : has_normalized_inverse_data 21 3 s (s + 1 + 1) := has_normalized_inverse_data.mono (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.measure_singleton_eq_zero (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : has_normalized_inverse_data 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (has_normalized_inverse_data.mul polynomial_bound_by_sixth_power s2 (by norm_num))
    exact has_normalized_inverse_data.mono (has_normalized_inverse_data.iterated_finite_family_bound (degree_bound_le_adic_lifting_bound b₁ b₂ (s + 1) s) (has_normalized_inverse_data.measure_singleton_eq_zero le_rfl) hb (by norm_num)) (by norm_num)
  · exact bounded_decomposition_of_component_bounds (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => card_le_pow_of_binary_map_height_bound t (h₂ δ k N hδ t ht)) (s + 1) s hN X total_degree_X_and_coeff_le_one
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end UniformPoints_1.ValuedFieldPolynomials.Y
