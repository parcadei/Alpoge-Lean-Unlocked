module
public import P.LocalComponentLifting_M17457
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.LogQuadraticBound_M64423

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

def rectangular_scalar_matrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def scalar_parameter_matrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem linear_form_matrix_decomposition_1 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    linear_form_mul_matrix (1 : A) (-a) N * rectangular_scalar_matrix a N + scalar_parameter_matrix a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, linear_form_mul_matrix, rectangular_scalar_matrix, scalar_parameter_matrix, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem binary_monomial_row_mul_linear_form {A : Type} [CommRing A] (a : A) (N : ℕ) :
    binary_monomial_row (a, 1) (N + 1) * linear_form_mul_matrix (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, linear_form_mul_matrix, binary_monomial_row, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem remainder_action_eq_zero {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : arithmeticAction_1 W (binary_monomial_row (a, 1) (N + 1)) x = 0) : arithmeticAction_1 W (scalar_parameter_matrix a N) x = 0 := by
  funext i
  rw [binary_map_apply_eq_sum, Pi.zero_apply]
  have h := congrFun hx ()
  rw [binary_map_apply_eq_sum, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [scalar_parameter_matrix, binary_monomial_row, hi] using h
  · simp [scalar_parameter_matrix, hi]

theorem cast_binary_monomial_row {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    cast_int_matrix 𝔽 (binary_monomial_row ((u, 1) : ℤ × ℤ) N) = binary_monomial_row ((u : 𝔽), 1) N := by
  ext _ i
  simp [cast_int_matrix, binary_monomial_row]

theorem cast_linear_form_matrix {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) (-u) N) = linear_form_mul_matrix (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [cast_int_matrix, linear_form_mul_matrix, Matrix.map_apply]
  split_ifs <;> simp

theorem rank_bound_le_max {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (N : ℕ) :
    Fin_101.eta_100 (𝔟.b (N + 1)) - Fin_101.eta_100 (𝔟.b N) ≤ 𝔟.exi_111 := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) := by
    intro m n hmn
    simp only [← SaturatedSiegelFamilyData.eventually_exists_ratio_multiplier_1 𝔟 hp]
    exact Fin_101.subspace_measure_strict_mono.monotone (SaturatedSiegelFamilyData.eval_mem_complexity_filtration_1 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_ratio_multiplier N

theorem model_rank_zero_le {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) : Fin_101.eta_100 (𝔟.b 0) ≤ 0 := by
  have h := Fin_101.subspace_measure_strict_mono.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [Fin_101.rank_top_eq_card] at h
  simpa using h

theorem model_rank_le_mul_degree {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (N : ℕ) :
    Fin_101.eta_100 (𝔟.b N) ≤ N * 𝔟.exi_111 := by
  induction N with
  | zero => simpa using model_rank_zero_le 𝔟
  | succ n ih =>
    have h := rank_bound_le_max 𝔟 n
    push_cast
    linarith

theorem degree_le_model_rank {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) (N : ℕ) :
    N * 𝔟.exi_111 - 𝔟.coefficient_bound_of_algebraic_independence ≤ Fin_101.eta_100 (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b N) ≤ 𝔟.coefficient_bound_of_algebraic_independence := le_ciSup h N
  linarith

theorem model_kernel_eq_linear_form_image {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).exi_108 (cast_int_matrix 𝔽 (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) (-u) N)) := by
  rw [cast_binary_monomial_row, cast_linear_form_matrix]
  apply le_antisymm
  · rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).exi_108 (binary_monomial_row ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← int_102.Sub.inf_val]
      exact hx
    obtain ⟨hxS, h_le_530⟩ := Submodule.mem_inf.mp hx2
    have hxe := int_102.Sub.mem_matrix_preimage_iff.mp h_le_530
    rw [int_102.Sub.bot_val, Submodule.mem_bot] at hxe
    have h_exists_135 := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : arithmeticAction_1 M.W (linear_form_mul_matrix (1 : 𝔽) (-(u : 𝔽)) N * rectangular_scalar_matrix (u : 𝔽) N + scalar_parameter_matrix (u : 𝔽) N) x = x := by
      rw [linear_form_matrix_decomposition_1]
      simp
    rw [arithmetic_action_add, LinearMap.add_apply, remainder_action_eq_zero _ _ x hxe, add_zero, ← matrix_action_comp_1] at key
    refine int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, ?_, key⟩
    rw [← h_exists_135]
    refine int_102.Sub.mem_matrix_preimage_iff.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.matrix_pullback_comp, binary_monomial_row_mul_linear_form, int_102.Sub.matrix_preimage_zero]
    exact le_top

theorem monomial_image_le_fiber {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (cast_int_matrix 𝔽 (binary_monomial_row ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.exi_113 ((u : 𝔽), 1) := by
  rw [cast_binary_monomial_row]
  exact le_iSup (fun e => (𝔟.b e).map (binary_monomial_row ((u : 𝔽), 1) e)) N

theorem exists_matching_graded_model {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    ∃ G : GradedWittAction M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.exi_113 ((u : 𝔽), 1)) ∧ G.rk = 𝔟.exi_111 ∧ G.dg = 𝔟.coefficient_bound_of_algebraic_independence :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.exi_113 ((u : 𝔽), 1)
     rk := 𝔟.exi_111
     dg := 𝔟.coefficient_bound_of_algebraic_independence
     multiplier_le_cubic := model_rank_le_mul_degree 𝔟
     value_le_lift := degree_le_model_rank 𝔟 h
     succ_diff_le_rank := rank_bound_le_max 𝔟
     eventually_ker_le_eval_ker := model_kernel_eq_linear_form_image 𝔟
     absolute_value_comparison_of_extension_tests := monomial_image_le_fiber 𝔟
     fiber_rank_eq := fun _ => SaturatedSiegelFamilyData.fiber_rank_eq 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem reduce_int_matrix {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toPol_101 t : Matrix κ ι O) : Matrix κ ι 𝔽) = cast_int_matrix 𝔽 t := by
  ext i j
  simp [toF, toPol_101, cast_int_matrix]

theorem exists_prime_ideal_subobject {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : Fin_101.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : com_125.Field.PrimeIdealModel 𝔽 O M P 𝔓) :
    ∃ ib : SubobjectRealization M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.disjoint_average_norm_dist_bounds S = B.disjoint_average_norm_dist_bounds S := by
  refine ⟨{ disjoint_average_norm_dist_bounds := B.disjoint_average_norm_dist_bounds, pure := B.prime_congruence_1, bot := ?_, sum_index_submodule := B.prime_comparison_eq, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.prime_congruence_1 (⊥ : M.Sub ι)
    rw [Fin_101.bottom_weight_eq_zero] at h
    exact (Closed_1.PrincipalPartBasis.eq_of_le_of_coatom Closed_1.bot_basis_and_rank.1 h.1 bot_le (by rw [h.2, Closed_1.bot_basis_and_rank.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.local_lattice_map_eq_inf (toPol_101 t) S S'
    rw [reduce_int_matrix, B.integer_matrix_compat, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.local_subspace_map (toPol_101 t) S
    rw [reduce_int_matrix, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end com_125.Field.NumberFieldPrimeSets
