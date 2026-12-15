module

public import P.ParameterIdentities_M29847
public import P.MemBlockSubobjectIff_M09364
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

namespace PolynomialMatrixRelations

theorem abs_pair_coefficient_le (local_pair_relation j o : ℕ) (hj : j < 2 * local_pair_relation) (ho : o < 2 * local_pair_relation) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * local_pair_relation - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * local_pair_relation - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * local_pair_relation) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * local_pair_relation - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * local_pair_relation - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * local_pair_relation) := by
    have h : (2 * local_pair_relation - j + o - 1).choose o ≤ 4 ^ (2 * local_pair_relation) :=
      calc (2 * local_pair_relation - j + o - 1).choose o ≤ 2 ^ (2 * local_pair_relation - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * local_pair_relation)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * local_pair_relation) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * local_pair_relation - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * local_pair_relation - j + o : ℕ) : ℤ))
      ≤ (((2 * local_pair_relation - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * local_pair_relation) := by rw [mul_one]; exact hc

theorem clog_add_one_le_log_mul (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have exc_100 := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_ne_zero_180 : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have exh_100 : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt exc_100) hp]

theorem log_bound_of_le_sq (N : ℕ) (hN : 1 ≤ N) : scaled_observable_preserves_invariant_tensors (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold scaled_observable_preserves_invariant_tensors
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def local_pair_matrix (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.local_pair_relation)) × Unit) (Fin (2 * F.local_pair_relation) × Fin k) ℚ :=
  Matrix.of fun p transform_germ_unique => F.residue_basis_lifts_of_injective_matrix a c p.1 transform_germ_unique

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem truncated_matrix_action (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.local_pair_relation) × Fin k → W)
    (m : Fin (k * (2 * F.local_pair_relation))) :
    arithmeticAction_1 W (F.pair_reindex_matrix a c n) x m = if (m : ℕ) < n then arithmeticAction_1 W (F.residue_basis_lifts_of_injective_matrix a c) x m else 0 := by
  rw [binary_map_apply_eq_sum]
  split_ifs with h
  · rw [binary_map_apply_eq_sum]; simp [pair_reindex_matrix, h]
  · simp [pair_reindex_matrix, h]

theorem arithmetic_action_pair_apply (a : ℕ) (c : Fin k) (x : Fin (2 * F.local_pair_relation) × Fin k → W)
    (p : Fin (k * (2 * F.local_pair_relation)) × Unit) : arithmeticAction_1 W (local_pair_matrix F a c) x p = arithmeticAction_1 W (F.residue_basis_lifts_of_injective_matrix a c) x p.1 := by
  simp [binary_map_apply_eq_sum, local_pair_matrix]

theorem arithmetic_action_index_apply (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) (x : Fin (2 * F.local_pair_relation) × Fin k → W)
    (u : Unit) : arithmeticAction_1 W (F.local_pair_row a c n) x u = arithmeticAction_1 W (F.residue_basis_lifts_of_injective_matrix a c) x n := by
  simp [binary_map_apply_eq_sum, local_pair_row]

theorem block_projection_apply {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    arithmeticAction_1 W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [binary_map_apply_eq_sum]
  split_ifs with h <;> simp [h]

theorem local_pair_matrix_preimage (a : ℕ) (c : Fin k) (n : ℕ) :
    int_102.Sub.exi_108 (F.pair_reindex_matrix a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.local_pair_relation)))) =
      int_102.Sub.exi_108 (local_pair_matrix F a c) (int_102.Sub.exi_108 (Matrix.of fun p q : Fin (k * (2 * F.local_pair_relation)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    truncated_matrix_action, block_projection_apply, arithmetic_action_pair_apply]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem local_pair_row_preimage (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) :
    int_102.Sub.exi_108 (F.pair_reindex_matrix a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.local_pair_relation)))) =
      int_102.Sub.exi_108 (F.pair_reindex_matrix a c n) ⊥ ⊓ int_102.Sub.exi_108 (F.local_pair_row a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, truncated_matrix_action, arithmetic_action_index_apply, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem pair_matrix_zero (a : ℕ) (c : Fin k) : F.pair_reindex_matrix a c 0 = 0 := by
  ext m transform_germ_unique
  simp [pair_reindex_matrix]

theorem coordinate_pair_subspace_zero (a : ℕ) (c : Fin k) : F.coordinate_pair_subspace a c 0 = F.S := by
  simp [coordinate_pair_subspace, pair_matrix_zero, int_102.Sub.matrix_preimage_zero]

theorem local_pair_row_kernel (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) :
    F.coordinate_pair_subspace a c ((n : ℕ) + 1) = F.coordinate_pair_subspace a c n ⊓ int_102.Sub.exi_108 (F.local_pair_row a c n) (⊥ : A.M.Sub Unit) := by
  simp only [coordinate_pair_subspace]
  rw [local_pair_row_preimage, inf_assoc]

theorem map_local_pair_subspace (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.coordinate_pair_subspace a c n).map (local_pair_matrix F a c) = block_subobject (F.S.map (local_pair_matrix F a c)) n := by
  unfold block_subobject
  simp only [coordinate_pair_subspace]
  rw [local_pair_matrix_preimage, int_102.Sub.map_inf_comap]

theorem local_pair_matrix_kernel_eq_bot (a : ℕ) (c : Fin k) :
    ((F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))).map (local_pair_matrix F a c) : A.M.Sub (Fin (k * (2 * F.local_pair_relation)) × Unit)) = ⊥ := by
  rw [map_local_pair_subspace]
  unfold block_subobject
  have h : int_102.Sub.exi_108 (Matrix.of fun p q : Fin (k * (2 * F.local_pair_relation)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.local_pair_relation) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.local_pair_relation)) × Unit)) = ⊥ := by
    ext y
    simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot, funext_iff, Pi.zero_apply, block_projection_apply]
    simp
  rw [h, inf_bot_eq]

theorem local_pair_matrix_entry (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) :
    block_projection_matrix_1 (κ := Unit) n * local_pair_matrix F a c = F.local_pair_row a c n := by
  ext u transform_germ_unique
  simp [block_projection_matrix_1, local_pair_matrix, local_pair_row, Matrix.mul_apply]

theorem local_pair_matrix_height_bound (a : ℕ) (c : Fin k) (h : rational_matrix_height_bound (F.residue_basis_lifts_of_injective_matrix a c) (4 ^ (2 * F.local_pair_relation))) :
    rational_matrix_height_bound (local_pair_matrix F a c) (4 ^ (2 * F.local_pair_relation)) := fun p transform_germ_unique => by
  simpa [local_pair_matrix] using h p.1 transform_germ_unique

theorem generated_sublattice_source : A.GeneratedSublattice F.S := by
  unfold S exists_common_integral_basis
  exact generated_sublattice_weighted_product_1 fun v => generated_sublattice_product fun i => (F.E.fin v).2 _

end PolynomialMatrixRelations

theorem residue_lift_matrix_height_bound {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : rational_matrix_height_bound (F.residue_basis_lifts_of_injective_matrix a c) (4 ^ (2 * F.local_pair_relation)) := by
  intro n transform_germ_unique
  have hn : (n : ℕ) / k < 2 * F.local_pair_relation :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := PolynomialMatrixRelations.abs_pair_coefficient_le F.local_pair_relation transform_germ_unique.1 ((n : ℕ) / k) transform_germ_unique.1.2 hn _ (hu (F.analytic_independence_of_injective_derivative c n) transform_germ_unique.2)
  exact h

theorem coordinate_pair_row_degree : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (F : IntegralNodeData A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.local_pair_relation)), d.deg ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.local_pair_relation)), tor d (F.coordinate_pair_subspace a c n) (F.local_pair_row a c n) ≤
        k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.local_pair_relation) : ℕ) * Real.log (2 * (k * (2 * F.local_pair_relation) : ℕ)) := by
  obtain ⟨C0, analytic_geometry⟩ := exists_lattice_weight_bound
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := PolynomialMatrixRelations.generated_sublattice_source F
  have hSn : ∀ n : ℕ, A.GeneratedSublattice (F.coordinate_pair_subspace a c n) := fun n => generated_sublattice_inf hS (generated_sublattice_comap _ generated_sublattice_bot_1)
  have hper : ∀ n : Fin (k * (2 * F.local_pair_relation)), tor d (F.coordinate_pair_subspace a c n) (F.local_pair_row a c n) =
      (d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c n) (PolynomialMatrixRelations.local_pair_matrix F a c) -
          d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) (PolynomialMatrixRelations.local_pair_matrix F a c)) +
        d.rational_matrix_weight_1 (block_subobject (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c)) n) (block_projection_matrix_1 (κ := Unit) n) +
        (d.deg (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) - d.deg (F.coordinate_pair_subspace a c n)) +
        d.deg ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.rational_matrix_weight_comp (hSn n) (block_projection_matrix_1 (κ := Unit) n) (PolynomialMatrixRelations.local_pair_matrix F a c)
    rw [PolynomialMatrixRelations.local_pair_matrix_entry, ← PolynomialMatrixRelations.local_pair_row_kernel, PolynomialMatrixRelations.map_local_pair_subspace] at hmul
    simp only [tor]
    rw [← PolynomialMatrixRelations.local_pair_row_kernel]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.local_pair_relation)), (d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c n) (PolynomialMatrixRelations.local_pair_matrix F a c) -
      d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) (PolynomialMatrixRelations.local_pair_matrix F a c)) =
      d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c 0) (PolynomialMatrixRelations.local_pair_matrix F a c) -
        d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))) (PolynomialMatrixRelations.local_pair_matrix F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c m) (PolynomialMatrixRelations.local_pair_matrix F a c) -
      d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c (m + 1)) (PolynomialMatrixRelations.local_pair_matrix F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c m) (PolynomialMatrixRelations.local_pair_matrix F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.local_pair_relation)), (d.deg (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) - d.deg (F.coordinate_pair_subspace a c n)) =
      d.deg (F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))) - d.deg (F.coordinate_pair_subspace a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.coordinate_pair_subspace a c (m + 1)) - d.deg (F.coordinate_pair_subspace a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.coordinate_pair_subspace a c m)) _)
  have spe_100 : ∑ n : Fin (k * (2 * F.local_pair_relation)), d.rational_matrix_weight_1 (block_subobject (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c)) n)
      (block_projection_matrix_1 (κ := Unit) n) = subspace_measure d (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c)) := rfl
  rw [e1, e2, spe_100, PolynomialMatrixRelations.coordinate_pair_subspace_zero]
  have h0 : d.rational_matrix_weight_1 (F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))) (PolynomialMatrixRelations.local_pair_matrix F a c) = 0 :=
    d.matrix_log_eq_zero_of_map_bot (hSn _) (PolynomialMatrixRelations.local_pair_matrix_kernel_eq_bot F a c)
  have hlast : d.deg (F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := PolynomialMatrixRelations.local_pair_matrix_height_bound F a c (residue_lift_matrix_height_bound F ha hu c)
  have hV := d.matrix_weight_le_rank_bound hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.local_pair_relation)) hnorm
  have hcard : Fintype.card (Fin (2 * F.local_pair_relation) × Fin k) + Fintype.card (Fin (k * (2 * F.local_pair_relation)) × Unit) =
      k * (2 * F.local_pair_relation) + k * (2 * F.local_pair_relation) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : Fin_101.eta_100 (M := A.M) (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c) :
      A.M.Sub (Fin (k * (2 * F.local_pair_relation)) × Unit)) ≤ ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) := by
    calc Fin_101.eta_100 (M := A.M) (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c) : A.M.Sub (Fin (k * (2 * F.local_pair_relation)) × Unit))
        ≤ Fin_101.eta_100 (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.local_pair_relation)) × Unit)) :=
          Fin_101.subspace_measure_strict_mono.monotone le_top
      _ = ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) := by
          rw [Fin_101.rank_top_eq_card, A.mass]
          simp
  have h_le_4077 : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.local_pair_relation)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.rational_matrix_weight_1 F.S (PolynomialMatrixRelations.local_pair_matrix F a c) ≤
      k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log 4 + 2 * scaled_observable_preserves_invariant_tensors (k * (2 * F.local_pair_relation) + k * (2 * F.local_pair_relation)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg h_le_4077
    have h2 : ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.local_pair_relation)) =
        k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := analytic_geometry A d Unit (k * (2 * F.local_pair_relation)) (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c)) (generated_sublattice_map_2 _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.local_pair_relation) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.one_le_pair_relation; omega)
  have log_size_le : (0 : ℝ) ≤ ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) := Nat.cast_nonneg _
  have nonvanishing_on_closed_ball_of_frequently := PolynomialMatrixRelations.clog_add_one_le_log_mul (k * (2 * F.local_pair_relation)) hN1
  have exists_homogeneous_specialization := PolynomialMatrixRelations.log_bound_of_le_sq (k * (2 * F.local_pair_relation)) hN1
  have h_lt_482 : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.local_pair_relation)) : ℕ) : ℝ) + 1 := by positivity
  have h_analytic_55 : subspace_measure d (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c)) ≤
      max C0 0 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ))) := by
    calc subspace_measure d (F.S.map (PolynomialMatrixRelations.local_pair_matrix F a c))
        ≤ C0 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.local_pair_relation)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.local_pair_relation)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) log_size_le) h_lt_482
      _ ≤ _ := mul_le_mul_of_nonneg_left nonvanishing_on_closed_ball_of_frequently (mul_nonneg (le_max_right _ _) log_size_le)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
