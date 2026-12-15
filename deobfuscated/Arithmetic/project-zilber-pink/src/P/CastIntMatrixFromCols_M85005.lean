module

public import P.CompactChartDensityGluing_M69642
public import P.DisjointAverageNormDistBounds_M28661
public import P.ImageTopEqPower_M50779
public import P.LogQuadraticBound_M09312
public import P.LieRepresentationOfAdjointGeneration_M35296
public import P.PowUnit_M60539
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

theorem cast_int_matrix_from_cols (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    cast_int_matrix R (Matrix.fromCols a b) = Matrix.fromCols (cast_int_matrix R a) (cast_int_matrix R b) := by
  ext i j
  cases j <;> rfl

theorem left_projection_eq_reindex (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : left_projection_matrix ι κ = reindex_matrix ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [left_projection_matrix, reindex_matrix]

theorem left_projection_eq_from_cols (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    cast_int_matrix R (left_projection_matrix ι κ) = reindex_matrix R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [cast_int_matrix, left_projection_matrix, reindex_matrix]

theorem lattice_step_eq_prime_map {A : DenseRationalPlaceSystem} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (Closed_1.principal_part_basis_pow (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.exists_monic_annihilator_of_commute P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem relative_lattice_measure_ne_top (T : Closed_1) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (Closed_1.principal_part_basis_pow (T := T) (ι := ι)).1.rel_transform_eq (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.rel_monotone_left hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem map_measure_le_ratio_bound {A : DenseRationalPlaceSystem} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.exi_111 ((A.disjoint_average_norm_dist_bounds P S).map t) ≤ Fin_101.eta_100 (M := (A.res P).M) ((A.red P S).map (cast_int_matrix _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.sum_index_submodule ⊤ with hS₂
  have h_loc_3991 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (Closed_1.principal_part_basis_pow (T := T) (ι := κ)).1.1
  have h_loc_2541 : S₂.map (cast_int_matrix ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [int_102.Sub.le_iff_pointwise]
    intro z _
    rw [int_102.Sub.variable_pow_eq_sum_iff_map]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [int_102.Sub.mem_sum_index_submodule_iff]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [cast_int_matrix_from_cols, arithmetic_action_from_cols]
      funext k
      simp only [Pi.add_apply, binary_map_apply_eq_sum, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ h_loc_3991, _root_.one_smul]
      · intro b _ hb
        simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have h_loc_11445 : cast_int_matrix (prime_field_alg_closure P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have int_109 : (A.red P S₂).map (cast_int_matrix (prime_field_alg_closure P) u) = (A.red P S).map (cast_int_matrix (prime_field_alg_closure P) t) := by
    rw [hS₂, A.scalar_extension_subspace_comparison, DenseRationalPlaceSystem.red_top, hu, cast_int_matrix_from_cols, h_loc_11445, int_102.Sub.map_sum_index_from_cols,
      int_102.Sub.map_zero_matrix, sup_bot_eq]
  have h_loc_8560 : (A.disjoint_average_norm_dist_bounds P S₂).map u = (A.disjoint_average_norm_dist_bounds P S).map t ⊔ T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ) := by
    rw [hS₂, A.prime_comparison_eq, DenseRationalPlaceSystem.image_top_eq_power, hu, int_102.Sub.map_sum_index_from_cols, lattice_step_eq_prime_map]
  have key := (A.relation_bound_map_int_matrix P u S₂).2
  rw [h_loc_2541, DenseRationalPlaceSystem.red_top, DenseRationalPlaceSystem.image_top_eq_power, int_109, h_loc_8560] at key
  set Y := (A.disjoint_average_norm_dist_bounds P S).map t with h_loc_21456
  set Z := (A.red P S).map (cast_int_matrix (prime_field_alg_closure P) t) with h_arg_7554
  set h_loc_19508 := T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ) with h_arg_5047
  have hY : Y ≤ T.o.pow κ := valuation_descent.map_le_pow_of_le_pow t (A.prime_congruence_1 P S).1.2.1
  have hπ : h_loc_19508 ≤ T.o.pow κ := T.ackermann_iterate_bound 1 zero_le_one _ hmem
  have pol_110 : T.rel (T.o.pow κ) h_loc_19508 = T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) + T.rel Y h_loc_19508 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.rel_sup_right_1]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) h_loc_19508 ≠ ⊤ := relative_lattice_measure_ne_top T (le_refl (T.o.pow κ))
  have h_le_3987 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) h_loc_19508 := by
    have e1 : Fin_101.eta_100 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.exi_111 (T.o.pow κ) := by
      rw [← DenseRationalPlaceSystem.red_top P (A := A) (ι := κ), A.eventually_exists_bounded_ratio_multiplier_1, ← (A.prime_congruence_1 P ⊤).2, DenseRationalPlaceSystem.image_top_eq_power]
    have f1 := Fin_101.rel_ne_top_of_generic_fiberwise (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) ≠ ⊤ := ne_top_of_le_ne_top f2 (pol_110 ▸ le_self_add)
  have hle : T.rel Y h_loc_19508 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) + T.rel Y h_loc_19508 ≤ T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) + T.rel Y h_loc_19508 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← pol_110, ← h_le_3987, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ h_loc_19508) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) hle

theorem matrix_preimage_filtration_le {A : DenseRationalPlaceSystem} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow κ)).exi_108 t := by
  rw [lattice_step_eq_prime_map, lattice_step_eq_prime_map, ← int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.ring_map_comp_compatible]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (valuation_descent.map_le_pow_of_le_pow t le_rfl)

theorem rank_eq_map_add_kernel {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.PrincipalPartBasis X)
    (t : Matrix κ ι ℤ) (hπ : T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι) ≤ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ)).exi_108 t) :
    T.exi_111 X = T.exi_111 (X.map t) + T.exi_111 (X ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ)).exi_108 t) := by
  set h_loc_19156 := T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow ι) with h_loc_13310
  set h_loc_6377 := T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ) with h_lt_876
  set W := X ⊓ h_loc_6377.exi_108 t with hW
  have h1 : X ⊓ h_loc_19156 ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X h_loc_19156 = T.rel (X.map t) h_loc_6377 + T.rel W h_loc_19156 := by
    rw [← T.rel_inf_right X h_loc_19156, T.rel_add h1 h2, T.rel_inf_right X, T.rel_map_eq_rel_preimage]
    congr 1
    apply T.rel_eq_of_inf_eq
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X h_loc_19156 ≠ ⊤ := relative_lattice_measure_ne_top T hX.2.1
  have ha : T.rel (X.map t) h_loc_6377 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W h_loc_19156 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X h_loc_19156).toReal = (T.rel (X.map t) h_loc_6377).toReal + (T.rel W h_loc_19156).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem average_bound_inf_le {A : DenseRationalPlaceSystem} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.exi_111 (A.disjoint_average_norm_dist_bounds P S ⊓ ((A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic 1 ((A.pl P).T.o.pow κ)).exi_108 t) ≤
      Fin_101.eta_100 (M := (A.res P).M) (A.red P S ⊓ int_102.Sub.exi_108 (cast_int_matrix (prime_field_alg_closure P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.sum_index_submodule ⊤ ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ u') ⊥ with hK
  have hA := map_measure_le_ratio_bound P (left_projection_matrix ι κ) K
  have h_loc_13123 : A.disjoint_average_norm_dist_bounds P K = (A.disjoint_average_norm_dist_bounds P S).sum_index_submodule (T.o.pow κ) ⊓ int_102.Sub.exi_108 u' ⊥ := by
    rw [hK, show S.sum_index_submodule ⊤ ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ u') ⊥ = DenseRationalPlaceSystem.local_bound_matrix_image u' (S.sum_index_submodule ⊤) from rfl,
      DenseRationalPlaceSystem.map_inf_int_matrix_ker P u' _, A.prime_comparison_eq, DenseRationalPlaceSystem.image_top_eq_power]
  have h1 : A.disjoint_average_norm_dist_bounds P S ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ)).exi_108 t ≤ (A.disjoint_average_norm_dist_bounds P K).map (left_projection_matrix ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [h_loc_13123, int_102.Sub.le_iff_pointwise]
    intro x hx
    have h_loc_23044 : x ∈ (A.disjoint_average_norm_dist_bounds P S).1 := int_102.Sub.le_iff_pointwise.1 inf_le_left hx
    have hxt : x ∈ ((T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ)).exi_108 t).1 := int_102.Sub.le_iff_pointwise.1 inf_le_right hx
    rw [int_102.Sub.mem_matrix_preimage_iff, lattice_step_eq_prime_map, int_102.Sub.variable_pow_eq_sum_iff_map] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [int_102.Sub.variable_pow_eq_sum_iff_map]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.disjoint_average_norm_dist_bounds P S).sum_index_submodule (T.o.pow κ)).1 := by
        rw [int_102.Sub.mem_sum_index_submodule_iff]
        exact ⟨h_loc_23044, hy⟩
      have par_101 : Sum.elim x y ∈ (int_102.Sub.exi_108 u' (⊥ : T.Sub κ)).1 := by
        rw [int_102.Sub.mem_matrix_preimage_iff, arithmetic_action_from_cols]
        show arithmeticAction_1 T.W t x + arithmeticAction_1 T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [arithmetic_action_neg_1, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [int_102.Sub.inf_val]
      exact ⟨hm1, par_101⟩
    · rw [left_projection_eq_reindex, reindex_matrix_action]
      rfl
  have h2 : (A.red P K).map (cast_int_matrix (prime_field_alg_closure P) (left_projection_matrix ι κ)) ≤
      A.red P S ⊓ int_102.Sub.exi_108 (cast_int_matrix (prime_field_alg_closure P) t) ⊥ := by
    have hK' := DenseRationalPlaceSystem.bound_after_specialization P u' (S.sum_index_submodule ⊤) ⊥
    rw [A.scalar_extension_subspace_comparison, DenseRationalPlaceSystem.red_top, DenseRationalPlaceSystem.reduction_bot_1] at hK'
    refine (int_102.Sub.map_monomial_1 _ hK').trans ?_
    rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.variable_pow_eq_sum_iff_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have coordinate_height_bound_one : z ∈ ((A.red P S).sum_index_submodule ⊤).1 := int_102.Sub.le_iff_pointwise.1 inf_le_left hz
    have hz2 : z ∈ (int_102.Sub.exi_108 (cast_int_matrix (prime_field_alg_closure P) u') ⊥).1 := int_102.Sub.le_iff_pointwise.1 inf_le_right hz
    rw [int_102.Sub.inf_val]
    rw [int_102.Sub.mem_sum_index_submodule_iff] at coordinate_height_bound_one
    rw [int_102.Sub.mem_matrix_preimage_iff, cast_int_matrix_from_cols, arithmetic_action_from_cols] at hz2
    have hpr : arithmeticAction_1 (A.res P).M.W (cast_int_matrix (prime_field_alg_closure P) (left_projection_matrix ι κ)) z = fun i => z (.inl i) := by
      rw [left_projection_eq_from_cols, reindex_matrix_action]
    rw [hpr]
    have h0 : cast_int_matrix (prime_field_alg_closure P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [cast_int_matrix, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, zero_matrix_action, add_zero] at hz2
    have par_101 : (fun i => z (.inl i)) ∈ (int_102.Sub.exi_108 (cast_int_matrix (prime_field_alg_closure P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [int_102.Sub.mem_matrix_preimage_iff]
      exact hz2
    exact ⟨coordinate_height_bound_one.1, par_101⟩
  have hW : T.exi_111 (A.disjoint_average_norm_dist_bounds P S ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic 1 (T.o.pow κ)).exi_108 t) ≤ T.exi_111 ((A.disjoint_average_norm_dist_bounds P K).map (left_projection_matrix ι κ)) :=
    ENNReal.toReal_mono (relative_lattice_measure_ne_top T (valuation_descent.map_le_pow_of_le_pow _ (A.prime_congruence_1 P K).1.2.1))
      (T.rel_monotone_left h1 _)
  exact hW.trans (hA.trans ((Fin_101.subspace_measure_strict_mono (M := (A.res P).M)).monotone h2))

theorem submodule_measure_matrix_bound {A : DenseRationalPlaceSystem} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    Fin_101.eta_100 (M := (A.res P).M) ((A.red P S).map (cast_int_matrix _ t)) = (A.pl P).T.exi_111 ((A.disjoint_average_norm_dist_bounds P S).map t) := by
  apply le_antisymm
  · have hsplit := Fin_101.weight_eq_map_add_inf_ker (M := (A.res P).M) (cast_int_matrix (prime_field_alg_closure P) t) (A.red P S)
    have hrk := rank_eq_map_add_kernel (A.prime_congruence_1 P S).1 t (matrix_preimage_filtration_le P t)
    have hk := average_bound_inf_le P t S
    have hlg : Fin_101.eta_100 (M := (A.res P).M) (A.red P S) = (A.pl P).T.exi_111 (A.disjoint_average_norm_dist_bounds P S) := by
      rw [A.eventually_exists_bounded_ratio_multiplier_1, (A.prime_congruence_1 P S).2]
    linarith
  · exact map_measure_le_ratio_bound P t S

end com_125
