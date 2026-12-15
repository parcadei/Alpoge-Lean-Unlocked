module
public import P.LocalComponentLifting_M17457

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cast_int_matrix_mul_3 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t := by
  ext i j
  simp [cast_int_matrix, Matrix.mul_apply]

theorem cast_int_matrix_one (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    cast_int_matrix R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [cast_int_matrix, Matrix.one_apply, hij]

theorem map_pow_le_pow_3 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [binary_map_apply_eq_sum, Finset.sum_apply]

theorem map_local_mean_square_le (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (mat_100 b n E S).map t ≤ mat_100 b n E (S.map (cast_int_matrix 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (cast_int_matrix 𝔽 t))).1.1
  refine (le_inf (int_102.Sub.map_monomial_1 t inf_le_left) (int_102.Sub.map_monomial_1 t inf_le_right)).trans
    (inf_le_inf (map_pow_le_pow_3 t n) ?_)
  rw [← Closed_1.map_end_pow_apply (-E) t hB, Closed_1.transform_le_transform_iff (-E) (T.matrix_mem_1 t _ hB) hB']
  exact b.map t S

theorem local_reduction_map [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (mat_100 b n E S).map t = mat_100 b n E (S.map (cast_int_matrix 𝔽 t)) := by
  classical
  have hst : cast_int_matrix 𝔽 s * cast_int_matrix 𝔽 t = 1 := by rw [← cast_int_matrix_mul_3, h, cast_int_matrix_one]
  have hlo_120 : (S.map (cast_int_matrix 𝔽 t)).map (cast_int_matrix 𝔽 s) = S := by
    rw [int_102.Sub.ring_map_comp_compatible, hst, int_102.Sub.map_one_1]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have h_le_2321 : S.map (cast_int_matrix 𝔽 t) ≤ (⊥ : M.Sub κ).exi_108 (cast_int_matrix 𝔽 (1 - t * s)) := by
    rw [← int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul_3, hz]
    simp [cast_int_matrix]
  have h_loc_16210 : b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix 𝔽 t)) ≤ (⊥ : T.Sub κ).exi_108 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (cast_int_matrix 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr h_le_2321, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (cast_int_matrix 𝔽 t))).1.1
  have hlo_148 : T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix 𝔽 t))) ≤ (⊥ : T.Sub κ).exi_108 (1 - t * s) := by
    have e := Closed_1.scale_inf_comap (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr h_loc_16210, Closed_1.transform_bot_1] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (map_local_mean_square_le b hE hn t S)
  have hY : mat_100 b n E (S.map (cast_int_matrix 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [int_102.Sub.le_iff_pointwise]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := int_102.Sub.le_iff_pointwise.mp (inf_le_right.trans hlo_148) hy
    rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val, Submodule.mem_bot, matrix_action_sub, one_matrix_action, matrix_mul_action_eq_comp_apply,
      sub_eq_zero] at h0
    exact int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, by simp, h0.symm⟩
  calc mat_100 b n E (S.map (cast_int_matrix 𝔽 t))
      = ((mat_100 b n E (S.map (cast_int_matrix 𝔽 t))).exi_108 t).map t := by
        rw [int_102.Sub.map_inf_preimage_eq, inf_eq_right.mpr hY]
    _ ≤ (mat_100 b n E S).map t := by
        apply int_102.Sub.map_monomial_1 t
        calc (mat_100 b n E (S.map (cast_int_matrix 𝔽 t))).exi_108 t
            = (((mat_100 b n E (S.map (cast_int_matrix 𝔽 t))).exi_108 t).map t).map s := by
              rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_one_1]
          _ ≤ (mat_100 b n E (S.map (cast_int_matrix 𝔽 t))).map s :=
              int_102.Sub.map_monomial_1 s (int_102.Sub.map_le_iff_le_comap_2.mpr le_rfl)
          _ ≤ mat_100 b n E ((S.map (cast_int_matrix 𝔽 t)).map (cast_int_matrix 𝔽 s)) := map_local_mean_square_le b hE hn s _
          _ = mat_100 b n E S := by rw [hlo_120]

theorem local_reduction_inf_kernel (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    mat_100 b n E S ⊓ (⊥ : T.Sub κ).exi_108 t = mat_100 b n E (S ⊓ (⊥ : M.Sub κ).exi_108 (cast_int_matrix 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold mat_100
  rw [b.comap, b.bot, Closed_1.scale_inf_comap (-E) t hB (T.bot_mem' κ), Closed_1.transform_bot_1, inf_assoc]

end com_125.Field.NumberFieldPrimeSets
