module

public import P.SublatticeShiftAndTailConditions_M25422
public import P.SquareCornerBounds_M24769
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : int_102.{u} R}

theorem coordinate_sup_eq (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (reindex_matrix R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => mem_reindex_comap_iff.2 (aeval_mem_submodule_pow.1 hx j))
    (inf_matrix_bounds_le _ _ (sum_transpose_reindex_mul_reindex R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (reindex_matrix R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [pow_unit_1] using map_pow_le_pow_1 (reindex_matrix R fun _ : Unit => j).transpose U

theorem sum_index_submodule_eq_sup [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.sum_index_submodule B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← map_sum_index_from_cols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one_1]

theorem block_specialization_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ is_unit_of_specialized_block_matrix v' fun i => U (.inr i) := by
  classical
  simp only [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem comparison_sup_specialization (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (is_unit_of_specialized_block_matrix v fun i => U i ⊔ V i) = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v V := by
  simp only [is_unit_of_specialized_block_matrix, homogeneous_gradient_estimate, Sub.subspace_correspondence_map_sup]
  exact Finset.sup_sup

theorem gradient_le_pow (v : ι → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ι := by
  have h := map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit_1] at h

omit [Fintype ι] in
theorem matrix_row_condition_iff_right_inverse [DecidableEq ι] {v : Matrix ι κ R} : matrix_row_condition v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem row_condition_from_cols_identity [DecidableEq ι] (t : Matrix ι κ R) : matrix_row_condition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrix_row_condition_iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : CommensurableSublatticeFamily.{u} R}

theorem rel_ne_top_of_generic_fiberwise (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.rel_triangle_1 _ _ _)

theorem rel_to_real_eq_sub (A B : N.L ι) : (N.rel A.1 B.1).toReal = Con_101.rel A B := by
  let O : N.L ι := ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf_right C.1, ← N.rel_inf_right A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf_right O.1 C.1, ← N.rel_inf_right O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _)] at h₁'
  rw [← N.rel_inf_right]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem relative_valuation_sum_formula (A B : N.L ι) : ENNReal.ofReal (Con_101.is_term_conditional_prod A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [Con_101.derivation_correction_formula, ← rel_to_real_eq_sub, ← rel_to_real_eq_sub, ← ENNReal.toReal_add (rel_ne_top_of_generic_fiberwise _ _) (rel_ne_top_of_generic_fiberwise _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨rel_ne_top_of_generic_fiberwise _ _, rel_ne_top_of_generic_fiberwise _ _⟩)]

theorem exists_ultralimit_functional (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := Con_101.exists_ultralimit_functional a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (relative_valuation_sum_formula (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [relative_valuation_sum_formula, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem derivative_power_expansion {a : ℕ → N.toint_102.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (rel_ne_top_of_generic_fiberwise ⟨_, ha 0⟩ c) (iSup_le fun n => N.rel_antitone_right_1 _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shift_zero_eq_value (A : N.L ι) : N.shift 0 ι A = A := ShiftedValuedLattice.shift_zero_eq_value A

def scaled_sublattice (N : CommensurableSublatticeFamily.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩

@[simp] theorem scaled_sublattice_val (φ : ℝ) : (scaled_sublattice N φ ι).1 = N.sublattice_at_level φ ι := rfl

theorem sublattice_at_level_mem (φ : ℝ) : N.sublattice_at_level φ ι ∈ N.L ι := (scaled_sublattice N φ ι).2

theorem level_zero_sublattice_eq_power : N.sublattice_at_level 0 ι = N.o.pow ι := by rw [CommensurableSublatticeFamily.sublattice_at_level, neg_zero, shift_zero_eq_value]

theorem shift_scaled_sublattice (s φ : ℝ) : N.shift s ι (scaled_sublattice N φ ι) = scaled_sublattice N (φ - s) ι := by
  rw [scaled_sublattice, scaled_sublattice, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem sublattice_at_level_antitone : Antitone fun φ => N.sublattice_at_level φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ from
    (N.shift_bounds (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem map_sublattice_le (t : Matrix κ ι R) (φ : ℝ) : (N.sublattice_at_level φ ι).map t ≤ N.sublattice_at_level φ κ := by
  have h := N.shift_map (-φ) t ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ ⟨_, N.mem_valuation_subring_of_is_integral_2 κ⟩
  simp only [sup_eq_right.2 (map_pow_le_pow_1 t N.o)] at h
  exact le_sup_left.trans h.ge

theorem sublattice_at_level_pow (φ : ℝ) : (N.sublattice_at_level φ Unit).pow ι = N.sublattice_at_level φ ι := by
  refine le_antisymm ?_ fun x hx => aeval_mem_submodule_pow.2 fun j => ?_
  · rw [coordinate_sup_eq]
    exact Finset.sup_le fun j _ => map_sublattice_le _ φ
  · exact mem_reindex_comap_iff.1 (map_le_iff_le_comap_2.1 (map_sublattice_le (reindex_matrix R fun _ : Unit => j) φ) hx)

theorem shift_join_scaled_sublattice (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ scaled_sublattice N φ ι)).1 = (N.shift s ι A).1 ⊔ N.sublattice_at_level (φ - s) ι := by
  rw [OrderIso.map_sup, shift_scaled_sublattice]
  rfl

end Ari_102.weighted_tuple_condition
