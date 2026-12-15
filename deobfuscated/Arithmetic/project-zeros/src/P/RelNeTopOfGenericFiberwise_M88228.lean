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
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [pow_unit_1] using map_pow_le_pow_1 (reindex_matrix R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.exi_108 (reindex_matrix R fun _ : Unit => j) :=
    fun x hx => mem_finset_inf_iff.2 fun j _ => mem_reindex_comap_iff.2 (aeval_mem_submodule_pow.1 hx j)
  exact h.trans (inf_matrix_bounds_le _ _ (sum_transpose_reindex_mul_reindex R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (reindex_matrix R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem sum_index_submodule_eq_sup [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.sum_index_submodule B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← map_sum_index_from_cols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one_1]

theorem block_specialization_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v v') U = is_unit_of_specialized_block_matrix v (fun i => U (.inl i)) ⊔ is_unit_of_specialized_block_matrix v' fun i => U (.inr i) := by
  delta Sub.is_unit_of_specialized_block_matrix
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem comparison_sup_specialization (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (is_unit_of_specialized_block_matrix v fun i => U i ⊔ V i) = is_unit_of_specialized_block_matrix v U ⊔ is_unit_of_specialized_block_matrix v V := by
  delta Sub.is_unit_of_specialized_block_matrix
  simp only [homogeneous_gradient_estimate, Sub.subspace_correspondence_map_sup]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem gradient_le_pow (v : ι → R) (U : M.Sub Unit) : U.homogeneous_gradient_estimate v ≤ U.pow ι := by
  have h := map_pow_le_pow_1 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit_1] at h

omit [Fintype ι] in
theorem matrix_row_condition_iff_right_inverse [DecidableEq ι] {v : Matrix ι κ R} : matrix_row_condition v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem row_condition_from_cols_identity [DecidableEq ι] (t : Matrix ι κ R) : matrix_row_condition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  matrix_row_condition_iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : CommensurableSublatticeFamily.{u} R}

theorem rel_ne_top_of_generic_fiberwise (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise A B

private theorem relative_valuation_nonneg (A B : N.L ι) : 0 ≤ Con_101.rel A B :=
  sub_nonneg.2 (Con_101.strict.monotone inf_le_left)

theorem rel_to_real_eq_sub (A B : N.L ι) : (N.rel A.1 B.1).toReal = Con_101.rel A B := by
  rw [CommensurableSublatticeFamily.rel_eq_of_real, ENNReal.toReal_ofReal (relative_valuation_nonneg A B)]

theorem relative_valuation_sum_formula (A B : N.L ι) : ENNReal.ofReal (Con_101.is_term_conditional_prod A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [CommensurableSublatticeFamily.rel_eq_of_real, CommensurableSublatticeFamily.rel_eq_of_real, ← ENNReal.ofReal_add (relative_valuation_nonneg A B) (relative_valuation_nonneg B A)]
  congr 1
  have := Con_101.sym_101 A B
  simp only [Con_101.is_term_conditional_prod, Con_101.rel, inf_comm B A]
  linarith

theorem exists_ultralimit_functional (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.exists_ultralimit_functional (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem derivative_power_expansion {a : ℕ → N.toint_102.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.rel_antitone_right_1 _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem shift_zero_eq_value (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def scaled_sublattice (N : CommensurableSublatticeFamily.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩

@[simp] theorem scaled_sublattice_val (φ : ℝ) : (scaled_sublattice N φ ι).1 = N.sublattice_at_level φ ι := rfl

theorem sublattice_at_level_mem (φ : ℝ) : N.sublattice_at_level φ ι ∈ N.L ι := (scaled_sublattice N φ ι).2

theorem level_zero_sublattice_eq_power : N.sublattice_at_level 0 ι = N.o.pow ι := by
  delta CommensurableSublatticeFamily.sublattice_at_level
  rw [neg_zero, shift_zero_eq_value]

theorem shift_scaled_sublattice (s φ : ℝ) : N.shift s ι (scaled_sublattice N φ ι) = scaled_sublattice N (φ - s) ι := by
  rw [scaled_sublattice, scaled_sublattice, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem sublattice_at_level_antitone : Antitone fun φ => N.sublattice_at_level φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.shift_bounds _ ι (sub_nonneg.2 h)).1

theorem map_sublattice_le (t : Matrix κ ι R) (φ : ℝ) : (N.sublattice_at_level φ ι).map t ≤ N.sublattice_at_level φ κ := by
  have h := N.shift_map (-φ) t ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ ⟨_, N.mem_valuation_subring_of_is_integral_2 κ⟩
  simp only [sup_eq_right.2 (map_pow_le_pow_1 t N.o)] at h
  delta CommensurableSublatticeFamily.sublattice_at_level
  rw [h]
  exact le_sup_left

theorem sublattice_at_level_pow (φ : ℝ) : (N.sublattice_at_level φ Unit).pow ι = N.sublattice_at_level φ ι := by
  refine le_antisymm ?_ fun x hx => aeval_mem_submodule_pow.2 fun j => ?_
  · rw [coordinate_sup_eq]
    exact Finset.sup_le fun j _ => map_sublattice_le _ φ
  · have := map_sublattice_le (reindex_matrix R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [reindex_matrix_action] at this

theorem shift_join_scaled_sublattice (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ scaled_sublattice N φ ι)).1 = (N.shift s ι A).1 ⊔ N.sublattice_at_level (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shift_scaled_sublattice, scaled_sublattice_val]

end Ari_102.weighted_tuple_condition
