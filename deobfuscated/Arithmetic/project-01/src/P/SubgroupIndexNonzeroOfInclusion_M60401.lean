import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open scoped Classical

namespace integral_matrix_reduction_1

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem finite_place_matrix_entry_le_one {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem subgroup_index_nonzero_of_inclusion {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (eva_108 : ((arithmetic_vector_subgroup F n).addSubgroupOf G).index ≠ 0) :
    ((arithmetic_vector_subgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => eva_108 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem modular_scale_of_coordinate_units (h_mem_1815 : is_archimedean_place) (hfin : lattice_index_finite)
    (h_loc_6107 : exp_neg_le_subgroup_index_of_minor_bounds) (h_arg_5750 : lattice_index_product_bound) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : ModularScaleParameters M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ finite_place_lattice M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = finite_place_lattice M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = finite_place_constraint_set M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', eva_108⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (subgroup_index_nonzero_of_inclusion hle' eva_108)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ h_loc_14710
    obtain ⟨G₁, hG₁⟩ := (h_mem_1815 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_mem_1815 F ι n M Φ {w}).2
    have h₁ := ih (fun v wed_100 => ho v (Finset.mem_insert_of_mem wed_100)) G₁ hG₁
    have h₂ := h_loc_6107 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (finite_place_matrix_entry_le_one hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', eva_108⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG h_loc_14710
    have h₃ := h_arg_5750 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => finite_place_matrix_entry_le_one hunit v) hG₁ hG₂
      h_loc_14710 (subgroup_index_nonzero_of_inclusion hle' eva_108)
    have h₃' : (((arithmetic_vector_subgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((arithmetic_vector_subgroup F n).addSubgroupOf G₂).index ≤ ((arithmetic_vector_subgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end integral_matrix_reduction_1

open integral_matrix_reduction_1 in
theorem integral_matrix_reduction_holds : integral_matrix_reduction_1 := by
  intro hden h_mem_1815 hfin h_loc_6107 h_arg_5750 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_mem_1815 F ι n M Φ T
  obtain ⟨N, hN, h_loc_17631⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', eva_108⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_loc_3002, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_loc_17631 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_loc_3002, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := modular_scale_of_coordinate_units h_mem_1815 hfin h_loc_6107 h_arg_5750 hst hunit G hG o T ho G' hG'
    have hmono : (((arithmetic_vector_subgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((arithmetic_vector_subgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' eva_108
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end w_arith.FixedDegree_1
