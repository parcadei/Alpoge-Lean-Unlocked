module
public import P.ResiduePair_M46644

public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma torsion_matrix_diag_neg (blo_104 : zmod_two_by_two_matrix_condition J) : J 1 1 = -J 0 0 := by
  have h := blo_104.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma upper_right_ne_zero (blo_104 : zmod_two_by_two_matrix_condition J) : J 0 1 ≠ 0 := by
  intro h
  apply blo_104.2 (J 0 0)
  rw [det_fin_two, h, torsion_matrix_diag_neg blo_104]
  ring

private lemma torsion_matrix_lower_left_ne_zero (blo_104 : zmod_two_by_two_matrix_condition J) : J 1 0 ≠ 0 := by
  intro h
  apply blo_104.2 (J 0 0)
  rw [det_fin_two, h, torsion_matrix_diag_neg blo_104]
  ring

private lemma smul_one_add_smul_apply (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma commute_of_mem_matrix_set {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrix_orbit J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma commute_of_mem_cutoffs {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrix_orbit J)
    (hh : h ∈ matrix_orbit J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((commute_of_mem_matrix_set hh).smul_left t)

private lemma derivation_complement_of_bracket (blo_104 : zmod_two_by_two_matrix_condition J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have h_loc_5274 := torsion_matrix_diag_neg blo_104
  rw [det_fin_two]
  simp only [smul_one_add_smul_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h_loc_5274]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro dif_105
    apply blo_104.2 (s / t)
    rw [det_fin_two, h_loc_5274]
    field_simp
    linear_combination dif_105

private lemma gram_form_ne_zero_of_algebraic_independent (blo_104 : zmod_two_by_two_matrix_condition J) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply wed_100
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (upper_right_ne_zero blo_104))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply blo_104.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, torsion_matrix_diag_neg blo_104]
    field_simp
    linear_combination J 0 1 * hD

private lemma exists_matrix_mapping_to_residue_pair (blo_104 : zmod_two_by_two_matrix_condition J) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    ∃ k ∈ matrix_orbit J, v ᵥ* k = residue_pair p := by
  obtain ⟨D, h_loc_18705⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := h_loc_18705 ▸ gram_form_ne_zero_of_algebraic_independent blo_104 wed_100
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [residue_pair, vecMul, dotProduct, Fin.sum_univ_two, torsion_matrix_diag_neg blo_104] <;>
    field_simp <;> rw [h_loc_18705] <;> ring

private lemma is_unit_of_maps_to_residue_pair (blo_104 : zmod_two_by_two_matrix_condition J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ matrix_orbit J) (h_loc_4643 : v ᵥ* k = residue_pair p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine derivation_complement_of_bracket blo_104 fun h => ?_
  rw [h, vecMul_zero] at h_loc_4643
  have h0 := congrFun h_loc_4643 0
  simp [residue_pair] at h0

private noncomputable def marked_fiber_weight (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma residue_pair_mul_marked_weight (blo_104 : zmod_two_by_two_matrix_condition J) : residue_pair p ᵥ* marked_fiber_weight J = Pi.single 1 1 := by
  have h := upper_right_ne_zero blo_104
  ext i
  fin_cases i <;> simp [residue_pair, marked_fiber_weight, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma weight_commute_of_mem_matrix_set {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrix_orbit J) :
    Commute (marked_fiber_weight J) g :=
  ((commute_of_mem_matrix_set hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def matrix_residue_vector (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* marked_fiber_weight J

private lemma matrix_mul_row_eq_sum (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma matrix_add_row (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma matrix_projection_zero_on_subspace (blo_104 : zmod_two_by_two_matrix_condition J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrix_orbit J) :
    matrix_residue_vector J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = residue_pair p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [matrix_residue_vector, sub_eq_zero, h1, h0, ← residue_pair_mul_marked_weight blo_104, vecMul_vecMul, vecMul_vecMul,
    (weight_commute_of_mem_matrix_set ha).eq]

private lemma matrix_projection_add_subspace (blo_104 : zmod_two_by_two_matrix_condition J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrix_orbit J) : matrix_residue_vector J (m + a) = matrix_residue_vector J m := by
  have h := matrix_projection_zero_on_subspace blo_104 ha
  rw [matrix_residue_vector, sub_eq_zero] at h
  rw [matrix_residue_vector, matrix_residue_vector, matrix_add_row, matrix_add_row, add_vecMul, h]
  abel

private lemma matrix_projection_mul_right (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ matrix_orbit J) : matrix_residue_vector J (m * g) = matrix_residue_vector J m ᵥ* g := by
  rw [matrix_residue_vector, matrix_residue_vector, matrix_mul_row_eq_sum, matrix_mul_row_eq_sum, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (weight_commute_of_mem_matrix_set hg).eq]

private lemma matrix_subspace_card_eq_prime_sq (blo_104 : zmod_two_by_two_matrix_condition J) : (matrix_orbit J).ncard = p ^ 2 := by
  have h_loc_4613 : matrix_orbit J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have hlo_156 := congrFun (congrFun h 1) 0
    have h_loc_19828 := congrFun (congrFun h 0) 0
    simp only [smul_one_add_smul_apply, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hlo_156 h_loc_19828
    have ht : t = t' := by
      have h := torsion_matrix_lower_left_ne_zero blo_104
      simpa [h] using hlo_156
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination h_loc_19828
  rw [h_loc_4613, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma image_singleton_erase_zero {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def matrix_of_residue_vector (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma symplectic_vector_left_inverse (w : Fin 2 → ZMod p) : matrix_residue_vector J (matrix_of_residue_vector w) = w := by
  change w - 0 ᵥ* marked_fiber_weight J = w
  rw [zero_vecMul, sub_zero]

theorem prime_matrix_property_3 : prime_linear_independence_condition_2 := by
  intro p _ J _ blo_104
  choose k h_loc_23798 hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => exists_matrix_mapping_to_residue_pair blo_104 v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => is_unit_of_maps_to_residue_pair blo_104 (h_loc_23798 v) (hk v)
  refine ⟨fun v m => ({matrix_residue_vector J m ᵥ* k v} : Finset _).erase 0, fun w => matrix_of_residue_vector w.1,
    matrix_subspace_card_eq_prime_sq blo_104, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [matrix_projection_add_subspace blo_104 m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [image_singleton_erase_zero (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), matrix_projection_mul_right m hg,
      vecMul_vecMul, vecMul_vecMul, (commute_of_mem_cutoffs hg (h_loc_23798 v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [symplectic_vector_left_inverse, symplectic_vector_left_inverse]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [symplectic_vector_left_inverse, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [residue_pair] using (congrFun h 0).symm

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
