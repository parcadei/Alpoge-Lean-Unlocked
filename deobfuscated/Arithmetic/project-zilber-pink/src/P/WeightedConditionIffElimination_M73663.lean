module
public import P.ExistsFiniteFiberOffExceptionalSet_M79506
import P.MapSubSumZsmul_M48901
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform

theorem norm_sq_add_opposite {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (a b : ℝ≥0) : isi_100 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      isi_100 x ^ 2 + 2 * (a - b) * matrix_family_bilinear_form x n + (a - b) ^ 2 * isi_100 n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := norm_pairing_dist_of_sum_eq_zero h
  have hn' : HomogeneousEliminationData n n' n' := (elimination_data_of_sum_eq_zero (by rw [binary_sum_comm]; exact h)).symm
  have e := HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h a) (hx.bilinear_rat_smul_left a) (hn'.bilinear_rat_smul_left a)
  have hxn : matrix_family_bilinear_form x n' = -matrix_family_bilinear_form x n := by unfold HomogeneousEliminationData at hx; linarith
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm n' n, h2, matrix_family_pairing_comm n' x, hxn] at e
  rw [norm_add_sq_1, norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → BoundedLieFiltration M} {n n' : BoundedLieFiltration M}

omit [Infinite K] in
theorem weighted_condition_iff_elimination (h : Mri_100.compatible_ring_filtrations n n') {x : BoundedLieFiltration M} : Mri_100.weighted_witt_matrix_condition n n' x ↔ HomogeneousEliminationData n n' x :=
  h.weighted_condition_iff_elimination
omit [Infinite K] in
theorem compatible_pair_symm (h : Mri_100.compatible_ring_filtrations n n') : Mri_100.compatible_ring_filtrations n' n := h.symm

theorem bilinear_form_finite_modification (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (s) :
    matrix_family_bilinear_form (finite_point_modification p N z s) n = ∑ v ∈ N, matrix_family_bilinear_form (z v) n := by
  have hp := h.weighted_condition_iff_elimination.1 (weighted_condition_finite_modification p N z s h hk)
  have h3 : ∑ v ∈ N, matrix_family_bilinear_form (z v) n + ∑ v ∈ N, matrix_family_bilinear_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v wed_100 => h.weighted_condition_iff_elimination.1 (hk v wed_100)
  unfold HomogeneousEliminationData at hp; linarith [sum_pairing_le_modified_pairing p N z s n, sum_pairing_le_modified_pairing p N z s n']

theorem finite_modification_square_expansion (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    isi_100 (finite_point_modification p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = isi_100 (finite_point_modification p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, matrix_family_bilinear_form (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * isi_100 n ^ 2 := by
  have hk' : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n' n (z v ⊞₂ a v • n) := fun v wed_100 =>
    (h.weighted_matrix_condition_add_2 (hk v wed_100) (h.weighted_matrix_condition_smul_2 h.weighted_matrix_condition_self (a v))).symm
  rw [finite_modification_add_smul p N _ s h.symm hk' b, finite_modification_add_smul p N z s h hk a,
    norm_sq_add_opposite h (h.weighted_condition_iff_elimination.1 (weighted_condition_finite_modification p N z s h hk)), bilinear_form_finite_modification h hk]

section h_arg_7943
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_indicator_singleton_eq_one (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_except_fiber_add (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v wed_100 =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase wed_100]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem modification_norm_le_sum (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    isi_100 (finite_point_modification p N z s) ≤ ∑ v ∈ N.erase a, isi_100 (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v wed_100 =>
    (h.weighted_matrix_condition_add_2 (hk v wed_100) (h.weighted_matrix_condition_smul_2 h.weighted_matrix_condition_self _)).symm
  have e := finite_modification_add_smul p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [sum_except_fiber_add ha c] using hc)
  rw [finite_modification_add_smul p N z s h hk, sum_indicator_singleton_eq_one ha, hw, one_smul, one_smul,
    h.double_translate_eq_self (weighted_condition_finite_modification p N z s h hk)] at e
  rw [← e]; refine (finite_modification_le_sum p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', box_zero_eq_top, one_smul, h0, prime_local_map_zero, zero_add]
  exact Finset.sum_congr rfl fun v wed_100 => by simp [Finset.ne_of_mem_erase wed_100, box_zero_eq_top]

theorem modification_norm_sq_equidistant {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, isi_100 (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → matrix_family_bilinear_form (z v) (z v') = t) (s) :
    isi_100 (finite_point_modification p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := Fin_101.exists_compatible_measure_subspaces M (z a)
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have h_loc_4405 : (q : ℝ) * c = 1 := by simp [c, tan_101.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, isi_100 (d.adjoint_sub_eq_smul_imaginary_unit (z v) ⊞₂ c • d.adjoint_sub_eq_smul_imaginary_unit (z a)) ^ 2 = X := fun v wed_100 => by
    obtain ⟨hva, wed_100⟩ := Finset.mem_erase.1 wed_100
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, d.integral_test_invariant_2, d.integral_test_invariant_2, g.independent_sum_matrix_estimate, mul_pow, hm a ha,
      hm v wed_100, ht v wed_100 a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (finite_modification_integrality p N z s d s).trans (modification_norm_le_sum (z := fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) g.adj_100
    (fun v _ => g.the_104 _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using h_loc_4405) s)
  rw [Finset.sum_congr rfl fun v wed_100 =>
    show isi_100 _ = √X by rw [← hsq v wed_100, Real.sqrt_sq (matrix_norm_nonneg _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc isi_100 (finite_point_modification p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * h_loc_4405

theorem modification_norm_sq_orthogonal (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v))
    (h0 : ∀ v ∈ N, matrix_family_bilinear_form (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    isi_100 (finite_point_modification p N y s) ^ 2 = isi_100 (finite_point_modification p N z s) ^ 2 + (N.card - 2) ^ 2 * isi_100 n ^ 2 := by
  have e := finite_modification_square_expansion (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [sum_indicator_singleton_eq_one ha, sum_except_fiber_add ha, Finset.sum_eq_zero h0] at e
  rw [finite_point_modification_congr p N y _ s fun v wed_100 => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, box_zero_eq_top]
  · simp [hy v wed_100 hva, hva, box_zero_eq_top]

end h_arg_7943
omit [Infinite K] in
theorem exists_compatible_measure_extension (hM : M.paired_integrals_eq_diagonal = 1) {b b' : BoundedLieFiltration M} (h : Mri_100.compatible_ring_filtrations b b') :
    ∃ (M' : Fin_101.{0} K) (φ : M.toint_102.Hom M'.toint_102)
      (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A)
      (c : Fin_101.MeasurePreservingSubmoduleMap M M'), Fin_101.CompatibleMeasureSubspaces c b (Fin_101.map_mem_cone_of_maps_generators φ hφ b') ∧
        ∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = Fin_101.map_mem_cone_of_maps_generators φ hφ x := by
  let a : AdmissibleSubobjectAction Unit M :=
    { hom := fun _ => int_102.Hom.analytic_at_matrix_of _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      eta_100 := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := exists_equivariant_scale_extension (⟨M, a, hM⟩ : ProbabilityAction K Unit).exp_bound_of_based_comparison b b' h
    (fun _ => AdmissibleSubobjectAction.unit_action_apply _) fun _ => AdmissibleSubobjectAction.unit_action_apply _
  exact ⟨_, E.i.hom, E.i.eta_100 Unit, c.toMeasurePreservingSubmoduleMap, hg, hk⟩

theorem modification_norm_sq_orthogonal_family (hM : M.paired_integrals_eq_diagonal = 1) {m : ℝ} (hy : FiniteFiltrationConfiguration N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, matrix_family_bilinear_form (z v) (y v') = 0) (s) :
    isi_100 (finite_point_modification p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      isi_100 (finite_point_modification p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := exists_compatible_measure_extension hM (hy.adj_100 a ha b hb hab)
  have to_homogeneous_elimination_data : ∀ x, matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (c.adjoint_sub_eq_smul_imaginary_unit (y a)) + matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit x) (Fin_101.map_mem_cone_of_maps_generators φ hφ (y b)) = 0 := fun x =>
    hg.adj_100.weighted_condition_iff_elimination.1 (hg.the_104 x)
  have h_loc_8439 : ∀ v ∈ N, matrix_family_bilinear_form (c.adjoint_sub_eq_smul_imaginary_unit (z v)) (c.adjoint_sub_eq_smul_imaginary_unit (y a)) = 0 := fun v wed_100 => by
    rw [hg.independent_sum_matrix_estimate, h0 v wed_100 a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.adjoint_sub_eq_smul_imaginary_unit (y v) = Fin_101.map_mem_cone_of_maps_generators φ hφ (y b) := fun v wed_100 hva => by
    have e1 := hg.independent_sum_matrix_estimate (y v)
    rw [matrix_family_pairing_comm (y v), (norm_pairing_dist_of_sum_eq_zero (hy.adj_100 a ha v wed_100 (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := to_homogeneous_elimination_data (y v)
    have spe_100 : isi_100 (Fin_101.map_mem_cone_of_maps_generators φ hφ (y b)) = m := by rw [(norm_pairing_dist_of_sum_eq_zero hg.adj_100).1, c.integral_test_invariant_2, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [dist_sq_eq_symm_integral, c.integral_test_invariant_2, hy.norm v wed_100, spe_100]; linarith
  have e := modification_norm_sq_orthogonal (p := p) (z := fun v => c.adjoint_sub_eq_smul_imaginary_unit (z v))
    (y := fun v => c.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ y v)) hg.adj_100 (fun v _ => hg.the_104 _) h_loc_8439 ha
    (c.shadow_map_add_pair (hg.independent_sum_matrix_estimate (z a))) (fun v wed_100 hva => by
      rw [c.shadow_map_add_pair, hyv v wed_100 hva]; rw [hyv v wed_100 hva, h0 v wed_100 v wed_100]
      linarith [to_homogeneous_elimination_data (z v), h_loc_8439 v wed_100]) s
  rw [finite_point_modification_congr p N _ (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) s fun v wed_100 => hc _
      ((hy.adj_100 a ha b hb hab).weighted_condition_iff_elimination.2 (by simp [HomogeneousEliminationData, h0 v wed_100 a ha, h0 v wed_100 b hb])),
    measure_hom_of_singleton_bounds, map_preserves_integral_test, c.integral_test_invariant_2, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (matrix_norm_nonneg _) (finite_modification_integrality p N _ s c s) 2).trans e.le

end Ari_102.PrimeLocalAnalysis
