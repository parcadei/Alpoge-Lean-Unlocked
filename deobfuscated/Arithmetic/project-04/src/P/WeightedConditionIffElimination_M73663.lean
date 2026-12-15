module

public import P.ExistsFiniteFiberOffExceptionalSet_M79506
import P.MapSubSumZsmul_M48901

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform

theorem norm_sq_add_opposite {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : HomogeneousEliminationData n n' x) (a b : ℝ≥0) :
    isi_100 (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = isi_100 x ^ 2 + 2 * (a - b) * matrix_family_bilinear_form x n + (a - b) ^ 2 * isi_100 n ^ 2 := by
  have hn : HomogeneousEliminationData n n' (a • n) := (elimination_data_of_sum_eq_zero h).smul a
  have h₁ : matrix_family_bilinear_form (x ⊞₂ a • n) n + matrix_family_bilinear_form (x ⊞₂ a • n) n' = 0 := HomogeneousEliminationData.box h hx hn
  have h₂ := HomogeneousEliminationData.pairing_add_of_complementary h hx hn
  rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm, matrix_family_pairing_comm n x] at h₂
  rw [norm_add_sq_1, norm_add_sq_1, gauss_valuation_smul, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, (norm_pairing_dist_of_sum_eq_zero h).1,
    show matrix_family_bilinear_form (x ⊞₂ a • n) n' = -(matrix_family_bilinear_form x n + a * isi_100 n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → BoundedLieFiltration M} {n n' : BoundedLieFiltration M}

omit [Infinite K] in
theorem weighted_condition_iff_elimination (h : Mri_100.compatible_ring_filtrations n n') {x : BoundedLieFiltration M} : Mri_100.weighted_witt_matrix_condition n n' x ↔ HomogeneousEliminationData n n' x := h.filtration_split_iff x
omit [Infinite K] in
theorem compatible_pair_symm (h : Mri_100.compatible_ring_filtrations n n') : Mri_100.compatible_ring_filtrations n' n := (binary_sum_comm _ _).trans h

theorem bilinear_form_finite_modification (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (s) :
    matrix_family_bilinear_form (finite_point_modification p N z s) n = ∑ v ∈ N, matrix_family_bilinear_form (z v) n := by
  have h₁ := sum_pairing_le_modified_pairing p N z s n
  have h₂ := sum_pairing_le_modified_pairing p N z s n'
  have h₃ := h.bilinear_le_adjoint_transform (finite_point_modification p N z s)
  have h₄ : ∑ v ∈ N, matrix_family_bilinear_form (z v) n + ∑ v ∈ N, matrix_family_bilinear_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v wed_100 => (h.filtration_split_iff _).1 (hk v wed_100)
  linarith

theorem finite_modification_square_expansion (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    isi_100 (finite_point_modification p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = isi_100 (finite_point_modification p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, matrix_family_bilinear_form (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * isi_100 n ^ 2 := by
  have hk' : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n' n (z v ⊞₂ a v • n) := fun v wed_100 => (weighted_condition_iff_elimination (compatible_pair_symm h)).2
    (HomogeneousEliminationData.box h ((weighted_condition_iff_elimination h).1 (hk v wed_100)) ((elimination_data_of_sum_eq_zero h).smul _)).symm
  rw [finite_modification_add_smul p N _ s (compatible_pair_symm h) hk' b, finite_modification_add_smul p N z s h hk a,
    norm_sq_add_opposite h ((weighted_condition_iff_elimination h).1 (weighted_condition_finite_modification p N z s h hk)), bilinear_form_finite_modification h hk]

section h_arg_7943
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_indicator_singleton_eq_one (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_except_fiber_add (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v wed_100 => ite_eq_right (Finset.ne_of_mem_erase wed_100), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem modification_norm_le_sum (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    isi_100 (finite_point_modification p N z s) ≤ ∑ v ∈ N.erase a, isi_100 (z v ⊞₂ c • n) := by
  set u : OnePoint K → BoundedLieFiltration M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (u v) := fun v wed_100 => (weighted_condition_iff_elimination h).2 <| by
    simp only [hu]
    split_ifs
    exacts [vanishes_iff_of_homogeneous_elimination _ _, HomogeneousEliminationData.box h ((weighted_condition_iff_elimination h).1 (hk v wed_100)) ((elimination_data_of_sum_eq_zero h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v wed_100
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (HomogeneousEliminationData.presentation_support_restriction (compatible_pair_smul_1 h c) (x := z v) (((weighted_condition_iff_elimination h).1 (hk v wed_100)).bilinear_rat_smul_left c)).symm
  have h₁ := finite_modification_square_expansion (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← finite_point_modification_congr p N z _ s e, sum_indicator_singleton_eq_one ha, sum_except_fiber_add ha, hc] at h₁
  have h₂ : isi_100 (finite_point_modification p N z s) = isi_100 (finite_point_modification p N u s) :=
    (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by simpa using h₁)
  refine h₂.trans_le ((finite_modification_le_sum p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, prime_local_map_zero, zero_add]
  exact Finset.sum_congr rfl fun v wed_100 => congrArg isi_100 (ite_eq_right (Finset.ne_of_mem_erase wed_100))

theorem modification_norm_sq_equidistant {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, isi_100 (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → matrix_family_bilinear_form (z v) (z v') = t) (s) :
    isi_100 (finite_point_modification p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := Fin_101.exists_compatible_measure_subspaces M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := modification_norm_le_sum (p := p) (z := fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) hd.adj_100 (fun v _ => hd.the_104 _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have theta_addition_condition_of_plane_curve : ∀ v ∈ N.erase a, isi_100 (d.adjoint_sub_eq_smul_imaginary_unit (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.adjoint_sub_eq_smul_imaginary_unit (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v wed_100
    have h_le_8635 := Finset.mem_of_mem_erase wed_100
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hd.independent_sum_matrix_estimate, norm_map_1, norm_map_1, mul_pow, hm v h_le_8635, hm a ha,
      ht v h_le_8635 a ha (Finset.ne_of_mem_erase wed_100)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have rea_104 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (theta_addition_condition_of_plane_curve b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v wed_100 => by rw [hr, ← theta_addition_condition_of_plane_curve v wed_100, Real.sqrt_sq (matrix_norm_nonneg _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc isi_100 (finite_point_modification p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (matrix_norm_nonneg _) ((finite_modification_integrality p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, rea_104]; field_simp

theorem modification_norm_sq_orthogonal (h : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (h0 : ∀ v ∈ N, matrix_family_bilinear_form (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    isi_100 (finite_point_modification p N y s) ^ 2 = isi_100 (finite_point_modification p N z s) ^ 2 + (N.card - 2) ^ 2 * isi_100 n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v wed_100
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v wed_100 hva]
  rw [finite_point_modification_congr p N y _ s e, finite_modification_square_expansion h hk, sum_indicator_singleton_eq_one ha, sum_except_fiber_add ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end h_arg_7943

omit [Infinite K] in
theorem exists_compatible_measure_extension (hM : M.paired_integrals_eq_diagonal = 1) {b b' : BoundedLieFiltration M} (h : Mri_100.compatible_ring_filtrations b b') :
    ∃ (M' : Fin_101.{0} K) (φ : M.toint_102.Hom M'.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A)
      (c : Fin_101.MeasurePreservingSubmoduleMap M M'), Fin_101.CompatibleMeasureSubspaces c b (Fin_101.map_mem_cone_of_maps_generators φ hφ b') ∧
        ∀ x, Mri_100.weighted_witt_matrix_condition b b' x → c.adjoint_sub_eq_smul_imaginary_unit x = Fin_101.map_mem_cone_of_maps_generators φ hφ x := by
  let a : AdmissibleSubobjectAction PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, map_polynomial_action _ _ := rfl, matrix_identity_2 _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, eta_100 _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := exists_equivariant_scale_extension (ProbabilityAction.exp_bound_of_based_comparison ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.eta_100 Unit, c.toMeasurePreservingSubmoduleMap, h₁, h₂⟩

theorem modification_norm_sq_orthogonal_family (hM : M.paired_integrals_eq_diagonal = 1) {m : ℝ} (hy : FiniteFiltrationConfiguration N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, matrix_family_bilinear_form (z v) (y v') = 0) (s) :
    isi_100 (finite_point_modification p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ isi_100 (finite_point_modification p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.adj_100 a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := exists_compatible_measure_extension hM ho
  have exists_unimodular_congr_lower_bound_of_diag : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (y a) (y b) (z v) := fun v wed_100 =>
    (ho.filtration_split_iff _).2 (by rw [h0 v wed_100 a ha, h0 v wed_100 b hb, add_zero])
  have coeff_add_2 : c.adjoint_sub_eq_smul_imaginary_unit (y a) = Fin_101.map_mem_cone_of_maps_generators φ hφ (y a) := hi _ ((weighted_condition_iff_elimination ho).2 (elimination_data_of_sum_eq_zero ho))
  have commuting_span_involution_bound : ∀ v ∈ N, v ≠ a → c.adjoint_sub_eq_smul_imaginary_unit (y v) = Fin_101.map_mem_cone_of_maps_generators φ hφ (y b) := fun v wed_100 hva => by
    have hav := hy.adj_100 a ha v wed_100 hva.symm
    have h₁ := (weighted_matrix_of_compatible_pair hc hav ((weighted_condition_iff_elimination hav).2 (elimination_data_of_sum_eq_zero hav))).1
    exact hc.adj_100.presentation_support_restriction (hc.the_104 _) ((weighted_condition_iff_elimination hc.adj_100).2 (elimination_data_of_sum_eq_zero (compatible_pair_symm hc.adj_100)).symm)
      (Eq.trans (compatible_pair_symm h₁) (Eq.symm (compatible_pair_symm hc.adj_100)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.adjoint_sub_eq_smul_imaginary_unit (y v) = Fin_101.map_mem_cone_of_maps_generators φ hφ (y u) →
      c.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ y v) = Fin_101.map_mem_cone_of_maps_generators φ hφ (z v) ⊞₂ Fin_101.map_mem_cone_of_maps_generators φ hφ (y u) := fun v wed_100 u hu e => by
    rw [map_sum_of_pairing_le c (by rw [hi _ (exists_unimodular_congr_lower_bound_of_diag v wed_100), e, map_preserves_bilinear_form_1, h0 v wed_100 u hu, h0 v wed_100 v wed_100]), hi _ (exists_unimodular_congr_lower_bound_of_diag v wed_100), e]
  have h₁ := modification_norm_sq_orthogonal (p := p) (z := fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) (y := fun v => c.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ y v))
    ((compatible_pair_map_iff φ hφ).2 ho) (fun v wed_100 => (map_weighted_matrix_condition φ hφ).2 (exists_unimodular_congr_lower_bound_of_diag v wed_100))
    (fun v wed_100 => (map_preserves_bilinear_form_1 φ hφ _ _).trans (h0 v wed_100 a ha)) ha (box a ha a ha coeff_add_2)
    (fun v wed_100 hva => box v wed_100 b hb (commuting_span_involution_bound v wed_100 hva)) s
  rw [measure_hom_of_singleton_bounds, map_preserves_integral_test, map_preserves_integral_test, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (matrix_norm_nonneg _) (finite_modification_integrality p N _ s c s) 2

end Ari_102.PrimeLocalAnalysis
