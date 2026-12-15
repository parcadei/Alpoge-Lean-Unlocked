module

public import P.ExistsResidueSpecialization_M99512

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
open MetricCone Had_100 weighted_atlas_transform

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {x y z : X} {n : ℝ}
theorem le_pairing_add_of_orthogonal (hx : isi_100 x ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0) : n ≤ matrix_family_bilinear_form x (x ⊞₂ y) := by
  have := pairing_box_add_of_opposite x x y
  rwa [pairing_self_eq_norm_sq, hx, hxy, add_zero] at this
theorem norm_sq_add_of_orthogonal_eq (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0) :
    isi_100 (x ⊞₂ y) ^ 2 = 2 * n := by rw [norm_add_sq_1, hx, hy, hxy]; ring
theorem norm_add_eq_of_pairing (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0)
    (hxz : matrix_family_bilinear_form x z = 0) : isi_100 (x ⊞₂ y) = isi_100 (x ⊞₂ z) :=
  (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [norm_sq_add_of_orthogonal_eq hx hy hxy, norm_sq_add_of_orthogonal_eq hx hz hxz])
theorem pairing_sum_le_of_orthogonal (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0)
    (hxz : matrix_family_bilinear_form x z = 0) : matrix_family_bilinear_form (x ⊞₂ y) z ≤ n := by
  have h₁ := pairing_box_add_of_opposite (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (abs_bilinear_form_le_1 (x ⊞₂ y) (x ⊞₂ z))
  rw [← norm_add_eq_of_pairing hx hy hz hxy hxz, ← pow_two, norm_sq_add_of_orthogonal_eq hx hy hxy] at h₂
  have h₃ := le_pairing_add_of_orthogonal hx hxy
  rw [matrix_family_pairing_comm] at h₃
  linarith
theorem sum_eq_of_pairing_lower_bound (hx : isi_100 x ^ 2 = n) (hy : isi_100 y ^ 2 = n) (hz : isi_100 z ^ 2 = n) (hxy : matrix_family_bilinear_form x y = 0)
    (hxz : matrix_family_bilinear_form x z = 0) (h : n ≤ matrix_family_bilinear_form (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine add_of_eventual_residue_model (norm_add_eq_of_pairing hx hy hz hxy hxz).le ?_
  have h₃ := le_pairing_add_of_orthogonal hx hxy
  rw [matrix_family_pairing_comm] at h₃
  rw [norm_sq_add_of_orthogonal_eq hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K}
theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem exists_eventual_residue_bound (z : OnePoint (ZMod p) → M.F) : ∃ h : scalar_extension_condition_1 p M, h.transcendental_parameter_condition ∧ isi_100 h = projective_family_weight_2 z ∧
    projective_family_weight_2 z ^ 2 = ∑ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) h - h.coefficient_bound_of_algebraic_independence := by
  classical
  have H := transcendental_submodule_condition p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
  refine ⟨_, H.fin, finite_modification_invariant p _ _ OnePoint.infty, ?_⟩
  rw [projective_family_weight_2, projective_residue_value_3, ← finite_modification_invariant, ← H.eq, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map]
  simp only [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := K) p).injective _]

theorem projective_weight_quadratic_estimate [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (projective_family_weight_2 z ^ 2 - projective_family_weight_2 z * isi_100 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, exists_weighted_homogeneous_monic_relation⟩ := exists_eventual_residue_bound z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_one_point_triple]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := marked_fiber_dichotomy_of_val_le_two p ((exists_intermediate_field_with_indep_generators (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at exists_weighted_homogeneous_monic_relation
  have node : ∀ s, matrix_family_bilinear_form h (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z a ⊞₂ z b)) + c * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (z s) h ≤
      projective_family_weight_2 z * isi_100 ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := TranscendentalParameter.bilinear_form_le_specialization h (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (z a ⊞₂ z b)) (exists_intermediate_field_with_indep_generators p s)
    have h₂ := mul_le_mul_of_nonneg_left (TranscendentalParameter.depth_weight_le_pairing h (exists_intermediate_field_with_indep_generators p s) (z s)) c.coe_nonneg
    have h₃ := pairing_box_add_of_opposite (h.exi_113 (exists_intermediate_field_with_indep_generators p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (abs_bilinear_form_le_1 (h.exi_113 (exists_intermediate_field_with_indep_generators p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [TranscendentalParameter.recover_lattice_coordinate] at h₁
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (z s)] at h₃
    rw [TranscendentalParameter.integrality_invariant_under_modification_1, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [exists_weighted_homogeneous_monic_relation]
  linarith

theorem projective_line_distinct_points (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, isi_100 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → matrix_family_bilinear_form (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ projective_family_weight_2 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (is_unit_of_invertible_change : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ projective_family_weight_2 z := matrix_norm_nonneg _
  have sq : ∀ t, isi_100 ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * matrix_family_bilinear_form (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [norm_add_sq_1, norm_sq_add_of_orthogonal_eq (hn a) (hn b) (h0 a b hab), gauss_valuation_smul, mul_pow, hn, matrix_family_bilinear_form_smul_right, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ projective_family_weight_2 z ^ 2 - projective_family_weight_2 z * isi_100 ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := pairing_sum_le_of_orthogonal (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : isi_100 ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ projective_family_weight_2 z := by
      refine (sq_le_sq₀ (matrix_norm_nonneg _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [is_unit_of_invertible_change.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (projective_weight_quadratic_estimate z hab hc)
  have h₂ : projective_family_weight_2 z ^ 2 ≤ isi_100 ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (projective_family_weight_2 z - isi_100 ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine sum_eq_of_pairing_lower_bound (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s is_unit_of_invertible_change) ?_
  rw [sq s] at h₂
  nlinarith

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_5
