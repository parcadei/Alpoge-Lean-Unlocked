module

public import P.ExistsAdjoinCoeffsOfValuationCover_M41085

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open int_102 Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def complex_period_condition (M : Fin_101.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toint_102.admissible_endomorphismsˣ (complex_period_condition M) where
  smul g w i := (w i).transform_submodule g.1
  one_smul w := funext fun i => Sub.transform_submodule_one (w i)
  mul_smul g g' w := funext fun i => Sub.transform_submodule_mul g.1 g'.1 (w i)

theorem complex_period_condition.smul_period_apply (g : M.toint_102.admissible_endomorphismsˣ) (w : complex_period_condition M) (i : ℤ) : (g • w) i = (w i).transform_submodule g.1 := rfl

theorem complex_period_condition.smul_eq_cast_mul_vec {g : M.toint_102.admissible_endomorphismsˣ} {w : complex_period_condition M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).coordinate_dichotomy_eq_of_same_class

namespace SquareSummableGrading
variable (G : SquareSummableGrading M)

def w₀ : complex_period_condition M := G.finrank_le_sum_local_contributions
def complex_period_data : complex_period_condition M := fun i => G.weight_lt_of_boundary_bound (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toint_102.admissible_endomorphismsˣ where
  val := G.fif_100 fun i => (t : K) ^ c i
  inv := G.fif_100 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.map_pointwise_mul, ← G.finite_family_bound_one]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.map_pointwise_mul, ← G.finite_family_bound_one]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem tor_fst (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.fif_100 fun i => (t : K) ^ c i := rfl

theorem torsion_composition (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_fst, tor_fst, tor_fst, ← G.map_pointwise_mul]
  congr 1
  funext i
  simp [mul_zpow]

theorem tor_add (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_fst, tor_fst, tor_fst, ← G.map_pointwise_mul]
  congr 1
  funext i
  simp [zpow_add₀]

theorem torus_fixes_base_vector (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := complex_period_condition.smul_eq_cast_mul_vec fun _ => G.integer_family_stable _ _

theorem tor_fixes_period_data (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.complex_period_data = G.complex_period_data := complex_period_condition.smul_eq_cast_mul_vec fun _ => G.integer_family_stable _ _

variable {G} {n : M.toint_102.admissible_endomorphismsˣ}

theorem mul_projection_eq_reflected_projection_mul (h₀ : n • G.w₀ = G.complex_period_data) (h₁ : n • G.complex_period_data = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.projection_intertwine_of_injective (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.transform_submodule_le_iff_blocks_zero (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.transform_submodule_le_iff_blocks_zero (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem weyl_tor_commutation (h₀ : n • G.w₀ = G.complex_period_data) (h₁ : n • G.complex_period_data = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_of_mul_proj_eq fun b => ?_)
  simp only [Units.val_mul, tor_fst, mul_assoc, G.spectral_sum_mul_projection, mul_smul_comm, mul_projection_eq_reflected_projection_mul h₀ h₁]
  rw [← mul_assoc, G.spectral_sum_mul_projection, smul_mul_assoc]
  simp
end SquareSummableGrading

namespace GradedOperatorFamilies
variable (S : GradedOperatorFamilies M)

def eva_110 (α : K) : M.toint_102.admissible_endomorphismsˣ := S.graded_shift_relations_of_family.exists_adjoin_coeffs_of_valuation_cover α
def elliptic_quotient_parameter (β : K) : M.toint_102.admissible_endomorphismsˣ := S.finite_cover_of_zero_mem.exists_adjoin_coeffs_of_valuation_cover β

theorem det_parameter_add (α β : K) : S.eva_110 (α + β) = S.eva_110 α * S.eva_110 β := S.graded_shift_relations_of_family.is_unit_of_adic_congruence α β
theorem elliptic_parameter_add (α β : K) : S.elliptic_quotient_parameter (α + β) = S.elliptic_quotient_parameter α * S.elliptic_quotient_parameter β := S.finite_cover_of_zero_mem.is_unit_of_adic_congruence α β

theorem det_parameter_mul_unit (α : K) (t : Kˣ) : S.eva_110 (α * t) = (S.toSquareSummableGrading.tor id t)⁻¹ * S.eva_110 α * S.toSquareSummableGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.graded_shift_relations_of_family.torus_intertwines_scaling (fun i l => by simp [zpow_add₀]) α)

theorem elliptic_parameter_mul_unit (β : K) (t : Kˣ) : S.elliptic_quotient_parameter (β * (t : K)⁻¹) = (S.toSquareSummableGrading.tor id t)⁻¹ * S.elliptic_quotient_parameter β * S.toSquareSummableGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.finite_cover_of_zero_mem.torus_intertwines_scaling (fun i l => by simp [zpow_add₀]) β)

theorem equivariant_theta_map_of_parameter (β : K) : S.toSquareSummableGrading.EquivariantThetaMap (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.finite_cover_of_zero_mem.exists_rational_shift_diagonal, S.idem]
  · rw [S.off_diagonal_vanishes β a b hlt, S.ske_100 a b hlt.ne]

theorem det_parameter_fixes_period (α : K) : S.eva_110 α • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.complex_period_data :=
  complex_period_condition.smul_eq_cast_mul_vec fun _ => S.toSquareSummableGrading.map_submodule_le_iff_blocks_vanish.2 fun a ha b hb => S.update_mem_of_im_gt α a b (hb.trans_le ha)

theorem elliptic_parameter_fixes_base_vector (β : K) : S.elliptic_quotient_parameter β • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.w₀ := complex_period_condition.smul_eq_cast_mul_vec (S.equivariant_theta_map_of_parameter β).trace_span_of_paired_scalars

theorem period_vector_eq_inverse_smul {s : K} (hs : s ≠ 0) : S.eva_110 s • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter s⁻¹ • S.toSquareSummableGrading.complex_period_data := by
  have join : S.eva_110 1 • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter 1 • S.toSquareSummableGrading.complex_period_data := funext S.join
  have hu := S.det_parameter_mul_unit 1 (Units.mk0 s hs)
  have wed_100 := S.elliptic_parameter_mul_unit 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu wed_100
  rw [hu, wed_100, mul_smul, mul_smul, mul_smul, mul_smul, SquareSummableGrading.torus_fixes_base_vector, SquareSummableGrading.tor_fixes_period_data, join]

theorem quotient_parameter_smul_period {s : K} (hs : s ≠ 0) : S.elliptic_quotient_parameter s • S.toSquareSummableGrading.complex_period_data = S.eva_110 s⁻¹ • S.toSquareSummableGrading.w₀ := by
  rw [S.period_vector_eq_inverse_smul (inv_ne_zero hs), inv_inv]

theorem unipotent_action_add (α β : K) (w : complex_period_condition M) : S.eva_110 α • S.eva_110 β • w = S.eva_110 (α + β) • w := by rw [det_parameter_add, mul_smul]

theorem elliptic_parameter_smul_add (α β : K) (w : complex_period_condition M) : S.elliptic_quotient_parameter α • S.elliptic_quotient_parameter β • w = S.elliptic_quotient_parameter (α + β) • w := by rw [elliptic_parameter_add, mul_smul]

theorem zero_determinant_action (w : complex_period_condition M) : S.eva_110 0 • w = w := by rw [eva_110, S.graded_shift_relations_of_family.coordinate_at_zero_eq_one, one_smul]

theorem elliptic_parameter_zero_smul (w : complex_period_condition M) : S.elliptic_quotient_parameter 0 • w = w := by rw [elliptic_quotient_parameter, S.finite_cover_of_zero_mem.coordinate_at_zero_eq_one, one_smul]

theorem elliptic_action_factorization (t : K) (w : complex_period_condition M) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • w = S.eva_110 t • S.elliptic_quotient_parameter (-t⁻¹) • S.eva_110 t • w := by
  rw [exists_uniform_distance_coefficient, mul_smul, mul_smul]

theorem period_coefficient_smul_eq {t : K} (ht : t ≠ 0) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.complex_period_data := by
  rw [elliptic_action_factorization, S.period_vector_eq_inverse_smul ht, elliptic_parameter_smul_add, neg_add_cancel, elliptic_parameter_zero_smul, det_parameter_fixes_period]

theorem weyl_element_smul_period {t : K} (ht : t ≠ 0) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.w₀ := by
  rw [elliptic_action_factorization, det_parameter_fixes_period, S.quotient_parameter_smul_period (neg_ne_zero.2 (inv_ne_zero ht)), unipotent_action_add, inv_neg, inv_inv,
    add_neg_cancel, zero_determinant_action]

theorem weyl_action_quotient_parameter {t : K} (ht : t ≠ 0) (a : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.eva_110 a • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter (-a / t ^ 2) • S.toSquareSummableGrading.complex_period_data := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_determinant_action, S.period_coefficient_smul_eq ht, neg_zero, zero_div, elliptic_parameter_zero_smul]
  rw [elliptic_action_factorization, unipotent_action_add]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, zero_determinant_action, elliptic_parameter_fixes_base_vector, S.period_vector_eq_inverse_smul ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.period_vector_eq_inverse_smul h₀, elliptic_parameter_smul_add, e, S.quotient_parameter_smul_period (by           simp [*]), unipotent_action_add, S.quotient_parameter_smul_period (by simp [*])]
    congr 2
    field_simp
    ring

theorem inverse_quotient_torus_formula (t : Kˣ) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1)⁻¹ = S.toSquareSummableGrading.tor (fun i => -2 * i - 1) t := by
  have conj : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t = (S.toSquareSummableGrading.tor id t)⁻¹ * exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1 * S.toSquareSummableGrading.tor id t := by
    have hu := S.det_parameter_mul_unit 1 t
    have wed_100 := S.elliptic_parameter_mul_unit (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at wed_100
    rw [exists_uniform_distance_coefficient, exists_uniform_distance_coefficient, hu, wed_100, inv_one]
    group
  rw [conj, mul_assoc _ (exists_uniform_distance_coefficient _ _ _), SquareSummableGrading.weyl_tor_commutation (S.period_coefficient_smul_eq one_ne_zero) (S.weyl_element_smul_period one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← SquareSummableGrading.tor_add]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem equivariant_theta_map_conjugate {n : M.toint_102.admissible_endomorphismsˣ} (h₀ : n • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.complex_period_data) (h₁ : n • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.w₀)
    (a : K) : S.toSquareSummableGrading.EquivariantThetaMap (n * S.eva_110 a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [SquareSummableGrading.mul_projection_eq_reflected_projection_mul h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have eval_sum_elim_eq_algebra_map_mul : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.graded_shift_relations_of_family.exists_rational_shift_diagonal, S.idem]
    · rw [S.update_mem_of_im_gt a _ _ (by omega), S.ske_100 _ _ (by omega)]
  calc S.π i * (n * S.eva_110 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [eval_sum_elim_eq_algebra_map_mul, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem weyl_element_intertwines {t : K} (ht : t ≠ 0) (a : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * S.eva_110 a = S.elliptic_quotient_parameter (-a / t ^ 2) * exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t := by
  set n := exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t
  have h₀ : n • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.complex_period_data := S.period_coefficient_smul_eq ht
  have fix : ((S.elliptic_quotient_parameter (-a / t ^ 2))⁻¹ * (n * S.eva_110 a * n⁻¹)) • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.complex_period_data := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.weyl_action_quotient_parameter ht, inv_smul_smul]
  have one : (S.elliptic_quotient_parameter (-a / t ^ 2))⁻¹ * (n * S.eva_110 a * n⁻¹) = 1 := by
    refine Units.ext (SquareSummableGrading.EquivariantThetaMap.eq_one_of_frame_mul_eq ((S.equivariant_theta_map_of_parameter _).mul (S.equivariant_theta_map_conjugate h₀ (S.weyl_element_smul_period ht) a)) fun i => ?_)
    simpa only [Stab, complex_period_condition.smul_period_apply, SquareSummableGrading.complex_period_data, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem uniform_distance_coefficient_bound {t : K} (ht : t ≠ 0) (b : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * S.elliptic_quotient_parameter b = S.eva_110 (-(t ^ 2 * b)) * exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t := by
  have inv : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter (-t) = (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t)⁻¹ := by
    simp only [exists_uniform_distance_coefficient, eva_110, elliptic_quotient_parameter, inv_neg, GradedShiftRelations.coordinate_neg_eq_inv]
    group
  have h := S.weyl_element_intertwines (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem differential_cover_transform : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toint_102.admissible_endomorphismsˣ, (∀ α, ρ (special_linear_element α) = S.eva_110 α) ∧
    (∀ β, ρ (elementary_sl_matrix β) = S.elliptic_quotient_parameter β) ∧ ∀ t : Kˣ, ρ (diagonal_unit t) = S.toSquareSummableGrading.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, wed_100⟩ := rank_one_conjugation_relations S.eva_110 S.elliptic_quotient_parameter S.det_parameter_add S.elliptic_parameter_add (fun _ => S.weyl_element_intertwines) (fun _ => S.uniform_distance_coefficient_bound)
    fun s hs t ht => by
      have h := S.toSquareSummableGrading.torsion_composition (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.inverse_quotient_torus_formula, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, wed_100, fun t => ?_⟩
  rw [← S.inverse_quotient_torus_formula, ← PrimeLocalAnalysis.inverse_quotient_torus_formula]
  simp only [exists_uniform_distance_coefficient, map_mul, map_inv, hu, wed_100]
end GradedOperatorFamilies
end Ari_102.PrimeLocalAnalysis
