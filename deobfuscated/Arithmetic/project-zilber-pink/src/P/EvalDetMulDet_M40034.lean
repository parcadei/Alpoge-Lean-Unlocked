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
  funext fun i => Stab.coordinate_dichotomy_eq_of_same_class (h i)

namespace SquareSummableGrading
variable (G : SquareSummableGrading M)

def w₀ : complex_period_condition M := G.finrank_le_sum_local_contributions
def complex_period_data : complex_period_condition M := fun i => G.weight_lt_of_boundary_bound (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toint_102.admissible_endomorphismsˣ where
  val := G.fif_100 fun i => (t : K) ^ c i
  inv := G.fif_100 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.map_pointwise_mul, ← G.finite_family_bound_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.map_pointwise_mul, ← G.finite_family_bound_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem tor_fst (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.fif_100 fun i => (t : K) ^ c i := rfl

theorem torsion_composition (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [tor_fst, ← map_pointwise_mul, mul_zpow, Pi.mul_def]

theorem tor_add (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [tor_fst, ← map_pointwise_mul, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem torus_fixes_base_vector (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  complex_period_condition.smul_eq_cast_mul_vec fun i => by
    show Stab (G.fif_100 _) (G.finrank_le_sum_local_contributions i)
    rw [G.upper_contribution_eq_closed_tail]
    exact G.integer_family_stable _ _

theorem tor_fixes_period_data (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.complex_period_data = G.complex_period_data :=
  complex_period_condition.smul_eq_cast_mul_vec fun i => by
    show Stab (G.fif_100 _) (G.weight_lt_of_boundary_bound (-i))
    rw [G.lower_contribution_eq_open_head]
    exact G.integer_family_stable _ _

variable {G} {n : M.toint_102.admissible_endomorphismsˣ}

theorem mul_projection_eq_reflected_projection_mul (h₀ : n • G.w₀ = G.complex_period_data) (h₁ : n • G.complex_period_data = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.projection_intertwine_of_injective (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.one_le_valuation_of_integral_ratios (Set.Ici c)).transform_submodule n.1 ≤ G.one_le_valuation_of_integral_ratios (Set.Iio (-c)) := by
    rw [← G.upper_contribution_eq_closed_tail, ← G.lower_contribution_eq_open_head]; exact (congrFun h₀ c).le
  have e₁ : (G.one_le_valuation_of_integral_ratios (Set.Iio (c + 1))).transform_submodule n.1 ≤ G.one_le_valuation_of_integral_ratios (Set.Ici (-c - 1)) := by
    rw [← G.upper_contribution_eq_closed_tail, ← G.lower_contribution_eq_open_head, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.transform_submodule_le_iff_blocks_zero.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.transform_submodule_le_iff_blocks_zero.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem weyl_tor_commutation (h₀ : n • G.w₀ = G.complex_period_data) (h₁ : n • G.complex_period_data = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_of_mul_proj_eq fun j => ?_)
  simp only [Units.val_mul, tor_fst, mul_assoc, spectral_sum_mul_projection, mul_smul_comm, mul_projection_eq_reflected_projection_mul h₀ h₁]
  rw [← mul_assoc, spectral_sum_mul_projection, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end SquareSummableGrading

namespace GradedOperatorFamilies
variable (S : GradedOperatorFamilies M)

def eva_110 (α : K) : M.toint_102.admissible_endomorphismsˣ := S.graded_shift_relations_of_family.exists_adjoin_coeffs_of_valuation_cover α
def elliptic_quotient_parameter (β : K) : M.toint_102.admissible_endomorphismsˣ := S.finite_cover_of_zero_mem.exists_adjoin_coeffs_of_valuation_cover β

theorem det_parameter_add (α β : K) : S.eva_110 (α + β) = S.eva_110 α * S.eva_110 β := S.graded_shift_relations_of_family.is_unit_of_adic_congruence α β
theorem elliptic_parameter_add (α β : K) : S.elliptic_quotient_parameter (α + β) = S.elliptic_quotient_parameter α * S.elliptic_quotient_parameter β := S.finite_cover_of_zero_mem.is_unit_of_adic_congruence α β

theorem det_parameter_mul_unit (α : K) (t : Kˣ) : S.eva_110 (α * t) = (S.toSquareSummableGrading.tor id t)⁻¹ * S.eva_110 α * S.toSquareSummableGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.graded_shift_relations_of_family.torus_intertwines_scaling (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem elliptic_parameter_mul_unit (β : K) (t : Kˣ) : S.elliptic_quotient_parameter (β * (t : K)⁻¹) = (S.toSquareSummableGrading.tor id t)⁻¹ * S.elliptic_quotient_parameter β * S.toSquareSummableGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.finite_cover_of_zero_mem.torus_intertwines_scaling (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem equivariant_theta_map_of_parameter (β : K) : S.toSquareSummableGrading.EquivariantThetaMap (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.off_diagonal_vanishes β a b h, S.ske_100 a b h.ne]
  · rw [S.finite_cover_of_zero_mem.exists_rational_shift_diagonal, S.idem]

theorem det_parameter_fixes_period (α : K) : S.eva_110 α • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.complex_period_data :=
  complex_period_condition.smul_eq_cast_mul_vec fun i => by
    show (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-i)).transform_submodule (S.u α) ≤ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-i)
    rw [S.toSquareSummableGrading.lower_contribution_eq_open_head, S.toSquareSummableGrading.transform_submodule_le_iff_blocks_zero]
    exact fun a ha b hb => S.update_mem_of_im_gt α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem elliptic_parameter_fixes_base_vector (β : K) : S.elliptic_quotient_parameter β • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.w₀ :=
  complex_period_condition.smul_eq_cast_mul_vec fun i => by
    show (S.toSquareSummableGrading.finrank_le_sum_local_contributions i).transform_submodule (S.v β) ≤ S.toSquareSummableGrading.finrank_le_sum_local_contributions i
    rw [S.toSquareSummableGrading.upper_contribution_eq_closed_tail, S.toSquareSummableGrading.transform_submodule_le_iff_blocks_zero]
    exact fun a ha b hb => S.off_diagonal_vanishes β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem period_vector_eq_inverse_smul {s : K} (hs : s ≠ 0) : S.eva_110 s • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter s⁻¹ • S.toSquareSummableGrading.complex_period_data := by
  have hu := S.det_parameter_mul_unit 1 (Units.mk0 s hs)
  have wed_100 := S.elliptic_parameter_mul_unit 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu wed_100
  simp only [hu, wed_100, mul_smul, SquareSummableGrading.torus_fixes_base_vector, SquareSummableGrading.tor_fixes_period_data]
  rw [show S.eva_110 1 • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter 1 • S.toSquareSummableGrading.complex_period_data from funext S.join]

theorem quotient_parameter_smul_period {s : K} (hs : s ≠ 0) : S.elliptic_quotient_parameter s • S.toSquareSummableGrading.complex_period_data = S.eva_110 s⁻¹ • S.toSquareSummableGrading.w₀ := by
  rw [S.period_vector_eq_inverse_smul (inv_ne_zero hs), inv_inv]

theorem unipotent_action_add (α β : K) (w : complex_period_condition M) : S.eva_110 α • S.eva_110 β • w = S.eva_110 (α + β) • w := by
  rw [← mul_smul, ← S.det_parameter_add]

theorem elliptic_parameter_smul_add (α β : K) (w : complex_period_condition M) : S.elliptic_quotient_parameter α • S.elliptic_quotient_parameter β • w = S.elliptic_quotient_parameter (α + β) • w := by
  rw [← mul_smul, ← S.elliptic_parameter_add]

theorem zero_determinant_action (w : complex_period_condition M) : S.eva_110 0 • w = w := by
  rw [show S.eva_110 0 = 1 from S.graded_shift_relations_of_family.coordinate_at_zero_eq_one, one_smul]

theorem elliptic_parameter_zero_smul (w : complex_period_condition M) : S.elliptic_quotient_parameter 0 • w = w := by
  rw [show S.elliptic_quotient_parameter 0 = 1 from S.finite_cover_of_zero_mem.coordinate_at_zero_eq_one, one_smul]

theorem elliptic_action_factorization (t : K) (w : complex_period_condition M) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • w = S.eva_110 t • S.elliptic_quotient_parameter (-t⁻¹) • S.eva_110 t • w := by
  rw [exists_uniform_distance_coefficient, mul_smul, mul_smul]

theorem period_coefficient_smul_eq {t : K} (ht : t ≠ 0) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.complex_period_data := by
  rw [S.elliptic_action_factorization, S.period_vector_eq_inverse_smul ht, S.elliptic_parameter_smul_add, neg_add_cancel, S.elliptic_parameter_zero_smul, S.det_parameter_fixes_period]

theorem weyl_element_smul_period {t : K} (ht : t ≠ 0) : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.w₀ := by
  rw [S.elliptic_action_factorization, S.det_parameter_fixes_period, S.quotient_parameter_smul_period (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.unipotent_action_add, add_neg_cancel, S.zero_determinant_action]

theorem weyl_action_quotient_parameter {t : K} (ht : t ≠ 0) (a : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t • S.eva_110 a • S.toSquareSummableGrading.w₀ = S.elliptic_quotient_parameter (-a / t ^ 2) • S.toSquareSummableGrading.complex_period_data := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.zero_determinant_action, S.period_coefficient_smul_eq ht, neg_zero, zero_div, S.elliptic_parameter_zero_smul]
  rw [S.elliptic_action_factorization, S.unipotent_action_add]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.zero_determinant_action, S.elliptic_parameter_fixes_base_vector, S.period_vector_eq_inverse_smul ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.period_vector_eq_inverse_smul h, S.elliptic_parameter_smul_add, hc, S.quotient_parameter_smul_period (by simp [*]), S.unipotent_action_add, hx,
    S.period_vector_eq_inverse_smul (by simp [*]), inv_inv]

theorem inverse_quotient_torus_formula (t : Kˣ) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1)⁻¹ = S.toSquareSummableGrading.tor (fun i => -2 * i - 1) t := by
  have hu := S.det_parameter_mul_unit 1 t
  have wed_100 := S.elliptic_parameter_mul_unit (-1) t
  simp only [one_mul, neg_one_mul] at hu wed_100
  have hs := SquareSummableGrading.weyl_tor_commutation (S.period_coefficient_smul_eq one_ne_zero) (S.weyl_element_smul_period one_ne_zero) id t
  calc _ = (S.toSquareSummableGrading.tor id t)⁻¹ * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1 * S.toSquareSummableGrading.tor id t) * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1)⁻¹ := by
        simp only [exists_uniform_distance_coefficient, inv_one, hu, wed_100]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← SquareSummableGrading.tor_add]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem equivariant_theta_map_conjugate {n : M.toint_102.admissible_endomorphismsˣ} (h₀ : n • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.complex_period_data) (h₁ : n • S.toSquareSummableGrading.complex_period_data = S.toSquareSummableGrading.w₀)
    (a : K) : S.toSquareSummableGrading.EquivariantThetaMap (n * S.eva_110 a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [SquareSummableGrading.mul_projection_eq_reflected_projection_mul h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := SquareSummableGrading.mul_projection_eq_reflected_projection_mul (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.eva_110 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.update_mem_of_im_gt a _ _ (by omega), mul_zero, zero_mul, S.ske_100 i j h.ne]
  · rw [e, S.graded_shift_relations_of_family.exists_rational_shift_diagonal, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem weyl_element_intertwines {t : K} (ht : t ≠ 0) (a : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * S.eva_110 a = S.elliptic_quotient_parameter (-a / t ^ 2) * exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t := by
  have h₀ := S.period_coefficient_smul_eq ht
  have fix : ((S.elliptic_quotient_parameter (-a / t ^ 2))⁻¹ * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * S.eva_110 a * (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t)⁻¹)) • S.toSquareSummableGrading.complex_period_data =
      S.toSquareSummableGrading.complex_period_data := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.weyl_action_quotient_parameter ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| SquareSummableGrading.EquivariantThetaMap.eq_one_of_frame_mul_eq ((S.equivariant_theta_map_of_parameter (-(-a / t ^ 2))).mul (S.equivariant_theta_map_conjugate h₀ (S.weyl_element_smul_period ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toSquareSummableGrading.weight_lt_of_boundary_bound (-(-k))).transform_submodule _ = S.toSquareSummableGrading.weight_lt_of_boundary_bound (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem uniform_distance_coefficient_bound {t : K} (ht : t ≠ 0) (b : K) :
    exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t * S.elliptic_quotient_parameter b = S.eva_110 (-(t ^ 2 * b)) * exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t := by
  have hn : exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter (-t) = (exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter t)⁻¹ := by
    simp only [exists_uniform_distance_coefficient, eva_110, elliptic_quotient_parameter, inv_neg, neg_neg, S.graded_shift_relations_of_family.coordinate_neg_eq_inv, S.finite_cover_of_zero_mem.coordinate_neg_eq_inv]
    group
  have h := S.weyl_element_intertwines (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem differential_cover_transform : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toint_102.admissible_endomorphismsˣ, (∀ α, ρ (special_linear_element α) = S.eva_110 α) ∧
    (∀ β, ρ (elementary_sl_matrix β) = S.elliptic_quotient_parameter β) ∧ ∀ t : Kˣ, ρ (diagonal_unit t) = S.toSquareSummableGrading.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.inverse_quotient_torus_formula (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := rank_one_conjugation_relations S.eva_110 S.elliptic_quotient_parameter S.det_parameter_add S.elliptic_parameter_add (fun t ht a => S.weyl_element_intertwines ht a)
    (fun t ht b => S.uniform_distance_coefficient_bound ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← SquareSummableGrading.torsion_composition]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.inverse_quotient_torus_formula t, ← _root_.Ari_102.PrimeLocalAnalysis.inverse_quotient_torus_formula t, map_mul, map_inv]
  simp only [exists_uniform_distance_coefficient, map_mul, hl, hu]
end GradedOperatorFamilies
end Ari_102.PrimeLocalAnalysis
