module
public import P.IsFractionFieldImage_M05035

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open Polynomial

theorem exists_root_lifting_residue_1 (s : ℕ) (χ : integral_coordinate_family_1 s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (integral_coordinate_family_1 s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q exists_weighted_homogeneous_monic_relation hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq exists_weighted_homogeneous_monic_relation, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q exists_weighted_homogeneous_monic_relation hq hc
    set ι := algebraMap (integral_coordinate_family_1 s) (integral_index_type s)
    have h_le_2070 : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, exists_weighted_homogeneous_monic_relation]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have h_analytic_18 : IsIntegral (integral_coordinate_family_1 s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have h_mem_1236 : IsIntegral (integral_parameter_space s) z := isIntegral_trans z h_analytic_18
    let y₁ : integral_coordinate_family_1 s := ⟨z, h_mem_1236⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have h_loc_10892 : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), exists_weighted_homogeneous_monic_relation, Polynomial.natDegree_X_sub_C]
      omega
    have is_unit_of_matrix_base_change : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, is_unit_of_matrix_base_change] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ h_loc_10892 hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem local_taylor_congruence_1 : intermediate_field_integrality_condition := fun s q χ c hq hc =>
  exists_root_lifting_residue_1 s χ c q.natDegree q rfl hq hc

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
