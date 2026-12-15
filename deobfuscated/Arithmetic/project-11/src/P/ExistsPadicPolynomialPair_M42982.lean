import P.TruncateEqIffCoeffEq_M95651
import P.HomogenizeSpecialization_M29167

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem exists_padic_polynomial_pair (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F)) :
    ∃ α β : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      MvPolynomial.map (Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* PrimeLocalAnalysis.padic_matrix_set_transform p).comp
      (Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) = Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    RingHom.ext_int _ _
  have hc : (bivariate_specialization_2 ℤ F).coeff d = exists_partial_specialization_lift F 1 0 := by
    rw [coeff_specialization_homogeneous hF le_rfl, exists_partial_specialization_lift, eval_one_zero_homogeneous hF]
    simp
  have hunit : Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_partial_specialization_lift F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p]
    exact hp
  obtain ⟨coordinate_bound_of_growth, h_arg_7468⟩ : ∃ g : Polynomial (PrimeLocalAnalysis.padic_matrix_set_transform p), g = (bivariate_specialization_2 ℤ F).map
      (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) :=
    ⟨_, rfl⟩
  have h_irred_35 : (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F).IsHomogeneous d := hF.map _
  have h_inj_122 : bivariate_specialization_2 (PrimeLocalAnalysis.padic_matrix_set_transform p) (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) F) =
      coordinate_bound_of_growth := by
    rw [specialization_map, h_arg_7468]
  have h_cont_5 : Squarefree coordinate_bound_of_growth := by rw [← h_inj_122]; exact squarefree_specialization h_irred_35 hsq
  have h_ne_zero_1039 : coordinate_bound_of_growth.coeff d ≠ 0 := by rw [h_arg_7468, Polynomial.coeff_map, hc]; exact hunit
  have h_le_6216 : coordinate_bound_of_growth.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← h_inj_122]; exact nat_degree_specialization_le h_irred_35) h_ne_zero_1039
  have hsep : coordinate_bound_of_growth.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr h_cont_5
    | exact (PerfectField.separable_iff_squarefree (f := coordinate_bound_of_growth)).2 h_cont_5
  have hnd : coordinate_bound_of_growth.roots.Nodup := Polynomial.nodup_roots hsep
  have h_ne_zero_1232 : coordinate_bound_of_growth ≠ 0 := fun h => h_ne_zero_1039 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card coordinate_bound_of_growth.roots = d := by
    rw [← h_le_6216]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits coordinate_bound_of_growth)
    | exact (Polynomial.h_arg_2269 (IsAlgClosed.splits coordinate_bound_of_growth)).symm
  have h_loc_14249 : coordinate_bound_of_growth.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, h_arg_5195⟩ : ∃ r : Fin d → PrimeLocalAnalysis.padic_matrix_set_transform p,
      r = fun i => ((coordinate_bound_of_growth.roots.toFinset.equivFinOfCardEq h_loc_14249).symm i : PrimeLocalAnalysis.padic_matrix_set_transform p) := ⟨_, rfl⟩
  have h_inj_111 : Function.Injective r := by
    intro i j h
    rw [h_arg_5195] at h
    exact (coordinate_bound_of_growth.roots.toFinset.equivFinOfCardEq h_loc_14249).symm.injective (Subtype.ext h)
  have h_loc_17055 : ∀ i, coordinate_bound_of_growth.IsRoot (r i) := by
    intro i
    have hm := ((coordinate_bound_of_growth.roots.toFinset.equivFinOfCardEq h_loc_14249).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h_ne_zero_1232] at hm
    rw [h_arg_5195]
    exact hm
  have h_ne_zero_836 : ∀ i, coordinate_bound_of_growth.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (h_loc_17055 i)
  obtain ⟨h_loc_5420, h_arg_14633⟩ : ∃ g : Polynomial (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      g = (bivariate_specialization_2 ℤ F).map (Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) := ⟨_, rfl⟩
  have h_loc_17164 : h_loc_5420.map WittVector.constantCoeff = coordinate_bound_of_growth := by
    rw [h_arg_14633, Polynomial.map_map, hφc, h_arg_7468]
  have h_loc_17032 : h_loc_5420.coeff d = Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (exists_partial_specialization_lift F 1 0) := by
    rw [h_arg_14633, Polynomial.coeff_map, hc]
  have h_loc_15323 : (h_loc_5420.coeff d).coeff 0 = Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p) (exists_partial_specialization_lift F 1 0) := by
    rw [h_loc_17032, ← hφ, ← RingHom.comp_apply, hφc]
  have h_loc_14769 : IsUnit (h_loc_5420.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := PrimeLocalAnalysis.padic_matrix_set_transform p) _ ?_
    rw [h_loc_15323]
    exact hunit
  have h_loc_21782 : h_loc_5420.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [h_arg_14633]; exact Polynomial.natDegree_map_le.trans (nat_degree_specialization_le hF))
          h_loc_14769.ne_zero
  have h_loc_1604 : h_loc_5420.leadingCoeff = h_loc_5420.coeff d := by rw [Polynomial.leadingCoeff, h_loc_21782]
  have hlift : ∀ i, ∃ ρ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), h_loc_5420.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine witt_simple_root_lift_mod_truncation.exists_witt_root_of_simple_root p h_loc_5420 (by rw [h_loc_1604]; exact h_loc_14769)
        (r i) ?_ ?_
    · rw [h_loc_17164]; exact h_loc_17055 i
    · rw [h_loc_17164]; exact h_ne_zero_836 i
  choose ρ hρ hρr using hlift
  have h_inj_81 : Function.Injective ρ := fun i j h => h_inj_111 (by rw [← hρr i, ← hρr j, h])
  have h_ne_zero_576 : h_loc_5420 ≠ 0 := fun h => h_loc_14769.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ h_loc_5420.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map h_inj_81)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots h_ne_zero_576).mpr (hρ i)
  have h_loc_4179 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : h_loc_5420.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [h_loc_4179, ← h_loc_21782]
    exact Polynomial.card_roots' h_loc_5420
  have h_le_5527 : h_loc_5420 = Polynomial.C (h_loc_5420.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h_loc_5420)
        (by rw [hroots, h_loc_4179, h_loc_21782])
    rw [hroots, Multiset.map_map, h_loc_1604] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      α = fun i => if i = ⟨0, hd⟩ then h_loc_5420.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = h_loc_5420.coeff d := by rw [hα]; exact if_pos hi
      rw [e, h_loc_15323]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have h_loc_7978 : ∏ i, α i = h_loc_5420.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have coefficient_linear_map_3 : ∀ i, bivariate_specialization_2 (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [bivariate_specialization_2, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine homogeneous_specialization_injective_1 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [specialization_map, ← h_arg_14633, map_prod]
      simp only [coefficient_linear_map_3]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, h_loc_7978]
      exact h_le_5527
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (h_inj_111.ne hij))

end ExplicitBounds_1.PolynomialGrowthBounds
