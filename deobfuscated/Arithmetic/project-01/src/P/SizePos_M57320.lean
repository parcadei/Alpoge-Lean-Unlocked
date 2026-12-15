import P.WittMonomialEvaluationCondition_M04705
import P.PrimeFamilyIndexLe_M44421
import P.PolynomialDegreeHypothesisHolds_M34170

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
variable [Pol_100]

namespace local_polynomial_criterion
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem witt_summand_weight_bound [Fintype ι] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i : Fin s)
    (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s) (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n F) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z F := by
  unfold exists_map_of_aeval_eq_zero_iff ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, witt_level_entries, include_relation_term, summand_degree]

theorem witt_evaluation_on_test_family [Fintype ι] [Fintype κ] (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ valuation_test_family κ i, witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [valuation_test_family, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [witt_level_entries, hl, le_trans hl hij]
    · rfl
  simp only [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, key]

theorem size_pos_1 (k : ℕ) : (0 : ℝ) < Pol_100.sz k := by exact_mod_cast (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)

end local_polynomial_criterion

open local_polynomial_criterion in
theorem local_polynomial_criterion_holds : local_polynomial_criterion := by
  intro h1 h_loc_7839 hloc h2 h_loc_102 hlo_156 ι κ _ _ n s k hι hκ form_nonneg_of_mem hnk h_loc_21703 p _ z ρ pl g τ γ x N dp dq hρ hp hN size_le_theta_pow
    factorial_smul_divided_power weight_difference_bound h_le_3337 h_loc_15316 F hF
  by_contra eva_108
  obtain ⟨i, hi, G, hG, hne_106⟩ := witt_coordinate_evaluation p _ τ γ _ z s F hF eva_108
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_loc_21703.le
  have hθ := h_loc_21703.pos
  have h_loc_14248 := h_loc_21703.count
  have h_loc_12593 := polynomial_weight_zero_lt_one k s hk hsk
  have h_le_3947 : (4 * k ^ 2 + 2 * k + 1) * k ≤ Pol_100.sz k := by
    have := Pol_100.exi_138 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_le_1119 : 0 < N := lt_of_lt_of_le (size_pos_1 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_loc_23611 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set integer_constraint_entry := witt_operator_eval (s := s) (k := k) n z ρ pl with hyv
  have h_loc_20732 := h_loc_102 ι κ n s k hι hκ form_nonneg_of_mem hnk h_loc_21703 p z ρ pl g τ γ x N h_loc_15316 (fun c => (hρ c).1) hp hN size_le_theta_pow
    i' (fun _ => G) (fun _ => hG)
  have exi_115 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s) (integer_constraint_entry (.inr (.inl L)))
      (∏ _a : Fin (polynomial_scale_index k s (i' + 1) N), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, witt_summand_weight_bound z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hne_106
  have hE := h_loc_7839 p (summand_degree ι κ Unit n s) N integer_constraint_entry (.inr (.inl L)) (period_point_functional k s) (coordinate_lattice_pair κ n x i')
    (∏ _a : Fin (polynomial_scale_index k s (i' + 1) N), exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := Unit) (s := s) p n G) exi_115 hθ
    (fun R hR => h_loc_20732 R
      (mem_weight_filtration_of_mem p _ (valuation_test_family (ι := ι) (φ := Unit) κ i') h_le_1119.le (place_factor_le hθ _) hR).1
      (mem_weight_filtration_of_mem p _ (valuation_test_family (ι := ι) (φ := Unit) κ i') h_le_1119.le (real_place_factor_le k s _) hR).2)
  have hL : (BoundedLatticePairs.atom (SevenIndexConstraint.t (.inr (.inl L)) Finset.univ (period_point_functional k s)) :
      BoundedLatticePairs (SevenIndexConstraint (CompatibleLevelOperators ι κ Unit s) (analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))) = level_lattice_pair κ n L := by
    simp only [level_lattice_pair, L, valuation_test_family_of_pos hs]
  rw [hL] at hE
  have h_loc_6123 := hlo_156 h1 hloc h2 ι κ n s k hι hκ form_nonneg_of_mem hnk h_loc_21703 p z ρ pl x N dp dq hρ hp hN size_le_theta_pow
    factorial_smul_divided_power weight_difference_bound h_le_3337 i'
  have h_loc_2200 : dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N integer_constraint_entry (level_lattice_pair κ n i') ≤ dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N integer_constraint_entry (level_lattice_pair κ n L) := by
    have hsub : valuation_test_family (ι := ι) (φ := Unit) κ i' ⊆ valuation_test_family (ι := ι) (φ := Unit) κ L := by
      rw [show valuation_test_family (ι := ι) (φ := Unit) κ L = Finset.univ from valuation_test_family_of_pos hs]; exact Finset.subset_univ _
    have hc := hloc p (summand_degree ι κ Unit n s) (integer_constraint_entry (.inr (.inl i'))) (integer_constraint_entry (.inr (.inl L)))
      (valuation_test_family (ι := ι) (φ := Unit) κ i') (valuation_test_family (ι := ι) (φ := Unit) κ L) (period_point_functional k s * N)
      (fun l hl j _ => by rw [hyv, witt_evaluation_on_test_family z ρ pl i' L h_loc_23611 l hl]) hsub
    exact Submodule.comap_mono hc
  have integral_finset := h1 p (summand_degree ι κ Unit n s) N integer_constraint_entry (level_lattice_pair κ n L) (level_lattice_pair κ n i') (coordinate_lattice_pair κ n x i')
  have house_zero_2 := integral_finset.2.2.2.2.1 h_loc_2200
  have h_loc_16003 := integral_finset.2.2.2.2.2.1
  have hcard := card_relation_term_le_2 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (RelationTerm (summand_degree ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_le_3947)).trans hN
  have hR := volume_lower_bound_of_card_le (p := p) (dep := summand_degree ι κ Unit n s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hθ h_le_1119 hb
  have hD := padic_height_parameter_bound p (summand_degree ι κ Unit n s) h_le_1119
  have hei_109 : (period_point_functional k s / 2) ^ Fintype.card (RelationTerm (summand_degree ι κ Unit n s)) ≤
      (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (period_point_functional k s * N)) : ℝ) /
        Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_loc_7462 : degree_weight_3 k s (i' : ℕ) / (Pol_100.sz k : ℝ) ≤ degree_weight_3 k s s / (Pol_100.sz k : ℝ) :=
    div_le_div_of_nonneg_right (degree_weight_mono (by simp only [i']; omega)) (size_pos_1 k).le
  linarith

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
