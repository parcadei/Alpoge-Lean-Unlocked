module
public import P.BoxGluingCoordinate_M27275
public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.MapFieldElement_M13273
public import P.ResidueValuationComparison_M93690
public import P.LiftedBasisOfIsUnitDet_M00089
public import P.CongruentUpToUnitCongr_M12171
public import P.ExistsCoefficientLevelEstimate_M43241
public import P.GluingAtSucc_M14801
public import P.OpenSetCoefficientEstimate_M18601
public import P.AevalPreservesCongruence_M00706

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

def derivation_minor_term (r : ℕ) : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1)) := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)

def integer_weight_vector (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def finite_integer_weights (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def indexed_signed_level_realization (r : ℕ) : Sig_100 W.M := (X.sq_box_card_le_pow (-finite_integer_weights r)).map hφ

namespace PrimeMeasure_7

theorem filtration_converges_congr {L : Type} [CompleteValuedLattice L] {x x' : ℕ → Mri_100 L} {y : Mri_100 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : filtration_converges_at_prime p x' y) :
    filtration_converges_at_prime p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem minor_weight_bound {ξ : local_measure_index W (m + 1)} (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (l : Fin (r + 1)) :
    level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (derivation_minor_term ι r) l ((X.padic_value_prime_zpow l).map hφ) := by
  obtain ⟨N, hN, height_linear_forms_le, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (lie_preservation_equations (Fin.valEmbedding k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = lie_preservation_equations (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have int_109 : Function.update (fun k : Fin (r + 1) => exists_valuation_comparison_family ι (lie_preservation_equations (Fin.valEmbedding k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
      (exists_valuation_comparison_family ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (lie_preservation_equations (Fin.valEmbedding k) : weighted_polynomial_submodule_of_lattice_pairs p m))) = derivation_minor_term ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [derivation_minor_term]
    · simp [Function.update_of_ne hk, derivation_minor_term]
  rw [int_109] at hN
  have hNe : N = (X.padic_value_prime_zpow l).map hφ := by
    apply Sig_100.ext
    · rw [height_linear_forms_le, hsum]
      show _ = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.padic_value_prime_zpow (l : ℕ)).up
      rw [X.padic_value_prime_zpow_up]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.padic_value_prime_zpow (l : ℕ)).exi_145
      rw [X.prime_power_component_eq_zeta]
      exact (hX _ (Or.inr (hyp_satisfies_condition _ _))).symm
  exact hNe ▸ hN

theorem residue_matrix_weight_estimate {ξ : local_measure_index W (m + 1)} (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (s : (padic_matrix_set_transform p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    filtration_converges_at_prime p (fun D => unit_action_hom (PrimeDistribution_8.torsion_unit_product (fun l => (X.padic_value_prime_zpow l).map hφ) p D (transform_padic_unit D s) j) •
        ξ (derivation_minor_term ι r) (scalar_step_matrix r (1 : witt_vector_ring p)) a)
      (ξ (derivation_minor_term ι r) (PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : padic_matrix_set_transform p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) 0 = scalar_step_matrix r (1 : witt_vector_ring p) := by
      ext i l
      simp [PrimeDistribution_8.witt_coefficient_matrix]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [PrimeDistribution_8.torsion_unit_product, map_one, one_smul, h0, zero_div]
    exact SquareCornerBounds.exists_root_reflection_matrix _ le_rfl
  | succ j ih =>
    have h_loc_17545 : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have h_loc_9611 := (minor_weight_bound S ι hφ hξ hX ⟨j, h_loc_17545⟩).2
      (PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) j) a (s ^ j)
      (PrimeDistribution_8.lifted_basis_of_unit_scaling ht j)
    have aev_102 : scale_witt_column (⟨j, h_loc_17545⟩ : Fin (r + 1)) (s ^ j)
        (PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) j) =
        PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) (j + 1) := by
      ext i l
      simp only [scale_witt_column, PrimeDistribution_8.witt_coefficient_matrix, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, h_loc_17545⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, h_loc_17545⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [aev_102] at h_loc_9611
    refine filtration_converges_congr ⟨c, hc.mono fun D hD => ?_⟩ h_loc_9611
    have h_loc_20120 : PrimeDistribution_8.torsion_unit_product (fun l => (X.padic_value_prime_zpow l).map hφ) p D (transform_padic_unit D s) (j + 1) =
        ((X.padic_value_prime_zpow j).map hφ).tor p D (transform_padic_unit D (s ^ j)) *
          PrimeDistribution_8.torsion_unit_product (fun l => (X.padic_value_prime_zpow l).map hφ) p D (transform_padic_unit D s) j := by
      simp [PrimeDistribution_8.torsion_unit_product, transform_padic_unit, map_pow]
    rw [h_loc_20120, map_mul, mul_smul]
    exact SquareCornerBounds.smul _ hD

end PrimeMeasure_7

open PrimeMeasure_7 in
theorem witt_lift_affine_relation (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {ξ : local_measure_index W (m + 1)}
    (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) (s : (padic_matrix_set_transform p)ˣ) :
    filtration_converges_at_prime p (fun D => unit_action_hom ((indexed_signed_level_realization hφ (X := X) r).tor p D (transform_padic_unit D s))⁻¹ •
        theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1)
      (ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p))) (exi_102 (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : padic_matrix_set_transform p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := PrimeDistribution_8.exists_coefficient_level_estimate S ι hφ hU hUI ok hX hc
  have h_loc_9928 : induced_element_map hφ y = theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1 := hyΦ
  have hstart : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1 =
      ξ (derivation_minor_term ι r) (scalar_step_matrix r (1 : witt_vector_ring p)) (exi_102 (m + 1) c) :=
    PrimeDistribution_8.residue_valuation_comparison S ι hU hUI hξ hc
  have hfin : ξ (derivation_minor_term ι r) (PrimeDistribution_8.witt_coefficient_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p)) (r + 1))
      (exi_102 (m + 1) c) = ξ (derivation_minor_term ι r) (scalar_step_matrix r (WittVector.teichmuller p (s : padic_matrix_set_transform p))) (exi_102 (m + 1) c) :=
    PrimeDistribution_8.full_scaling_action S ι hξ ht (exi_102 (m + 1) c)
  have hchain := residue_matrix_weight_estimate S ι hφ hξ hX s (exi_102 (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := PrimeDistribution_8.signed_level_neg_torsion X r hy (fun D => transform_padic_unit D s)
  refine filtration_converges_congr ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (square_corner_bounds_map_iff hφ).2 (hD ())
  rw [induced_map_units_smul, induced_map_units_smul, h_loc_9928, map_inv, Sig_100.map_104 _ hφ, PrimeDistribution_8.map_field_element hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem signed_level_block_lift (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) :
    (indexed_signed_level_realization hφ (X := X) r).exi_145 =
        theta_signed_value S (m + 1) (fun i => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 ∧
      (indexed_signed_level_realization hφ (X := X) r).exi_145 = signed_theta_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) := by
  have hdn : (indexed_signed_level_realization hφ (X := X) r).exi_145 = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (finite_integer_weights r)).up := by
    show Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-finite_integer_weights r)).exi_145 = _
    rw [X.character_neg]
    rfl
  have hb : theta_signed_value S (m + 1) (fun i => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U))
      (fun ω α => derivation_minor_term ι r α ω) 0 = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (finite_integer_weights r)).up :=
    PrimeDistribution_8.theta_signed_value_succ S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : signed_theta_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) =
      theta_signed_value S (m + 1) (fun i => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 := by
    unfold signed_theta_value theta_signed_value exists_unique_power_series_lift
    have hUT : (sign_order_data r (m + 1) (recursive_weight_bound U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 (m + 1) (recursive_weight_bound U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, sign_order_data, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [matrix_factor_zero]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem signed_level_realization_apply (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) :
    (indexed_signed_level_realization hφ (X := X) r).up ⊞₂ theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 =
      theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 := by
  have hV : theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    PrimeDistribution_8.theta_signed_value_succ S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0 =
      Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    PrimeDistribution_8.theta_signed_value_succ S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -finite_integer_weights r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [finite_integer_weights, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, box_lift_add X, Fin_101.map_binary_sum]
  rfl

theorem coefficient_level_witt_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) :
    Mri_100.weighted_witt_matrix_condition (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0)
        (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up)
        (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (fun ω α => derivation_minor_term ι r α ω) 1) ∧
      Mri_100.weighted_witt_matrix_condition (theta_signed_value S (m + 1) (bounded_evaluation_span r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term ι r α ω) 0)
        (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.sq_box_card_le_pow (-((r : ℤ) • integer_weight_vector r))).up) (indexed_signed_level_realization hφ (X := X) r).up :=
  PrimeDistribution_8.open_set_coefficient_estimate S ι hφ hU hUI ok hX hc

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
