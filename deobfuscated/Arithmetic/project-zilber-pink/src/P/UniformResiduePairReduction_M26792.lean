module
public import P.HouseShearEntryLe_M92911
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.PointModificationImage_M63955
public import P.ConeOfNonnegativeFamily_M90789
public import P.FinitePointModificationCongr_M12300

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace LocalMeasureBounds

open Classical in
theorem finite_modification_of_injective_nodes {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    finite_point_modification p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      finite_point_modification p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have h_le_3720 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, h_le_3720]
    simp
  have key := finite_point_modification_smul (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply finite_point_modification_congr
  intro v wed_100
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 wed_100
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end LocalMeasureBounds

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)
variable {H' k : ℕ} {G : Subgroup residue_coordinate_space} [Fintype G]

theorem uniform_residue_pair_reduction {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : siegel_uniformization_1 (exi_114 (E 0) (E 1))) :
    w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![a, c] E =
      (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n c (T.residue_observable_transform P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.integral_lift_mul_prime hIn hP hn).1.mul ?_
    have h := T.is_unit_transfer_derivation (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.transfer_derivation_bounds P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.residue_observable_transform P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.PrimeIndexedIdealData.residue_observable_transform, hu']
  rw [h2, com_125.Cone.filtration_increments_scale_invariant (w.sys P h7) hc u (siegel_uniformization_1.snd hE)]
  simp only [com_125.FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase, com_125.FlatUltrafilterModel.con_100, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem prime_power_coordinate_bound_1 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : nonnegative_function_family_bound n om)
    {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 (exi_114 (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_loc_2879 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_1440 : ∀ b : Bool × (w.D → Fin H'), T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (hlo_168 : (T.bounded_house_parameters (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).Num_100 P) :
    (T.bounded_house_parameters (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).modulus_error_estimate P (w.A.res P)
        (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E) =
      (w.core P).exi_102 (((k : ℝ) * t).toNNReal⁻¹ •
        (tuple_scalar_extension (P : ℕ) (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G)
          (GeneralPosition_1.theta_level_weight (w.sys P h7) n om (E 0) (T.residue_observable_transform P n (E 1)) t e (w.prime_index_window_1 Y N') G (T.Ari_100 β N' ∘ w.encode_integral_pair β))
          (T.galois_reindex_tuple β hk x)).exi_113 ((0 : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ)))) := by
  set D := T.bounded_house_parameters (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x with h_arg_1973
  set x' := T.galois_reindex_tuple β hk x with hx'
  have h_loc_14536 : P ∈ w.GermExpressionBound := hIn hP
  set c : Fin k → ℤ := fun j => T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β (x' j).1) with hc
  set h_loc_15036 : prime_field_alg_closure P := (((T.exists_integral_lift_of_integer P n).val : ℕ) : prime_field_alg_closure P) with h_loc_13547
  have h_ne_zero_105 : ∀ j, D.exists_factorial_unit_threshold_of_std j = !![1, -T.prime_ideal_extension_step (w.encode_integral_pair β (x' j).1); 0, 1] := fun j => rfl
  have ind_103 : ∀ j, D.prime_ideal_extension_step P j = ((h_loc_15036 * ((c j : ℤ) : prime_field_alg_closure P) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    intro j
    simp [SeparatedUnimodularFamily.prime_ideal_extension_step, h_ne_zero_105, FlatUltrafilterModel.reduce_to_prime_closure, h_loc_14536, T.quartic_height_cast_product hIn hP hn, h_loc_13547, hc]
  have h_loc_8506 : h_loc_15036 ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.integral_lift_mul_prime hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [h_loc_13547, CharP.cast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)] at h0
    have h_loc_21733 : Nat.Coprime (T.exists_integral_lift_of_integer P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd h_loc_21733.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hlo_168.1
    rw [ind_103 a, ind_103 b]
    exact congrArg (fun y : prime_field_alg_closure P => ((h_loc_15036 * y : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) hab
  have h_mem_1036 : ∀ j, GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G (x' j) =
      (((c j : ℤ) : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ))) := by
    intro j
    simp [GeneralPosition_1.residue_projective_point, exists_intermediate_field_with_indep_generators, hc]
  have hu := T.uniform_residue_pair_reduction h7 hIn hP hn hom hom hE
  have h_le_2273 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_loc_2958 : ∀ j, (w.A.res P).F (D.configurations j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : residue_coordinate_space) • finite_coordinate_element (w.A.res P) (w.prime_index_window_1 Y N')) := by
    intro j
    show (w.A.res P).F (((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : residue_coordinate_space).1) = _
    obtain ⟨I, hI⟩ := eventual_residue_model_top (w.prime_index_window_1 Y N')
    have hps : ((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).EventualResidueModel := ⟨I, hI.eval_weighted_homogeneous_scale h_le_2273⟩
    rw [← NormalizedMeasureAction.configuration_map_equivariant _ _ hps, NormalizedMeasureAction.scale _ _ _ hθ.ne' ⟨I, hI⟩, NormalizedMeasureAction.permutation_smul,
      NormalizedMeasureAction.smul_eq_left_mul_matrix]
    rfl
  have exists_det_difference_representation : ∀ l, Setoid.ker (T.Ari_100 β N' l) = Setoid.ker (T.galois_integral_coordinate β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (ring_of_integers_encoding L).injective.eq_iff
  have h_loc_17884 : ∀ l, (w.core P).exi_102 (witt_lift_matrix_condition (w.core P).W' (T.Ari_100 β N' l)) =
      (w.A.res P).F (configuration_space.F (Setoid.ker (T.galois_integral_coordinate β N' l))) := by
    intro l
    have h := Core.map_valuation_matrix_of_loc (w.core P) (T.loc_galois_integral_coordinate β (N' := N') l)
    unfold witt_lift_matrix_condition at h ⊢
    rw [exists_det_difference_representation]
    exact h
  have hpj : ∀ j, D.differential_height_data_of_coordinates_2 j = configuration_space.F (Setoid.ker (T.galois_integral_coordinate β N' (w.encode_integral_pair β (x' j).1))) := fun j => rfl
  have outside_exceptional_primes : (fun j => t.toNNReal • ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E ⊞₂ (w.A.res P).F (D.differential_height_data_of_coordinates_2 j)) ⊞₂
      (w.A.res P).F (D.configurations j))) = fun j => (w.core P).exi_102
        (GeneralPosition_1.theta_level_weight (w.sys P h7) n om (E 0) (T.residue_observable_transform P n (E 1)) t e (w.prime_index_window_1 Y N') G (T.Ari_100 β N' ∘ w.encode_integral_pair β)
          (x' j)) := by
    funext j
    rw [h_loc_2958 j, hu, hpj j, ← h_loc_17884]
    simp only [GeneralPosition_1.theta_level_weight, theta_pair_observable, Core.map_nnreal_smul, Core.map_pair_add, Core.map_smul_residue, map_finite_coordinate_element, Function.comp]
    rfl
  have h_loc_6641 : D.prime_ideal_extension_step P = fun j => ((h_loc_15036 * ((c j : ℤ) : prime_field_alg_closure P) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := funext ind_103
  unfold SeparatedUnimodularFamily.modulus_error_estimate tuple_scalar_extension
  rw [finite_fiber_map_eq_modification, Core.map_nnreal_smul]
  congr 1
  rw [h_loc_6641]
  refine (LocalMeasureBounds.finite_modification_of_injective_nodes (P : ℕ) h_loc_15036 h_loc_8506 (fun j => ((c j : ℤ) : prime_field_alg_closure P)) hinj
    (fun j => t.toNNReal • ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E ⊞₂ (w.A.res P).F (D.differential_height_data_of_coordinates_2 j)) ⊞₂
      (w.A.res P).F (D.configurations j)))).trans ?_
  refine (com_125.point_modification_image (P : ℕ) (fun j => (((c j : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n ![om, om] E ⊞₂ (w.A.res P).F (D.differential_height_data_of_coordinates_2 j)) ⊞₂
      (w.A.res P).F (D.configurations j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).exi_102 (com_125.point_modification_image (P : ℕ)
    (fun j => GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G (x' j)) c h_mem_1036 fun j =>
      GeneralPosition_1.theta_level_weight (w.sys P h7) n om (E 0) (T.residue_observable_transform P n (E 1)) t e (w.prime_index_window_1 Y N') G (T.Ari_100 β N' ∘ w.encode_integral_pair β)
        (x' j))).symm
  rw [map_interpolate_filtration_at_int (w.core P) c hinj]
  exact congrArg (fun z => int_109 (P : ℕ) c z 0) outside_exceptional_primes

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
