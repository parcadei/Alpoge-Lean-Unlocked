module
public import P.ThetaResidueMeasureData_M92251
public import P.IntegerResidueLogBound_M96857
public import P.AdjointResidualLtPrimePow_M14505

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {Y N' H' k : ℕ} {G : Subgroup residue_coordinate_space} [Fintype G]

def finite_group_index_embedding (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def reindex_signed_tuple (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (x j).1) then x else finite_group_index_embedding hk

namespace PrimePlaceMeasure_2

theorem radius_le_sqrt_log_product (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem one_le_prime_extension_step (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' y := by
  unfold coprime_plane_polynomial_conditions.prime_ideal_extension_step; split_ifs <;> omega

theorem extension_step_le (Y H' : ℕ) (y : Bool × Fin H') : coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold coprime_plane_polynomial_conditions.prime_ideal_extension_step; split_ifs <;> omega

omit [Fintype G] in
theorem reindex_signed_first (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1) := by
  unfold reindex_signed_tuple
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [finite_group_index_embedding, coprime_plane_polynomial_conditions.prime_ideal_extension_step, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem eventual_residue_model_move (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : residue_coordinate_space) :
    (((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale θ).move g.1).EventualResidueModel :=
  eventual_residue_model_closure.move (eventual_residue_model_closure.scale (eventual_residue_model_top _) (by exact_mod_cast hθ)) g.2

end PrimePlaceMeasure_2

open PrimePlaceMeasure_2 in
def separated_family_of_samples (A : DenseRationalPlaceSystem) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_le_7456 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    SeparatedUnimodularFamily A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  exists_factorial_unit_threshold_of_std j := !![1, -coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  exists_uniform_weight_relation i j hij := by
    intro h
    apply hij
    apply reindex_signed_first Y H' hk x
    simp at h
    show coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x i).1 = coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := one_le_prime_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1
    have h2 := PrimePlaceMeasure_2.extension_step_le Y H' (reindex_signed_tuple Y H' hk x j).1
    have h3 : ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1).natAbs : ℤ) = coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  residue_data_eq := rfl
  differential_height_data_of_coordinates_2 j := configuration_space.F (Setoid.ker (integer_residue_observable Y N' (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1)))
  configurations j := ((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale θ).move ((reindex_signed_tuple Y H' hk x j).2 : residue_coordinate_space).1
  plus j := ⟨eventual_residue_model_of_local (loc_integer_residue_observable _ _ _), eventual_residue_model_move Y N' hθ _⟩
  exists_uniform_weight_power_bound j := by
    have hR := integer_residue_log_bound A.toNormalizedMeasureAction hY hN
    refine ⟨radius_le_sqrt_log_product Y N' (hR.2.1 _), ?_⟩
    have hs : ((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale θ).EventualResidueModel :=
      eventual_residue_model_closure.scale (eventual_residue_model_top _) (by exact_mod_cast hθ)
    have g2 := ((reindex_signed_tuple Y H' hk x j).2 : residue_coordinate_space).2
    show isi_100 (A.F (((configuration_space.finite_family_element ⊤ (prime_index_window Y N')).eval_weighted_homogeneous_scale θ).move ((reindex_signed_tuple Y H' hk x j).2 : residue_coordinate_space).1)) ≤ _
    rw [(NormalizedMeasureAction.eventual_residue_invariants _ (eventual_residue_model_move Y N' hθ _)).2, hs.norm_move g2,
      (eventual_residue_model_top _).norm_scale_1 (by exact_mod_cast hθ), ← (NormalizedMeasureAction.eventual_residue_invariants A.toNormalizedMeasureAction (eventual_residue_model_top _)).2]
    have h0 : 0 ≤ isi_100 (A.F (configuration_space.finite_family_element ⊤ (prime_index_window Y N'))) := dist_nonneg
    refine radius_le_sqrt_log_product Y N' ?_
    calc (θ : ℝ) * isi_100 (A.F (configuration_space.finite_family_element ⊤ (prime_index_window Y N')))
        ≤ 1 * isi_100 (A.F (configuration_space.finite_family_element ⊤ (prime_index_window Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = isi_100 (finite_coordinate_element A.toNormalizedMeasureAction (prime_index_window Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := one_le_prime_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1
    simp
    omega

private theorem matrix_log_entry (A : DenseRationalPlaceSystem) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_le_7456 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (separated_family_of_samples A Y N' H' t θ hY hN h_le_7456 hk ht hθ hθ₁ x).prime_ideal_extension_step P j =
      ((algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
  rw [map_intCast]
  simp [separated_family_of_samples, SeparatedUnimodularFamily.prime_ideal_extension_step]

private theorem projective_residue_condition_iff_injective {P : Nat.Primes} (h_loc_12612 : Y ≤ (P : ℕ)) (h_loc_19448 : (P : ℕ) ≤ Y + H')
    (h_loc_11788 : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (padic_matrix_set_transform (P : ℕ)) c : padic_matrix_set_transform (P : ℕ)) : OnePoint (padic_matrix_set_transform (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (padic_matrix_set_transform (P : ℕ))).injective
  unfold projective_tuple_condition
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, residue_projective_point, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, coprime_plane_polynomial_conditions.prime_extension_not_balanced h_loc_12612 h_loc_19448 h_loc_11788 _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem prime_window_place_estimate (A : DenseRationalPlaceSystem) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_le_7456 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (h_loc_12612 : Y ≤ (P : ℕ)) (h_loc_19448 : (P : ℕ) ≤ Y + H')
    (h_loc_11788 : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (separated_family_of_samples A Y N' H' t θ hY hN h_le_7456 hk ht hθ hθ₁ x).Num_100 P ↔
      projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) (reindex_signed_tuple Y H' hk x) := by
  rw [projective_residue_condition_iff_injective h_loc_12612 h_loc_19448 h_loc_11788]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) c : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
  have hf : (separated_family_of_samples A Y N' H' t θ hY hN h_le_7456 hk ht hθ hθ₁ x).prime_ideal_extension_step P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) c : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
        ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (reindex_signed_tuple Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => matrix_log_entry A hY hN h_le_7456 hk ht hθ hθ₁ x P j
  unfold SeparatedUnimodularFamily.Num_100
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P) c : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem reindex_signed_eq_self {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) x) : reindex_signed_tuple Y H' hk x = x := by
  unfold reindex_signed_tuple
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, residue_projective_point, hij]

open Classical in
theorem card_bad_projective_tuples [NeZero H'] {P : Nat.Primes} (h_le_7456 : H' ≤ Y) (hk : k ≤ H') (h_loc_12612 : Y ≤ (P : ℕ))
    (h_loc_19448 : (P : ℕ) ≤ Y + H') (h_loc_11788 : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set CoprimeTripleSequence : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with h_loc_24408
  have h_mem_1268 : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ projective_tuple_condition (residue_projective_point (P : ℕ) Y H' G) (padic_residue_locus (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => CoprimeTripleSequence (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, projective_residue_condition_iff_injective h_loc_12612 h_loc_19448 h_loc_11788, h_loc_24408]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => CoprimeTripleSequence (fun i => (x i).1)).card =
      (Finset.univ.filter CoprimeTripleSequence).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun norm_bound_operator_action i => (norm_bound_operator_action.1 i, norm_bound_operator_action.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro norm_bound_operator_action hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro norm_bound_operator_action _
      rfl
  have h_loc_6257 : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [h_mem_1268, hcard, h_loc_6257]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert coprime_plane_polynomial_conditions.exists_injective_residue_lift (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end com_125
