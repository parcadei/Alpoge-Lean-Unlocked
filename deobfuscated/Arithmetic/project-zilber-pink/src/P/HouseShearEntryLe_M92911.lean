module
public import P.GaloisCoordinateApply_M07334
public import P.TraceBoundObservableOfProjection_M48425
public import P.ThetaResidueMeasureData_M54921
public import P.EventualResidueModelMove_M10682
public import P.TwoLeIntegralSizeBound_M65670
public import P.GaloisCoordinateApply_M36487
public import P.IntegralPairShearIdentity_M28575

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)
variable {H' k : ℕ} {G : Subgroup residue_coordinate_space} [Fintype G]

def lift_coordinate_index (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def initial_coordinate_embedding (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.lift_coordinate_index hk i), 1)

theorem house_shear_entry_le {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have bounded_field_representation_one : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have house_zero_2 : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [bounded_field_representation_one, house_zero_2, hneg] <;> push_cast <;> linarith

end FlatUltrafilterModel

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)
variable {H' k : ℕ} {G : Subgroup residue_coordinate_space} [Fintype G]

open Classical in
def galois_reindex_tuple (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.prime_ideal_extension_step (w.encode_integral_pair β (x i).1)) then x else w.initial_coordinate_embedding hk

theorem prime_extension_encoding_injective (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.prime_ideal_extension_step (w.encode_integral_pair β (T.galois_reindex_tuple β hk x i).1)) := by
  unfold galois_reindex_tuple
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.is_transcendence_basis_sum_elim β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.is_transcendence_basis_sum_elim β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.initial_size_pos.ne'
    simp only [initial_coordinate_embedding, lift_coordinate_index, encode_integral_pair, galois_indexed_integer, PrimeIndexedIdealData.prime_ideal_extension_step, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem loc_galois_integral_coordinate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.galois_integral_coordinate β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.loc_auxiliary_coordinate β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.loc_auxiliary_coordinate β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [PrimeIndexedIdealData.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [PrimeIndexedIdealData.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold PrimeIndexedIdealData.galois_integral_coordinate PrimeIndexedIdealData.upper_half_plane_quadruple
  rw [e0, e2]

theorem galois_kernel_distance_le (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    isi_100 (w.W.F (configuration_space.F (Setoid.ker (T.galois_integral_coordinate β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact com_125.Field.Quantitative_1.NumberFieldVolumes.integral_coordinate_sqrt_log_bound T β hY hN l

theorem translated_scale_distance_le {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : residue_coordinate_space) :
    isi_100 (w.W.F (((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact com_125.Field.Quantitative_1.NumberFieldVolumes.moved_scale_sqrt_log_bound w hY hN hθ hθ₁ g

theorem translated_scale_residue_model {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : residue_coordinate_space) :
    (((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).move g.1).EventualResidueModel := by
  exact com_125.PrimePlaceMeasure_2.eventual_residue_model_move Y (w.integral_size_bound Y N') hθ g

def bounded_house_parameters (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_loc_2879 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_1440 : ∀ b : Bool × (w.D → Fin H'), T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    SeparatedUnimodularFamily w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  exists_factorial_unit_threshold_of_std i := !![1, -T.prime_ideal_extension_step (w.encode_integral_pair β (T.galois_reindex_tuple β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  exists_uniform_weight_relation i j hij h := hij (T.prime_extension_encoding_injective β hD hk x (by simpa [eq_comm] using h))
  norm_embedding_le_mul_height_of_ne_zero v i j := FlatUltrafilterModel.house_shear_entry_le (L := L) (by omega) (h_loc_2879 _) i j
  residue_data_eq := rfl
  differential_height_data_of_coordinates_2 i := configuration_space.F (Setoid.ker (T.galois_integral_coordinate β N' (w.encode_integral_pair β (T.galois_reindex_tuple β hk x i).1)))
  configurations i := ((configuration_space.finite_family_element ⊤ (w.prime_index_window_1 Y N')).eval_weighted_homogeneous_scale θ).move ((T.galois_reindex_tuple β hk x i).2 : residue_coordinate_space).1
  plus i := ⟨eventual_residue_model_of_local (T.loc_galois_integral_coordinate β _), PrimeIndexedIdealData.translated_scale_residue_model (w := w) (Y := Y) (N' := N') hθ _⟩
  exists_uniform_weight_power_bound i := ⟨T.galois_kernel_distance_le β hY hN _, PrimeIndexedIdealData.translated_scale_distance_le (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using h_mem_1440 _

theorem galois_height_error_bound (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y)
    (h2 : 2 * w.extension_set_of_finset * w.card_root_scale Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.galois_degree_bound Y S))) :
    NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact com_125.Field.Quantitative_1.PrimePlaceMeasure_2.denominator_bound_of_height_le T β hc1 hd hζ hS h3 h2 b

theorem galois_coordinate_height_bound (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset)
    (hS : 100 ≤ S) (hc : w.extension_set_of_finset ^ 10 ≤ S) (h3 : 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y)
    (b : Bool × (w.D → Fin (w.galois_degree_bound Y S))) :
    T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0 := by
  exact com_125.Field.Quantitative_1.PrimePlaceMeasure_2.galois_coordinate_height_bound_1 T β hc1 hd hS hc h3 b

theorem galois_house_bound (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_loc_2879 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.prime_ideal_extension_step (w.encode_integral_pair β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_1440 : ∀ b : Bool × (w.D → Fin H'), T.prime_ideal_extension_step (w.encode_integral_pair β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.GeneratedFunctionAlgebra ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.height_estimate_of_quartic_duplication P n (w.encode_integral_pair β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.bounded_house_parameters β N' t θ hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x).Num_100 P ↔
      projective_tuple_condition (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G) (GeneralPosition_1.padic_residue_locus (P : ℕ) N'') (T.galois_reindex_tuple β hk x) := by
  exact com_125.Field.Quantitative_1.FieldIntegration_1.integral_pair_shear_identity (G := G) T β (T.bounded_house_parameters β N' t θ hY hN hD hk hθ hθ₁ h_loc_2879 h_mem_1440 x)
    (T.galois_reindex_tuple β hk x) (fun _ => rfl) hIn hP hn hoff

theorem encoded_pair_residue_locus (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : projective_tuple_condition (GeneralPosition_1.residue_projective_point (P : ℕ) (T.height_estimate_of_quartic_duplication P n ∘ w.encode_integral_pair β) G) (GeneralPosition_1.padic_residue_locus (P : ℕ) N'') x) :
    T.galois_reindex_tuple β hk x = x := by
  unfold galois_reindex_tuple
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, GeneralPosition_1.residue_projective_point, PrimeIndexedIdealData.height_estimate_of_quartic_duplication, hij]

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
