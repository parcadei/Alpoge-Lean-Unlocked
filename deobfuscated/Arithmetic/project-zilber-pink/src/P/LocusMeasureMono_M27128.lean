module
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.FieldDegreeScaleBound_M80765
public import P.FiniteCoordinateMapBound_M47424
public import P.TraceBoundObservableOfProjection_M48425
public import P.ExistsUniformIndepResiduePair_M16604
public import P.IntegralHeightBoundPos_M41195
public import P.ShiftedCoordinateEscapeBound_M34240
public import P.ScaledQuadrupleEqSub_M38231
public import P.LogCardEquivariantMapsLe_M41919
public import P.DifferentialCoverTransform_M59972
public import P.CardCoordinateExtension_M32419

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ResidueDistribution_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun o ho => h o ho)

theorem frame_matrix_triangle {A B C : characteristic_locus → Prop} (h : ∀ o, A o → B o ∨ C o) : thi_100 A ≤ thi_100 B + thi_100 C := by
  unfold thi_100
  calc IntegralFieldRealization.real {o | A o} ≤ IntegralFieldRealization.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ IntegralFieldRealization.real {o | B o} + IntegralFieldRealization.real {o | C o} := measureReal_union_le _ _

def enlarge_residue_index {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ} {v : ℤ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}
    {I₀ : Finset prime_measure_index} {L L' : characteristic_locus → ℤ} {η η' : ℝ} (M : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) (h : η ≤ η') :
    FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η' :=
  { M with mab_100 := M.mab_100.trans h, valuation_aeval_lt_one_iff_specialize := M.valuation_aeval_lt_one_iff_specialize.trans h, projection_dist_le := M.projection_dist_le.trans h }

theorem cast_val_mul_prime_succ (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem mul_cast_val_mod_prime_pow (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end com_125.Field.Quantitative_1.ResidueDistribution_5

namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)


theorem dyadic_prime_coordinate_estimate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_loc_12612 : Y < (P : ℕ))
    (h_loc_19448 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.extension_set_of_finset ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : w.prime_power_residue_condition_1 P n (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N') E (T.V β N')) (hτ : w.galois_error_bound_1 S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S) :
    Nonempty (FiniteResidueIndex (w.core P).W' n (T.height_estimate_of_quartic_duplication P n (false, u)) (E 0) (T.residue_observable_transform P n (E 1)) (w.prime_index_window_1 Y N')
      (T.Ari_100 β N' (false, u)) (T.Ari_100 β N' (true, u + T.u P)) (w.galois_error_bound S P n Y N')) := by
  classical
  have h_loc_14536 : P ∈ w.GermExpressionBound := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have h_lt_421 : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have h_le_6454 : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have h_lt_45 : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ h_lt_421
  haveI : NeZero c₁ := ⟨h_lt_45.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.is_transcendence_basis_sum_elim β).index_nonempty
  obtain ⟨ρ', h_loc_19442, finite_configuration_data, iN, exists_weight_space_decomposition, h_loc_20523⟩ := GlobalVolume.exists_uniform_indep_residue_pair w β h_loc_14536 n c₁
  obtain ⟨AffineLieMorphism, h_finite_79⟩ : ∃ f : characteristic_locus → 𝓞 L, f = T.galois_integral_coordinate β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, h_le_7039⟩ : ∃ f : characteristic_locus → 𝓞 L, f = T.galois_integral_coordinate β N' (true, u + T.u P) := ⟨_, rfl⟩
  have h_loc_20474 : ∀ (l : Bool × 𝓞 L) (o : characteristic_locus),
      T.galois_integral_coordinate β N' l (exists_countable_compatible_extension (w.prime_index_window_1 Y N') (fin_110 (w.prime_index_window_1 Y N') o)) = T.galois_integral_coordinate β N' l o := by
    intro l o
    exact (ring_of_integers_encoding L).injective (T.projection_family_factors β hY hN l _ o (projection_extension _ _))
  obtain ⟨dyadic_quadratic_valuation_bound, h_le_3771⟩ : ∃ f : 𝓞 L → mem_of_coordinate_extension w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.is_transcendence_basis_sum_elim β).repr z j ∧
      (w.is_transcendence_basis_sum_elim β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (dyadic_quadratic_valuation_bound z) = z := by
    intro z hz
    refine (w.is_transcendence_basis_sum_elim β).ext_elem fun j => ?_
    rw [com_125.Field.repr_lift_apply, h_le_3771]
    simp only [basis_coordinates_mod]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨HermitianLieRepresentation, h_le_1608⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (exists_weight_space_decomposition.symm (dyadic_quadratic_valuation_bound z)).2 := ⟨_, rfl⟩
  have h_loc_4981 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.is_transcendence_basis_sum_elim β).repr z j ∧
      (w.is_transcendence_basis_sum_elim β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → exists_weight_space_decomposition (w.pow_100 P (n + 1) z, HermitianLieRepresentation z) = dyadic_quadratic_valuation_bound z := by
    intro z hz
    have h := h_loc_20523 (exists_weight_space_decomposition.symm (dyadic_quadratic_valuation_bound z)).1 (exists_weight_space_decomposition.symm (dyadic_quadratic_valuation_bound z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, h_le_1608]
    exact Equiv.apply_symm_apply exists_weight_space_decomposition (dyadic_quadratic_valuation_bound z)
  obtain ⟨dec, h_arg_684⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => ring_of_integers_encoding L (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (exists_weight_space_decomposition ar)) := ⟨_, rfl⟩
  have h_loc_11727 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.is_transcendence_basis_sum_elim β).repr z j ∧
      (w.is_transcendence_basis_sum_elim β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.pow_100 P (n + 1) z, HermitianLieRepresentation z) = ring_of_integers_encoding L z := by
    intro z hz
    rw [h_arg_684]
    simp only
    rw [h_loc_4981 z hz, hiv z hz]
  have h_mem_1416 : Function.Injective dec := by
    intro a b h
    rw [h_arg_684] at h
    exact exists_weight_space_decomposition.injective (com_125.Field.adjoint_residual_coordinate_eq (w.is_transcendence_basis_sum_elim β) ((ring_of_integers_encoding L).injective h))
  have h_loc_3602 : ∀ o, w.pow_100 P (n + 1) (Lt o) = w.pow_100 P (n + 1) (AffineLieMorphism o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.pri_110 β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [ResidueDistribution_5.cast_val_mul_prime_succ, h_le_7039, h_finite_79, T.residue_successor_expansion β hIn hP hn, T.residue_successor_expansion β hIn hP hn, T.prime_power_digit_expansion hIn hP hn]
    ring
  obtain ⟨good, hlo_168⟩ : ∃ g : characteristic_locus → Prop, g = fun o => ∀ j,
      (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (AffineLieMorphism o) j ∧ (w.is_transcendence_basis_sum_elim β).repr (AffineLieMorphism o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (Lt o) j ∧ (w.is_transcendence_basis_sum_elim β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, h_loc_3056⟩ : ∃ f : ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.pow_100 P (n + 1) (AffineLieMorphism (exists_countable_compatible_extension _ x)),
        (((T.pri_110 β N' P n (exists_countable_compatible_extension _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        HermitianLieRepresentation (AffineLieMorphism (exists_countable_compatible_extension _ x)), HermitianLieRepresentation (Lt (exists_countable_compatible_extension _ x))) := ⟨_, rfl⟩
  obtain ⟨PairedRepresentationBounds, h_loc_19712⟩ : ∃ G : Set ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))),
      G = {x | good (exists_countable_compatible_extension _ x)} := ⟨_, rfl⟩
  have h_mem_1385 : ∀ x ∈ PairedRepresentationBounds, ∀ j,
      (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (AffineLieMorphism (exists_countable_compatible_extension _ x)) j ∧
        (w.is_transcendence_basis_sum_elim β).repr (AffineLieMorphism (exists_countable_compatible_extension _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (Lt (exists_countable_compatible_extension _ x)) j ∧
        (w.is_transcendence_basis_sum_elim β).repr (Lt (exists_countable_compatible_extension _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [h_loc_19712, Set.mem_setOf_eq, hlo_168] at hx
    exact hx
  have hφ : Set.InjOn φ PairedRepresentationBounds := by
    intro x hx x' hx' h
    have hx1 := h_mem_1385 x hx
    have hx2 := h_mem_1385 x' hx'
    rw [h_loc_3056] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h_loc_2908 : AffineLieMorphism (exists_countable_compatible_extension _ x) = AffineLieMorphism (exists_countable_compatible_extension _ x') := by
      apply (ring_of_integers_encoding L).injective
      rw [← h_loc_11727 _ (fun j => (hx1 j).1), ← h_loc_11727 _ (fun j => (hx2 j).1), h1, h3]
    have h_loc_13268 : Lt (exists_countable_compatible_extension _ x) = Lt (exists_countable_compatible_extension _ x') := by
      apply (ring_of_integers_encoding L).injective
      rw [← h_loc_11727 _ (fun j => (hx1 j).2), ← h_loc_11727 _ (fun j => (hx2 j).2), h_loc_3602, h_loc_3602, h1, h2, h4]
    rw [h_finite_79] at h_loc_2908
    rw [h_le_7039] at h_loc_13268
    have := FieldMeasureNormalization_1.galois_integral_coordinate_eq T β hY hN hP u h_loc_2908 h_loc_13268
    rwa [projection_extension, projection_extension] at this
  obtain ⟨ℓ, h_arg_12439⟩ : ∃ f : ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ℤ,
      f = fun x => ring_of_integers_encoding L (AffineLieMorphism (exists_countable_compatible_extension _ x)) := ⟨_, rfl⟩
  obtain ⟨galois_coordinate_eq, h_arg_14369⟩ : ∃ f : ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) → ℤ,
      f = fun x => ring_of_integers_encoding L (Lt (exists_countable_compatible_extension _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ PairedRepresentationBounds, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [h_arg_12439, h_loc_3056]
    exact (h_loc_11727 _ fun j => (h_mem_1385 x hx j).1).symm
  have h_le_4752 : ∀ x ∈ PairedRepresentationBounds, galois_coordinate_eq x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [h_arg_14369, h_loc_3056]
    simp only
    rw [← h_loc_3602]
    exact (h_loc_11727 _ fun j => (h_mem_1385 x hx j).2).symm
  have h_loc_21602 := ArithmeticMeasure_3.volume_index_eq_size_sq w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr exists_weight_space_decomposition
      rw [Fintype.card_prod, ZMod.card, FlatUltrafilterModel.card_coordinate_extension_1] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, h_loc_21602]
    exact ArithmeticMeasure_3.prime_power_radius_sq_le hd h_le_6454 h_loc_12612 hr hcle
  have arithmetic_valuation_hypothesis_3 := T.prime_power_residue_transfer β hIn hP hn hE
  have h_loc_23810 : siegel_uniformization_1 (exi_114 (E 0) (T.residue_observable_transform P n (E 1))) := by
    have := siegel_uniformization_comp_equiv arithmetic_valuation_hypothesis_3.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have h_loc_1464 : ∀ (i : Fin 2) (o : characteristic_locus),
      T.prime_characteristic_coefficients β N' P n i (exists_countable_compatible_extension (w.prime_index_window_1 Y N') (fin_110 (w.prime_index_window_1 Y N') o)) = T.prime_characteristic_coefficients β N' P n i o :=
    fun i o => apply_extension_projection (T.coefficients_supported_on_prime_window β hY hN i) o
  have h_loc_11213 : thi_100 (fun o => (E 0 o, T.residue_observable_transform P n (E 1) o) ≠
      ((((φ (fin_110 (w.prime_index_window_1 Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.height_estimate_of_quartic_duplication P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (fin_110 (w.prime_index_window_1 Y N') o)).2.1,
        (φ (fin_110 (w.prime_index_window_1 Y N') o)).2.1)) ≤ 2 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' := by
    have h0 := arithmetic_valuation_hypothesis_3.2 0
    have h1 := arithmetic_valuation_hypothesis_3.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ thi_100 (fun o => E 0 o ≠ derivation_residue_set ((P : ℕ) ^ n) (T.prime_characteristic_coefficients β N' P n 0) o) +
          thi_100 (fun o => T.residue_observable_transform P n (E 1) o ≠ derivation_residue_set ((P : ℕ) ^ n) (T.prime_characteristic_coefficients β N' P n 1) o) := by
          apply ResidueDistribution_5.frame_matrix_triangle
          intro o ho
          by_contra eva_108
          push_neg at eva_108
          apply ho
          rw [eva_108.1, eva_108.2, h_loc_3056]
          simp only [derivation_residue_set]
          rw [← h_loc_1464 0 o, ← h_loc_1464 1 o]
          simp only [FlatUltrafilterModel.PrimeIndexedIdealData.prime_characteristic_coefficients, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [h_finite_79, T.residue_successor_expansion β hIn hP hn, ResidueDistribution_5.mul_cast_val_mod_prime_pow]
      _ ≤ LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' + LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' := add_le_add h0 h1
      _ = 2 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' := by ring
  have h_loc_7596 : thi_100 (fun o => fin_110 (w.prime_index_window_1 Y N') o ∉ PairedRepresentationBounds) ≤
      2 * Fintype.card w.D * (2 * (4 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := FieldProductMeasure.quadruple_basis_coefficient_bound T β hY hN h_lt_421 hQ (t := 4 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => FieldMeasureScaling.small_house_integral_estimate T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (ResidueDistribution_5.locus_measure_mono ?_) hb
    intro o ho hg
    apply ho
    rw [h_loc_19712, Set.mem_setOf_eq, hlo_168, h_finite_79, h_le_7039]
    beta_reduce
    rw [h_loc_20474, h_loc_20474]
    exact hg
  have h_loc_6163 : 0 ≤ LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' := by unfold LogarithmicScaleBounds_1.hypersurface_stabilizer_condition; positivity
  have h_le_2088 : 4 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' + 2 * thi_100 (fun o => fin_110 (w.prime_index_window_1 Y N') o ∉ PairedRepresentationBounds) ≤ w.galois_error_bound_1 S P n Y N' := by
    unfold FlatUltrafilterModel.galois_error_bound_1
    push_cast at h_loc_7596 ⊢
    nlinarith [h_loc_7596]
  have hτ' : 4 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' + 2 * thi_100 (fun o => fin_110 (w.prime_index_window_1 Y N') o ∉ PairedRepresentationBounds) ≤ 1 := h_le_2088.trans hτ
  obtain ⟨M⟩ := GeneralPosition_1.finite_coordinate_map_bound (w.core P).W' h_loc_23810 φ hφ hcard ℓ galois_coordinate_eq dec h_mem_1416 hℓ h_le_4752 (T.height_estimate_of_quartic_duplication P n (false, u)) h_loc_6163 h_loc_11213 hτ'
  have hf1 : (fun o => ℓ (fin_110 (w.prime_index_window_1 Y N') o)) = T.Ari_100 β N' (false, u) := by
    funext o
    rw [h_arg_12439, h_finite_79]
    beta_reduce
    rw [h_loc_20474]
    rfl
  have hf2 : (fun o => galois_coordinate_eq (fin_110 (w.prime_index_window_1 Y N') o)) = T.Ari_100 β N' (true, u + T.u P) := by
    funext o
    rw [h_arg_14369, h_le_7039]
    beta_reduce
    rw [h_loc_20474]
    rfl
  rw [hf1, hf2] at M
  refine ⟨ResidueDistribution_5.enlarge_residue_index M ?_⟩
  have hM1 : 1 ≤ w.integral_size_bound Y N' := by
    unfold FlatUltrafilterModel.integral_size_bound
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold FlatUltrafilterModel.galois_error_bound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ArithmeticMeasure_3.int_to_lex_product_mono (by have := frame_weight_nonneg (fun o => fin_110 (w.prime_index_window_1 Y N') o ∉ PairedRepresentationBounds); positivity) h_le_2088
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.prime_index_window_1 Y N') → Fin (SizedAtLeastTwo.size (m : prime_measure_index))))
    linarith
  · rw [h_loc_21602]
    linarith [ArithmeticMeasure_3.log_card_equivariant_maps_le h_le_6454 hM1]

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
