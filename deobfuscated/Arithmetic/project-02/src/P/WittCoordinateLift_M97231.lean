import P.ContainsSpecialLinear_M35730

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100

open Set Filter Topology Metric
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

namespace differentiation_integral

open Genus_1 (FixedPairDecomposition exists_unit_multiplier_extension absolute_polynomial_bound)
open ArithmeticProducts (Bou_101)
open ConePolynomialSystem (DifferentialExactnessHypotheses weight_pairing_of_twisted_conjugacy)
open scoped LaurentSeries Matrix

def derivation_coordinate_valuation (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def exists_uniform_residue_bound {g : ℕ} (C : FixedPairDecomposition ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem indicator_residue_shift {g : ℕ} (C : FixedPairDecomposition ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (weight_pairing_of_twisted_conjugacy C a).coeff ((l : ℤ) - 1) = exists_uniform_residue_bound C (localized_indicator_weight_sub_eq C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, weight_pairing_of_twisted_conjugacy, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem exists_dual_tangent_expansion (intermediate_field_matrix_2 : Bou_101) {g : ℕ} (C : FixedPairDecomposition ℂ g) (hC : C.theta_value_entry_nonvanishing) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * exists_uniform_residue_bound C q l = 0 := by
  have h := (intermediate_field_matrix_2 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [exists_uniform_residue_bound, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem ordered_family_iso_trans (h_le_3895 : Genus_1.mv_polynomial_absolute_value_condition_2) {g : ℕ} {C C' C'' : FixedPairDecomposition ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.OrderedFamilyIso C' μ Φ) (h2 : C'.OrderedFamilyIso C'' ν Ψ) :
    C.OrderedFamilyIso C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((h_le_3895 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem ordered_family_iso_symm (h_le_3895 : Genus_1.mv_polynomial_absolute_value_condition_2) {g : ℕ} {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.OrderedFamilyIso C' μ Φ) : C'.OrderedFamilyIso C μ⁻¹ Φ.symm := by
  refine ⟨(((h_le_3895 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem gap_coeff_eq_zero (intermediate_field_matrix_2 : Bou_101) {g : ℕ} (C : FixedPairDecomposition ℂ g) (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (h_loc_213 : k ∈ C.card_mul_error_le) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (intermediate_field_matrix_2 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j h_loc_213]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [FixedPairDecomposition.c]
    rw [this, hE j _ (by omega)]; simp


theorem indicator_image_and_injective (local_measure_eq : DifferentialExactnessHypotheses) {g : ℕ} (C : FixedPairDecomposition ℂ g) (hC : C.theta_value_entry_nonvanishing) :
    C.card_mul_error_le = Finset.univ.image (localized_indicator_weight_sub_eq C) ∧ Function.Injective (localized_indicator_weight_sub_eq C) := by
  obtain ⟨-, hmono, hrange⟩ := (local_measure_eq g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem interpolation_of_normalized_gap_basis (intermediate_field_matrix_2 : Bou_101) (h_le_3895 : Genus_1.mv_polynomial_absolute_value_condition_2) {g : ℕ} {C C' E : FixedPairDecomposition ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_loc_14091 : C.theta_value_entry_nonvanishing) (hCe : C.BlockNormalForm) (hiso : C.OrderedFamilyIso C' μ Φ)
    (h_loc_24243 : E.theta_value_entry_nonvanishing) (h_loc_18923 : E.BlockNormalForm) (h_loc_16034 : E.ring = C'.ring) : E.card_mul_error_le = C.card_mul_error_le := by
  have hsub : C.card_mul_error_le ⊆ E.card_mul_error_le := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := h_loc_16034 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := h_loc_18923 k (n + k) (by omega)
      simpa [FixedPairDecomposition.c] using this
    have hch := (((h_le_3895 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [h_loc_24243.exists_optimal_coeff_minor k hk' k hk']; simp
    have h0 := gap_coeff_eq_zero intermediate_field_matrix_2 C h_loc_14091 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h_loc_24243.card, h_loc_14091.card])).symm

theorem sum_reindex_of_not_mem_gaps {g : ℕ} (E : FixedPairDecomposition ℂ g) (h_loc_24243 : E.theta_value_entry_nonvanishing) (h_loc_18923 : E.BlockNormalForm) (coordinate_field_condition_reindex : Fin g → ℕ)
    (hG : E.card_mul_error_le = Finset.univ.image coordinate_field_condition_reindex) (hinj : Function.Injective coordinate_field_condition_reindex) (k : ℕ) (hk : k ∉ E.card_mul_error_le)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(coordinate_field_condition_reindex b : ℤ)) * F (coordinate_field_condition_reindex b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.card_mul_error_le then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.card_mul_error_le
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [h_loc_24243.exists_optimal_coeff_minor k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.card_mul_error_le) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := h_loc_18923 k (-(l : ℤ) + k) (by omega)
    simp only [FixedPairDecomposition.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem interpolation_of_gap_reindex (intermediate_field_matrix_2 : Bou_101) {g : ℕ} (E C' : FixedPairDecomposition ℂ g) (h_loc_24243 : E.theta_value_entry_nonvanishing) (h_loc_18923 : E.BlockNormalForm)
    (hC' : C'.theta_value_entry_nonvanishing) (h_loc_16034 : E.ring = C'.ring) (coordinate_field_condition_reindex : Fin g → ℕ)
    (hG : E.card_mul_error_le = Finset.univ.image coordinate_field_condition_reindex) (hinj : Function.Injective coordinate_field_condition_reindex) (k : ℕ) (hk : k ∉ E.card_mul_error_le)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(coordinate_field_condition_reindex b : ℤ)) * (C'.f (coordinate_field_condition_reindex b)).coeff n := by
  have hy : E.f k ∈ C'.ring := h_loc_16034 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_loc_18923 k (n + k) (by omega)
    simpa [FixedPairDecomposition.c] using this
  have h := (intermediate_field_matrix_2 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact sum_reindex_of_not_mem_gaps E h_loc_24243 h_loc_18923 coordinate_field_condition_reindex hG hinj k hk _

theorem residue_add_gap_coeff_sum_eq_zero (intermediate_field_matrix_2 : Bou_101) {g : ℕ} (E C' : FixedPairDecomposition ℂ g) (h_loc_24243 : E.theta_value_entry_nonvanishing) (h_loc_18923 : E.BlockNormalForm)
    (hC' : C'.theta_value_entry_nonvanishing) (h_loc_16034 : E.ring = C'.ring) (coordinate_field_condition_reindex : Fin g → ℕ)
    (hG : E.card_mul_error_le = Finset.univ.image coordinate_field_condition_reindex) (hinj : Function.Injective coordinate_field_condition_reindex) (k : ℕ) (hk : k ∉ E.card_mul_error_le)
    (q : ℕ) : exists_uniform_residue_bound C' q k + ∑ b, (E.f k).coeff (-(coordinate_field_condition_reindex b : ℤ)) * exists_uniform_residue_bound C' q (coordinate_field_condition_reindex b) = 0 := by
  have hy : E.f k ∈ C'.ring := h_loc_16034 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := h_loc_18923 k (n + k) (by omega)
    simpa [FixedPairDecomposition.c] using this
  rw [← sum_reindex_of_not_mem_gaps E h_loc_24243 h_loc_18923 coordinate_field_condition_reindex hG hinj k hk]
  exact exists_dual_tangent_expansion intermediate_field_matrix_2 C' hC' _ hy k hyk q

theorem interpolation_bound_of_height (intermediate_field_matrix_2 : Bou_101) (local_measure_eq : DifferentialExactnessHypotheses) {g : ℕ} (E C' : FixedPairDecomposition ℂ g) (h_loc_24243 : E.theta_value_entry_nonvanishing)
    (h_loc_18923 : E.BlockNormalForm) (hC' : C'.theta_value_entry_nonvanishing) (h_loc_16034 : E.ring = C'.ring) (coordinate_field_condition_reindex : Fin g → ℕ)
    (hG : E.card_mul_error_le = Finset.univ.image coordinate_field_condition_reindex) (hinj : Function.Injective coordinate_field_condition_reindex) :
    (Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) (coordinate_field_condition_reindex b)).det ≠ 0 := by
  intro dif_105
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 dif_105
  set ω : ℕ → ℂ := fun l => ∑ a, c a * exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) l with hω
  have h_loc_17089 : ∀ b, ω (coordinate_field_condition_reindex b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have h_loc_968 : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.card_mul_error_le
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact h_loc_17089 b
    · have h := fun a => residue_add_gap_coeff_sum_eq_zero intermediate_field_matrix_2 E C' h_loc_24243 h_loc_18923 hC' h_loc_16034 coordinate_field_condition_reindex hG hinj l hl (localized_indicator_weight_sub_eq C' a)
      have hsum : ∑ a, c a * (exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) l +
          ∑ b, (E.f l).coeff (-(coordinate_field_condition_reindex b : ℤ)) * exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) (coordinate_field_condition_reindex b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) l +
          ∑ b, (E.f l).coeff (-(coordinate_field_condition_reindex b : ℤ)) * exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) (coordinate_field_condition_reindex b))) =
          ω l + ∑ b, (E.f l).coeff (-(coordinate_field_condition_reindex b : ℤ)) * ω (coordinate_field_condition_reindex b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [h_loc_17089] using hsum
  apply hc0
  funext a'
  have weight_difference_bound : localized_indicator_weight_sub_eq C' a' ∈ C'.card_mul_error_le := by
    rw [(indicator_image_and_injective local_measure_eq C' hC').1]; simp
  have := h_loc_968 (localized_indicator_weight_sub_eq C' a')
  simp only [hω, exists_uniform_residue_bound, hC'.zero _ weight_difference_bound, HahnSeries.coeff_zero, sub_zero] at this
  have h_inj_67 := (indicator_image_and_injective local_measure_eq C' hC').2
  simpa [h_inj_67.eq_iff, eq_comm] using this


theorem exi_109 (intermediate_field_matrix_2 : Bou_101) (local_measure_eq : DifferentialExactnessHypotheses) (h_le_3895 : Genus_1.mv_polynomial_absolute_value_condition_2) (h_loc_13483 : exists_unit_multiplier_extension)
    (h_loc_12207 : absolute_polynomial_bound) {g : ℕ} {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h_loc_14091 : C.theta_value_entry_nonvanishing) (hCe : C.BlockNormalForm) (hiso : C.OrderedFamilyIso C' μ Φ) (h_loc_10454 : C'.theta_value_entry_nonvanishing)
    (q coordinate_field_condition_reindex : Fin g → ℕ) (G : Finset ℕ) (hq : localized_indicator_weight_sub_eq C' = q) (hp : localized_indicator_weight_sub_eq C = coordinate_field_condition_reindex) (h_loc_10555 : C.card_mul_error_le = G) :
    ∃ dif_105 : (Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (q a) (coordinate_field_condition_reindex b)).det ≠ 0,
      ∃ (E : FixedPairDecomposition ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.theta_value_entry_nonvanishing ∧ E.BlockNormalForm ∧ E.card_mul_error_le = G ∧
        C'.OrderedFamilyIso E (Units.mk0 _ dif_105) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ dif_105 ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (q a) (coordinate_field_condition_reindex b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (q a) (coordinate_field_condition_reindex b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (q a) (coordinate_field_condition_reindex b)).adjugate *ᵥ
              fun a => exists_uniform_residue_bound C' (q a) k) b * (C'.f (coordinate_field_condition_reindex b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp h_loc_10555
  obtain ⟨inverse_matrix_relations, h_arg_3031, h_arg_14545, h_arg_7388⟩ := (h_loc_13483 ℂ g C' 1 h_loc_10454).2.1 AlgEquiv.refl (h_le_3895 ℂ).1
  have h_loc_16034 : inverse_matrix_relations.ring = C'.ring := by
    rw [← h_arg_7388.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have h_loc_11985 := interpolation_of_normalized_gap_basis intermediate_field_matrix_2 h_le_3895 h_loc_14091 hCe hiso h_arg_3031 h_arg_14545 h_loc_16034
  obtain ⟨h_ne_zero_631, hinj⟩ := indicator_image_and_injective local_measure_eq C h_loc_14091
  have hG : inverse_matrix_relations.card_mul_error_le = Finset.univ.image (localized_indicator_weight_sub_eq C) := h_loc_11985.trans h_ne_zero_631
  have dif_105 := interpolation_bound_of_height intermediate_field_matrix_2 local_measure_eq inverse_matrix_relations C' h_arg_3031 h_arg_14545 h_loc_10454 h_loc_16034 (localized_indicator_weight_sub_eq C) hG hinj
  set M := Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) (localized_indicator_weight_sub_eq C b) with h_arg_5284
  obtain ⟨E, h_arg_11358, h_loc_24243, aev_102, h_loc_20725, h_arg_14417, -, -, hex⟩ := (h_loc_12207 ℂ g inverse_matrix_relations h_arg_3031).2.2.2.2.1 (Units.mk0 _ dif_105)
  have h_loc_14749 := ordered_family_iso_trans h_le_3895 h_arg_7388 h_loc_20725
  rw [one_mul] at h_loc_14749
  refine ⟨dif_105, E, _, h_loc_24243, hex h_arg_14545, aev_102.1.trans h_loc_11985, h_loc_14749, fun y n => h_arg_14417 y n,
    ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [aev_102.2, FixedPairDecomposition.c, h_arg_3031.zero k (h_loc_11985 ▸ hk)]
    simp
  · intro k w hw
    rw [aev_102.2, h_arg_14545 k w hw, mul_zero]
  · intro k hk
    rw [aev_102.2, FixedPairDecomposition.c]
    have := h_arg_3031.exists_optimal_coeff_minor k (h_loc_11985 ▸ hk) k (h_loc_11985 ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have matrix_comparison_of_local_data : k ∉ inverse_matrix_relations.card_mul_error_le := h_loc_11985 ▸ hk
    set x : Fin g → ℂ := fun b => (inverse_matrix_relations.f k).coeff (-(localized_indicator_weight_sub_eq C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) k with hu
    have h_le_69 : M *ᵥ x = -u := by
      funext a
      have := residue_add_gap_coeff_sum_eq_zero intermediate_field_matrix_2 inverse_matrix_relations C' h_arg_3031 h_arg_14545 h_loc_10454 h_loc_16034 (localized_indicator_weight_sub_eq C) hG hinj k matrix_comparison_of_local_data (localized_indicator_weight_sub_eq C' a)
      simp only [Matrix.mulVec, dotProduct, h_arg_5284, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← h_le_69, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [aev_102.2, FixedPairDecomposition.c, interpolation_of_gap_reindex intermediate_field_matrix_2 inverse_matrix_relations C' h_arg_3031 h_arg_14545 h_loc_10454 h_loc_16034 (localized_indicator_weight_sub_eq C) hG hinj k matrix_comparison_of_local_data]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((inverse_matrix_relations.f k).coeff (-(localized_indicator_weight_sub_eq C b : ℤ)) *
        (C'.f (localized_indicator_weight_sub_eq C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (localized_indicator_weight_sub_eq C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (localized_indicator_weight_sub_eq C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, FixedPairDecomposition.c, Finset.mul_sum]
    ring


theorem indicator_congr_1 {g : ℕ} {C D : FixedPairDecomposition ℂ g} (h : C.card_mul_error_le = D.card_mul_error_le) : localized_indicator_weight_sub_eq C = localized_indicator_weight_sub_eq D := by
  funext a
  simp only [localized_indicator_weight_sub_eq, h]

theorem scaled_minor_formula {g : ℕ} (C' C0 : FixedPairDecomposition ℂ g) (h : ∀ b, 1 ≤ localized_indicator_weight_sub_eq C0 b) :
    row_100 C' C0 = (Matrix.of fun a b : Fin g => exists_uniform_residue_bound C' (localized_indicator_weight_sub_eq C' a) (localized_indicator_weight_sub_eq C0 b)).det := by
  unfold row_100
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact indicator_residue_shift C' a _ (h b)

theorem algebra_map_mem_of_abs_le_one {P : Type} (c : ℂ) : (fun _ : P => c) ∈ derivation_coordinate_valuation P := ⟨‖c‖, fun _ => le_rfl⟩

theorem const_sum_smul_mem {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ derivation_coordinate_valuation P) :
    (fun p => ∑ i ∈ s, f i p) ∈ derivation_coordinate_valuation P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem prod_mem_coordinate_valuation {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ derivation_coordinate_valuation P) :
    (fun p => ∏ i ∈ s, f i p) ∈ derivation_coordinate_valuation P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem det_mem_coordinate_valuation {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ derivation_coordinate_valuation P) : (fun p => (M p).det) ∈ derivation_coordinate_valuation P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact const_sum_smul_mem _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (derivation_coordinate_valuation P).mul_mem (algebra_map_mem_of_abs_le_one _) (prod_mem_coordinate_valuation _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem adjugate_entry_mem {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ derivation_coordinate_valuation P) (i j : n) : (fun p => (M p).adjugate i j) ∈ derivation_coordinate_valuation P := by
  simp only [Matrix.adjugate_apply]
  apply det_mem_coordinate_valuation
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact algebra_map_mem_of_abs_le_one _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev WittCoordinateLift (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

theorem generating_point_derivation {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    value_1 p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold value_1
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem exists_integral_generators {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem value_map_of_derivation_compatibility {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (value_1 p y) = value_1 (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := exists_integral_generators y
  rw [generating_point_derivation p y k hk, generating_point_derivation _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem value_eq_of_coeff_twist {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    value_1 (fun l => (d : ℂ) ^ l * p l) (Ψ y) = value_1 p y := by
  unfold value_1
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem ordered_iso_scale_comp (hPL : ResidueMetricCompatibility) {g : ℕ} {C C' E : FixedPairDecomposition ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h_loc_10454 : C'.theta_value_entry_nonvanishing) (h_loc_24243 : E.theta_value_entry_nonvanishing) (hiso : C.OrderedFamilyIso C' μ Φ)
    (h_loc_14749 : C'.OrderedFamilyIso E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : DifferentialGenericPoint C' p') (hrel : ∀ j, p j = value_1 p' (Φ (C.f j))) :
    ∃ q, DifferentialGenericPoint E q ∧ (∀ j, p j = value_1 q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = value_1 (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' h_loc_10454).2 p' hp').2.2.2.2.2 E d Ψ h_loc_24243 h_loc_14749
  obtain ⟨q, ⟨hq, h_arg_1279⟩, -⟩ := hL.1
  have szp_100 := hL.2 q hq h_arg_1279
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply szp_100
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← h_loc_14749.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have h_loc_11675 : Ψ y = E.f k := hyk
    have h1 : q k = value_1 q (E.f k) := (((hPL ℂ g E h_loc_24243).2 q hq).2.1 k).symm
    rw [h1, ← h_loc_11675, ← szp_100 y hy, value_eq_of_coeff_twist y (hΨ y)]

theorem pointwise_series_compatibility {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : FixedPairDecomposition S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, DifferentialGenericPoint (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : DifferentialGenericPoint C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have h_loc_4894 : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (value_1 q (C₀.f a * C₀.f b))
    rw [value_map_of_derivation_compatibility, h_loc_4894, hq, hq, h, map_mul']
    rfl


theorem prime_specialization_of_uniformizer (e : ArithmeticProductHypotheses) : matrix_image_polynomial_specialization_condition := by
  intro g n M M' μ r i j hg hr hdiff extended_function_family exi_115
  have intermediate_field_matrix_2 := e.blocks.bounded_height_interpolation
  have h_le_3895 := e.blocks.submodule_eq_2
  have local_measure_eq := e.structural_condition_14
  have hPL := e.points
  have h_cont_103 : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).toFixedPairDecomposition.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have h_loc_12256 : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have h_mem_1510 : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).toFixedPairDecomposition.card_mul_error_le = (M' 0).toFixedPairDecomposition.card_mul_error_le ∧ (M' s).toFixedPairDecomposition.theta_value_entry_nonvanishing :=
    fun s hs => ⟨(extended_function_family s hs).1, (extended_function_family s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 exi_115
  set ε := min ε₁ (r / 2) with h_arg_3884
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).IsForm_1 (M 0).card_mul_error_le ∧
      ∃ Φ, (M s).OrderedFamilyIso (M' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have h_lt_963 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have h_mem_1112 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (M 0).toFixedPairDecomposition.card_mul_error_le with h_loc_7129
  set q := localized_indicator_weight_sub_eq (M' 0).toFixedPairDecomposition with h_arg_1052
  set coordinate_field_condition_reindex := localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition with h_arg_14315
  have h_le_5190 : ∀ b, 1 ≤ coordinate_field_condition_reindex b := by
    obtain ⟨⟨⟨wed_100, -, -, hg0⟩, -⟩, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings _ hs0.1 hs0.2
    intro b
    have hmem : localized_indicator_weight_sub_eq (M ((ε / 2 : ℝ) : ℂ)).toFixedPairDecomposition b ∈ (M ((ε / 2 : ℝ) : ℂ)).toFixedPairDecomposition.card_mul_error_le := by
      rw [(indicator_image_and_injective local_measure_eq _ wed_100).1]; simp
    rw [indicator_congr_1 hg0] at hmem
    exact (wed_100.range _ hmem).1
  have h_loc_8800 : ∀ s ∈ ball (0 : ℂ) r,
      row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition =
        (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' s).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det := by
    intro s hs
    rw [scaled_minor_formula _ _ h_le_5190, indicator_congr_1 (h_mem_1510 s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : WittCoordinateLift ε => (M' p.1).toFixedPairDecomposition.c l w) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).toFixedPairDecomposition.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (h_cont_103 l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_mem_1112 _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : WittCoordinateLift ε => (M' p.1).val i l) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (h_loc_12256 l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (h_mem_1112 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : WittCoordinateLift ε => ((M' p.1).toFixedPairDecomposition.f l).coeff w) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) := by
    intro l w
    have : (fun p : WittCoordinateLift ε => ((M' p.1).toFixedPairDecomposition.f l).coeff w) =
        fun p => (M' p.1).toFixedPairDecomposition.c l (w + l) := by
      funext p; simp [FixedPairDecomposition.c]
    rw [this]
    exact hcb _ _
  have h_loc_20421 : ∀ (q' l : ℕ), (fun p : WittCoordinateLift ε => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition q' l) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) :=
    fun q' l => (derivation_coordinate_valuation _).sub_mem (algebra_map_mem_of_abs_le_one _) (hcf _ _)
  have : Nonempty (WittCoordinateLift ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : WittCoordinateLift ε,
      ∃ dif_105 : (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det ≠ 0,
      ∃ (E : FixedPairDecomposition ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (coordinate_lift_mul_vec : ℕ → ℂ), E.theta_value_entry_nonvanishing ∧ E.BlockNormalForm ∧ E.card_mul_error_le = G ∧
        (M p.1).toFixedPairDecomposition.OrderedFamilyIso E (μ p.1 * Units.mk0 _ dif_105) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det ^ (m + 1) *
            (M' p.1).toFixedPairDecomposition.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).adjugate *ᵥ
              fun a => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) k) b *
                ((M' p.1).toFixedPairDecomposition.f (coordinate_field_condition_reindex b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        DifferentialGenericPoint E coordinate_lift_mul_vec ∧ (∀ j, (M p.1).val i j = value_1 coordinate_lift_mul_vec (Ψ ((M p.1).toFixedPairDecomposition.f j))) ∧
        ∀ k, coordinate_lift_mul_vec k = value_1 (fun l =>
          ((Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨h_loc_14091, hCe, -, h_mem_990⟩, -⟩, Φ, hΦ⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings p.1 p.2.1 p.2.2
    have hM' := extended_function_family p.1 (h_lt_963 _ p.2.1)
    obtain ⟨dif_105, E, h_loc_7724, h_loc_24243, h_loc_18923, h_le_943, h_loc_19058, h_le_3072, h1, h2, h3, h4⟩ :=
      exi_109 intermediate_field_matrix_2 local_measure_eq h_le_3895 e.blocks.finite_integer_condition_3 e.blocks.core_identity_2 h_loc_14091 hCe hΦ.1 hM'.2.1 q coordinate_field_condition_reindex G
        (indicator_congr_1 hM'.1) (indicator_congr_1 h_mem_990) h_mem_990
    obtain ⟨coordinate_lift_mul_vec, hqv, hrel, complex_function_pairing⟩ := ordered_iso_scale_comp hPL hM'.2.1 h_loc_24243 hΦ.1 h_loc_19058 h_le_3072 _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨dif_105, E, Φ.trans h_loc_7724, coordinate_lift_mul_vec, h_loc_24243, h_loc_18923, h_le_943, ordered_family_iso_trans h_le_3895 hΦ.1 h_loc_19058, h1, h2, h3, h4, hqv,
      hrel, complex_function_pairing⟩
  choose dif_105 E Ψ coordinate_lift_mul_vec hE using hP
  have h_loc_21243 : ∀ a b, (fun p : WittCoordinateLift ε =>
      (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)) a b) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) :=
    fun a b => h_loc_20421 _ _
  have hdm := det_mem_coordinate_valuation _ h_loc_21243
  have h_loc_15280 : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact algebra_map_mem_of_abs_le_one 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact algebra_map_mem_of_abs_le_one 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact algebra_map_mem_of_abs_le_one 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (derivation_coordinate_valuation _).sub_mem ((derivation_coordinate_valuation _).mul_mem ((derivation_coordinate_valuation _).pow_mem hdm _) (hcb _ _))
        ((derivation_coordinate_valuation _).mul_mem ((derivation_coordinate_valuation _).pow_mem hdm _) (const_sum_smul_mem _ _ fun b _ =>
          (derivation_coordinate_valuation _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact const_sum_smul_mem _ _ fun a _ => (derivation_coordinate_valuation _).mul_mem (adjugate_entry_mem _ h_loc_21243 _ _) (h_loc_20421 _ _)
  have h_mem_1694 : ∀ k, (fun p : WittCoordinateLift ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det ^ l *
        (M' p.1).val i l)) ∈ derivation_coordinate_valuation (WittCoordinateLift ε) :=
    fun k => const_sum_smul_mem _ _ fun l _ =>
      (derivation_coordinate_valuation _).mul_mem (h_loc_15280 _ _) ((derivation_coordinate_valuation _).mul_mem ((derivation_coordinate_valuation _).pow_mem hdm _) (hvb l))
  let rational_matrix_to_real_1 : ℕ → derivation_coordinate_valuation (WittCoordinateLift ε) := fun k => ⟨_, h_mem_1694 k⟩
  have h_monic_15 : ∀ p k, (rational_matrix_to_real_1 k : WittCoordinateLift ε → ℂ) p = coordinate_lift_mul_vec p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, generating_point_derivation _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [FixedPairDecomposition.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [FixedPairDecomposition.c] using this
  obtain ⟨C₀, h_loc_21256, is_unit_of_matrix_base_change⟩ := e.blocks.family g (WittCoordinateLift ε) (derivation_coordinate_valuation _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) h_loc_15280
  have parabolic_automorphism_and_mul_inv : ∀ (D : FixedPairDecomposition (derivation_coordinate_valuation (WittCoordinateLift ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (derivation_coordinate_valuation _).val.toRingHom)).c k w =
        (D.c k w : WittCoordinateLift ε → ℂ) p := fun _ _ _ _ => rfl
  have h_loc_21172 : C₀.BlockNormalForm := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← is_unit_of_matrix_base_change p, parabolic_automorphism_and_mul_inv] at this
    simpa using this
  have eval2_smul_of_is_homogeneous : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_loc_647 : IsUnit (small g : derivation_coordinate_valuation (WittCoordinateLift ε)) := by
    rw [← map_natCast (algebraMap ℂ (derivation_coordinate_valuation (WittCoordinateLift ε)))]
    exact (IsUnit.mk0 _ eval2_smul_of_is_homogeneous).map _
  have h_loc_9422 : DifferentialGenericPoint C₀ rational_matrix_to_real_1 := pointwise_series_compatibility _ C₀ rational_matrix_to_real_1 coordinate_lift_mul_vec
    (fun p => by rw [is_unit_of_matrix_base_change p]; exact (hE p).2.2.2.2.2.2.2.2.1) h_monic_15
  obtain ⟨-, ⟨b, N, ⟨⟨-, h_loc_15339, h_loc_19305, h_arg_4350, h_arg_8484, -⟩, h_le_7275, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (derivation_coordinate_valuation (WittCoordinateLift ε)) g C₀ hg h_loc_647 h_loc_21256 h_loc_21172
  obtain ⟨residue_comparison_coordinate_transform, ⟨h_loc_6042, h_arg_4115⟩, -⟩ := (((hPL _ g C₀ h_loc_21256).2 rational_matrix_to_real_1 h_loc_9422).2.2.2.2.2 N 1 h_arg_4350 h_loc_15339 h_arg_8484).1
  set z : derivation_coordinate_valuation (WittCoordinateLift ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * residue_comparison_coordinate_transform l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : WittCoordinateLift ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, h_ne_zero_1215⟩ := hs
  have hs0 : s ≠ 0 := h_ne_zero_1215
  set p : WittCoordinateLift ε := ⟨s, hs, hs0⟩ with h_loc_5588
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (derivation_coordinate_valuation (WittCoordinateLift ε)).val.toRingHom with hρ
  obtain ⟨Φ', h_arg_4616, h_arg_10459⟩ := (((h_le_3895 (derivation_coordinate_valuation (WittCoordinateLift ε))).2 1).2 h_arg_4350 h_arg_8484.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.core_identity_2 _ g C₀ h_loc_21256).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 h_arg_4350 Φ' h_loc_15339 h_arg_8484
    h_arg_4616 h_arg_10459
  rw [map_one, is_unit_of_matrix_base_change p] at hI
  obtain ⟨h_arg_6951, -, h_arg_3997, -, -⟩ := (e.blocks.core_identity_2 _ g N h_loc_15339).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨h_loc_14091, hCe, h_le_1542, h_mem_990⟩, -⟩, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings s hs hs0
  have h_loc_24243 : (E p).theta_value_entry_nonvanishing := (hE p).1
  have h_loc_24041 : (M s).toFixedPairDecomposition.OrderedFamilyIso (E p) (μ s * Units.mk0 _ (dif_105 p)) (Ψ p) := (hE p).2.2.2.1
  have h_loc_5482 : DifferentialGenericPoint (E p) (coordinate_lift_mul_vec p) := (hE p).2.2.2.2.2.2.2.2.1
  have h_loc_7140 : ∀ j, (M s).val i j = value_1 (coordinate_lift_mul_vec p) (Ψ p ((M s).toFixedPairDecomposition.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨h_arg_10542, h_arg_8896⟩ := ((hPL _ g N h_loc_15339).2 residue_comparison_coordinate_transform h_loc_6042).2.2.2.2.1 ℂ ρ
  have h_ne_zero_1187 : ∀ k, coordinate_lift_mul_vec p k = value_1 (ρ ∘ residue_comparison_coordinate_transform) (Φ' ((E p).f k)) := by
    intro k
    have h1 : coordinate_lift_mul_vec p k = ρ (rational_matrix_to_real_1 k) := (h_monic_15 p k).symm
    rw [h1, h_arg_4115 k, ← h_arg_8896, ← h_arg_10459, ← is_unit_of_matrix_base_change p]
    rfl
  have szp_100 := (((hPL ℂ g (E p) h_loc_24243).2 (coordinate_lift_mul_vec p) h_loc_5482).2.2.2.2.2 (N.map ρ) 1 Φ' h_arg_6951 hI).2
    (ρ ∘ residue_comparison_coordinate_transform) h_arg_10542 h_ne_zero_1187
  have com_102 : (M s).val i j = value_1 (ρ ∘ residue_comparison_coordinate_transform) (Φ' (Ψ p ((M s).toFixedPairDecomposition.f j))) := by
    rw [h_loc_7140 j]
    apply szp_100
    rw [← h_loc_24041.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := ordered_family_iso_trans h_le_3895 h_loc_24041 hI
  obtain ⟨D, h_arg_13740, h_loc_17076, hDs, h_loc_20039, h_loc_1476, -, h_exists_127, h_loc_18705⟩ :=
    (e.blocks.core_identity_2 ℂ g (M s).toFixedPairDecomposition h_loc_14091).2.2.2.2.1 (μ s * Units.mk0 _ (dif_105 p) * 1)
  have h1 := ordered_family_iso_trans h_le_3895 (ordered_family_iso_symm h_le_3895 h_loc_20039) hchain
  rw [inv_mul_cancel] at h1
  have h_mem_12 : (N.map ρ).card_mul_error_le = D.card_mul_error_le := by
    show N.card_mul_error_le = D.card_mul_error_le
    rw [h_loc_19305, hDs.1, h_mem_990]
    exact (congrArg FixedPairDecomposition.card_mul_error_le (is_unit_of_matrix_base_change p)).trans (hE p).2.2.1
  have h_loc_9999 := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ eval2_smul_of_is_homogeneous) h_loc_17076 (h_loc_18705 hCe)).2.2 (N.map ρ) _
    (h_exists_127 h_le_1542) h_arg_6951 (h_arg_3997 h_le_7275) h_mem_12 h1)
  have h_loc_1929 : ∀ y, Φ' (Ψ p y) = h_arg_13740 y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (h_arg_13740 y)) h_loc_9999.2
    simpa using this
  rw [h_loc_1929] at com_102
  set lam := μ s * Units.mk0 _ (dif_105 p) * 1 with homogeneous_pred
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [com_102, generating_point_derivation _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← h_loc_9999.1]; rfl
      have h_loc_9491 : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).toFixedPairDecomposition.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [FixedPairDecomposition.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, h_loc_9491, h_loc_1476, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [h_loc_1476]
      have := hCe j (m + j) (by omega)
      simp only [FixedPairDecomposition.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' s).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => exists_uniform_residue_bound (M' p.1).toFixedPairDecomposition (q a) (coordinate_field_condition_reindex b)).det := by
      rw [homogeneous_pred, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [h_loc_8800 s (h_lt_963 s hs), ← hlv, hfin]
  exact hB p

end differentiation_integral

theorem differentiation_integral : integral_derivation_condition_1 := by
  exact differentiation_integral.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
