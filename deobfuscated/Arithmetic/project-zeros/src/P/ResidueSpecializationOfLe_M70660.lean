module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.SumSubSuccIco_M90859
public import P.ObservableRelationPrimePowerZeroOne_M31879
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183
public import P.BoundedParameterSetOfLoc_M68071
public import P.SiegelUniformizationCompEquiv_M37323

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance witt_modulus_prime (E : BlowupSequenceOpenCover L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem residue_specialization_of_le (E : BlowupSequenceOpenCover L) {j r q : ℕ} (h : j ≤ r) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (ω : characteristic_locus) (c : E.w.D) :
    E.exists_residue_specialization j X ω c = dist_le_of_rare_residue_error E.P j (E.exists_residue_specialization r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, com_125.Field.basis_coordinates_mod, dist_le_of_rare_residue_error]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def prime_power_projection (E : BlowupSequenceOpenCover L) {r : ℕ} (j : ℕ) (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ j) :=
  fun ω c => dist_le_of_rare_residue_error E.P j (V ω c)

theorem residue_specialization_comp (E : BlowupSequenceOpenCover L) {j r q : ℕ} (h : j ≤ r) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) :
    E.exists_residue_specialization j X = prime_power_projection E j (E.exists_residue_specialization r X) :=
  funext fun ω => funext fun c => residue_specialization_of_le E h X ω c

theorem witt_measure_constant (E : BlowupSequenceOpenCover L) {j r : ℕ} (h : j ≤ r) (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (ω ω' : characteristic_locus) :
    prime_power_projection E j V ω = prime_power_projection E j V ω' ↔ ∀ c, ∀ l < j, admissible_ray_of_local_bounds E.P l (V ω c) = admissible_ray_of_local_bounds E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => PrimeAverages.reduction_eq_iff_digits_eq h

def witt_residue_digits (E : BlowupSequenceOpenCover L) {r : ℕ} (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) : Fin r × E.w.D → characteristic_locus → ZMod E.P :=
  fun a ω => admissible_ray_of_local_bounds E.P (a.1 : ℕ) (V ω a.2)

theorem uniform_residue_coordinates (E : BlowupSequenceOpenCover L) {r : ℕ} {V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)} (hU : siegel_uniformization_1 V) :
    siegel_uniformization_1 fun ω a => witt_residue_digits E V a ω := by
  let f : mem_of_coordinate_extension E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => admissible_ray_of_local_bounds E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' wed_100 => funext fun c => PrimeAverages.eq_of_digits_eq_2 fun i hi => ?_, ?_⟩
    · exact congrFun wed_100 (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, com_125.Field.mem_of_coordinate_extension]
      rw [← pow_mul]
  exact PrimeAverages.uniform_comp_bijective hU hf

theorem entropy_le_log_card_1 (E : BlowupSequenceOpenCover L) {j : ℕ} {Z : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card h).trans (le_of_eq ?_)
  simp only [com_125.Field.mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def residue_index_pairs (E : BlowupSequenceOpenCover L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def weighted_residue_observable (E : BlowupSequenceOpenCover L) {r : ℕ} (σ : ℕ → ℝ) (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V)

theorem scaled_measure_eq_specialization (E : BlowupSequenceOpenCover L) (σ : ℕ → ℝ) {r q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) :
    E.scaled_coordinate_measure σ r X = weighted_residue_observable E σ (E.exists_residue_specialization r X) := by
  unfold BlowupSequenceOpenCover.scaled_coordinate_measure weighted_residue_observable
  refine PrimeAverages.finset_sum_character_congr_1 fun j hj => ?_
  rw [residue_specialization_comp E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem weighted_height_sq_le (E : BlowupSequenceOpenCover L) {r : ℕ} (σ : ℕ → ℝ) {V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : siegel_uniformization_1 V) :
    isi_100 (weighted_residue_observable E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := com_125.Field.Ext.is_dense_of_hypotheses E.w.toExt
  have extended_function_family := uniform_residue_coordinates E hU
  obtain ⟨h_mem_1629, hI⟩ := joint_iff_marginals_and_independence.1 extended_function_family
  have hx : ∀ a, mem_polar_cone_1 (witt_lift_matrix_condition E.w.W (witt_residue_digits E V a)) ∧ bou_100 (witt_residue_digits E V a) (witt_lift_matrix_condition E.w.W (witt_residue_digits E V a)) :=
    fun a => ⟨mem_polar_cone_of_local (h_mem_1629 a).1, bounded_parameter_set_of_loc (h_mem_1629 a).1⟩
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hI hx
  have hF : ∀ j < r, witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V) = prime_power_fiber_scaling_finset_sum (residue_index_pairs E r j) fun a => witt_lift_matrix_condition E.w.W (witt_residue_digits E V a) := by
    intro j hj
    refine valuation_condition_joint_eq_sum extended_function_family _ fun ω ω' => ?_
    rw [witt_measure_constant E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [residue_index_pairs, Finset.mem_filter, Finset.mem_univ, true_and, witt_residue_digits]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (PrimeAverages.box_cone_generated h_loc_5357).prime_power_fiber_scaling_finset_sum fun a _ => hmem a
  have hloc : ∀ j, Loc (prime_power_projection E j V) := fun j => Loc.comp hU.1 (fun v c => dist_le_of_rare_residue_error E.P j (v c))
  have h_loc_24996 : ∀ a b, a ≤ b → b < r → observable_relation (prime_power_projection E (a + 1) V) (prime_power_projection E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (witt_measure_constant E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (witt_measure_constant E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W (prime_power_projection E (a + 1) V)) (witt_lift_matrix_condition E.w.W (prime_power_projection E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [matrix_family_pairing_comm, pairing_eq_entropy_of_observable (hloc (b + 1)) (h_loc_24996 a b hab hb), min_eq_left hab]
      exact entropy_le_log_card_1 E (hloc _)
    · rw [pairing_eq_entropy_of_observable (hloc (a + 1)) (h_loc_24996 b a hab ha), min_eq_right hab]
      exact entropy_le_log_card_1 E (hloc _)
  unfold weighted_residue_observable
  rw [norm_sq_sum_eq_double_sum h_loc_5357 _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W (prime_power_projection E (a + 1) V)) (witt_lift_matrix_condition E.w.W (prime_power_projection E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← sum_diff_mul_min_eq_sum_sq σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
