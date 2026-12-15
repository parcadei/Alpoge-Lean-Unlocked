import P.FermionicVacuumRelations_M95830
import P.FieldRangeLeOfRatiosGenerate_M19092
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def prime_condition_of_splitting_1 : Prop := prime_splitting_condition_1 → subobject_interval_small_exception_laws
def prime_norm_bound_hypothesis : Prop := log_residue_norm_and_arithmetic_bounds
def index_block_hypothesis : Prop := subobject_interval_small_exception_laws → HeightTransfer_1
def local_prime_model_hypothesis : Prop := prime_local_model_condition
def extension_hypothesis_1 : Prop := number_field_prime_condition_7
def prime_arithmetic_hypothesis_1 : Prop := prime_arithmetic_condition_3
def number_field_prime_compatibility_1 : Prop := number_field_prime_condition_13
def initial_number_field_prime_condition : Prop := number_field_prime_condition_2
def prime_place_bound_of_height_transfer : Prop := subobject_interval_small_exception_laws → HeightTransfer_1 → number_field_prime_condition_7 → prime_place_bound
def weighted_subobject_bound_of_height_transfer : Prop := subobject_interval_small_exception_laws → HeightTransfer_1 → number_field_prime_condition_7 → prime_arithmetic_condition_3 → weighted_subobject_bound
def global_condition : Prop := subobject_interval_small_exception_laws → log_residue_norm_and_arithmetic_bounds → prime_extension_condition_2
def prime_ramification_of_extension : Prop := subobject_interval_small_exception_laws → number_field_prime_condition_7 → prime_extension_condition_2 → prime_ramification_condition_2
def regularity_hypothesis_2 : Prop := subobject_interval_small_exception_laws → HeightTransfer_1 → number_field_prime_condition_7 → number_field_prime_condition_12
def core_condition_3 : Prop := prime_midpoint_lower_bound
def core_comparison_condition_5 : Prop := subobject_interval_small_exception_laws → HeightTransfer_1 → prime_midpoint_lower_bound → orbit_sum_and_distance_bounds
def core_extension_condition_3 : Prop := HeightTransfer_1 → orbit_sum_and_distance_bounds → place_above_prime_condition
def place_midpoint_bound_hypothesis : Prop := place_midpoint_bound
def boundedness_hypothesis_3 : Prop := number_field_prime_condition_7 → prime_arithmetic_condition_3 → finite_set_arithmetic_condition_1
def finite_arithmetic_comparison : Prop := dist_half_smul_le_of_dist_le
def finite_arithmetic_structure : Prop := dyadic_reduction_card_and_interval_bounds
def arithmetic_prime_condition_of_splitting : Prop := prime_splitting_condition_1 → quotient_lift_of_exact_fibre_bounds

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open scoped NumberField BigOperators
open NumberField w_arith.translated_modular_norm

namespace log_residue_norm_and_arithmetic_bounds

variable {F : Type} [Field F] [NumberField F]

theorem log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem max_one_pos (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_max_le_iff_le_exp (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (max_one_pos t)

theorem max_one_mul_le {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (max_one_pos a).le)

theorem height_prod_le_add (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
  refine Real.log_le_log (max_one_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (max_one_mul_le (house_nonneg _))

theorem commutator_size_add_le (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y + 1 := by
  unfold lie_hom_of_commutator
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (max_one_pos _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (max_one_pos _) (max_one_pos _)).ne',
          Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
    _ ≤ _ := by linarith

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := by
  unfold lie_hom_of_commutator
  push_cast
  simp only [house, map_neg, norm_neg]

theorem abs_norm_le_house_pow_finrank (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem log_residue_norm_nonneg (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (log_max_one_nonneg _) (Nat.cast_nonneg _)

theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold log_residue_norm w_arith.derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (max_one_pos _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (abs_norm_le_house_pow_finrank (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem residue_norm_le_order_bound {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : log_residue_norm x ≤ log_residue_norm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold log_residue_norm w_arith.derivation_finset_prod
  refine div_le_div_of_nonneg_right (Real.log_le_log (max_one_pos _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem commutator_height_le (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    lie_hom_of_commutator (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold lie_hom_of_commutator
  rw [log_max_le_iff_le_exp, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem number_field_prime_constant_nonneg : 0 ≤ number_field_prime_constant F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold number_field_prime_constant log_discriminant
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem height_sum_le_add_card {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, lie_hom_of_commutator (f i) ≤ X) : lie_hom_of_commutator (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_max_le_iff_le_exp _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (max_one_pos _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem lie_hom_sum {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, lie_hom_of_commutator (f i) ≤ X) : lie_hom_of_commutator (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, lie_hom_of_commutator (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := commutator_height_le (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [height_prod_le_add (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end log_residue_norm_and_arithmetic_bounds

open log_residue_norm_and_arithmetic_bounds in
theorem number_field_finite_estimate : prime_norm_bound_hypothesis := by
  intro F _ _ x y
  exact ⟨log_residue_norm_nonneg x, log_residue_norm_le x, height_prod_le_add x y, commutator_size_add_le x y, norm_neg_2 x,
    fun hy hxy => residue_norm_le_order_bound hy hxy, fun N X hX hN => commutator_height_le N hX hN,
    number_field_prime_constant_nonneg, fun f X hX hf => ⟨height_sum_le_add_card f hX hf, lie_hom_sum f hf⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

section

open scoped NNReal BigOperators
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem prime_weight_smul {g : Nat.Primes → ℝ} {X : ℝ} (h : prime_weight_threshold_condition g X) {k : ℝ}
    (hk : 0 ≤ k) : prime_weight_threshold_condition (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_weight_condition_mono {g : Nat.Primes → ℝ} {X X' : ℝ} (h : prime_weight_threshold_condition g X) (hX : X ≤ X') :
    prime_weight_threshold_condition g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem polynomial_core_property : index_block_hypothesis := by
  intro mk A n S y y' hy hy'
  obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
  obtain ⟨h_loc_5030, h_arg_12282, h_loc_11471⟩ := hy'
  have hc := S.exists_bihomogeneous_coordinates.nonneg
  have hR : (1 : ℝ) ≤ S.ThetaAdditionLaw := by exact_mod_cast S.one_le
  have hη := S.inv_sq_pos
  obtain ⟨hcol, hdist, hip⟩ := S.exists_bihomogeneous_coordinates.box.box y y' S.ThetaAdditionLaw S.one_le exists_map_of_commuting_action h_loc_5030 ly h_arg_12282
  have padic_field_derivation := A.degree_nonneg_of_rank_zero exists_map_of_commuting_action
  have h_loc_22042 := A.degree_nonneg_of_rank_zero h_loc_5030
  have h_loc_18627 := A.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030)
  have exh_100 : Real.log (2 * S.ThetaAdditionLaw) ≤ 2 * S.ThetaAdditionLaw :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have exists_homogeneous_specialization : S.c₀ * S.ThetaAdditionLaw * Real.log (2 * S.ThetaAdditionLaw) ≤ S.scaled_observable_preserves_invariant_tensors := by
    calc S.c₀ * S.ThetaAdditionLaw * Real.log (2 * S.ThetaAdditionLaw) ≤ S.c₀ * S.ThetaAdditionLaw * (2 * S.ThetaAdditionLaw) := by gcongr
      _ = S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]; ring
  have h_le_406 : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]; positivity
  have hX : prime_weight_threshold_condition (fun ℓ => A.B.homogeneous_gradient_estimate ℓ y y') (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) := prime_weight_condition_mono hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_loc_9582 : 0 < 8 * (S.ThetaAdditionLaw : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ThetaAdditionLaw : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).small_outside_exception hdist (prime_weight_smul hX (k := 8 * S.ThetaAdditionLaw) (by positivity)) h_loc_9582
  have m₃ := (mk S).small_outside_exception hip (prime_weight_smul hX (k := 4 * S.ThetaAdditionLaw) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ThetaAdditionLaw * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors)) / (8 * S.ThetaAdditionLaw * S.η) =
        2 * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ThetaAdditionLaw * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors)) / (4 * S.ThetaAdditionLaw * S.η) =
        2 * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) / S.η := by
      field_simp
    rw [e₈, e₄, SubobjectIntervalQuotient.prime_density_constant, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have trace_bound_of_entry_bounds : S.trdeg_of_independent_coordinate_polynomials ^ 2 = 8 * (S.ThetaAdditionLaw : ℝ) * S.η := Real.sq_sqrt h_loc_9582.le
    have h_le_5602 : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.map_105 P y) (y := A.map_105 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [MetricCone.matrix_family_bilinear_form, MaskedCoefficientBounds.integrality_test_map_residue] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.map_105 P y) (A.map_105 P y') ^ 2 + S.trdeg_of_independent_coordinate_polynomials ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_le_5602]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition

variable {A : MaskedCoefficientBounds} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_same_fiber (S : SubobjectIntervalQuotient A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma paired_residue_bound_le (S : SubobjectIntervalQuotient A n) (c : σ × Fin n → ℝ) :
    map_111 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.parameter_nonneg_4
  have step : map_111 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold map_111
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold sum_100
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_le_472 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_le_472 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_le_472 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_same_fiber S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma derivation_estimate_sq_le (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := paired_residue_bound_le S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.parameter_nonneg_4; positivity
  unfold g_of_lefschetz_and_symmetric_operators
  by_cases h0 : 0 ≤ map_111 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma distance_zero_le_weight_sum (S : SubobjectIntervalQuotient A n) (a : σ × Fin n → ℝ≥0) :
    g_of_lefschetz_and_symmetric_operators S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.parameter_nonneg_4
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : g_of_lefschetz_and_symmetric_operators S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (derivation_estimate_sq_le S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma weighted_distance_self (S : SubobjectIntervalQuotient A n) (a : σ × Fin n → ℝ≥0) : g_of_lefschetz_and_symmetric_operators S a a = 0 := by
  simp [g_of_lefschetz_and_symmetric_operators, map_111]

theorem prime_local_model_condition_holds : local_prime_model_hypothesis := fun S _ _ _ a b =>
  ⟨derivation_estimate_sq_le S a b, distance_zero_le_weight_sum S a, weighted_distance_self S a⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 MetricCone

theorem reduction_hypothesis_holds_3 : prime_place_bound_of_height_transfer := by
  intro h_loc_21951 h_loc_8922 h_loc_11712 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_loc_21951 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.exists_of_small_exception (L.and (L.and hR hR') (h_loc_8922 S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E) ≤ e' := h2.2 E hE
  have lie_bracket_eq_zero_of_ne : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_loc_11712 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, parabolic_automorphism_of_scale, length_condition⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.exists_residue_specialization P).M.F, |isi_100 x - isi_100 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal ((A.exists_residue_specialization P).M.Sub Unit) = 1 := (A.exists_residue_specialization P).mass
  have h_loc_6445 : |isi_100 y - g_of_lefschetz_and_symmetric_operators S a 0| ≤ e := by
    rw [← A.integrality_test_map_residue P y, ← hna]
    exact (key _ _).trans d1
  have h_loc_21451 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.field_range_le_of_ratios_generate w u P E).mul_volume_ball_le_lintegral_of_circle_average = 0 →
      dist (A.map_105 P x) (S.field_range_le_of_ratios_generate w u P E) ≤ c → |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ c := fun x c u hu hx => by
    have t := Mri_100.abs_sub_le_dist_of_normalized h_loc_18941 (A.map_105 P x) (S.field_range_le_of_ratios_generate w u P E)
    rw [A.residue_map_preserves_invariants, hu, sub_zero] at t
    exact t.trans hx
  have h_loc_22616 := h_loc_21451 y e a parabolic_automorphism_of_scale d1
  have h_loc_15922 := h_loc_21451 y' e' b hmb d2
  have exists_eval_growth_lipschitz : dist (A.map_105 P y) (A.map_105 P y') ≤ dist y y' := by
    simpa using (A.dist_map_to_residue_field_le P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_loc_6445, h_loc_22616⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.map_105 P y) (A.map_105 P y') (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have h_loc_16241 := A.pairing_le_residue_pairing P y y'
    rw [Mri_100.bilinear_form_centered (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal), ← length_condition]
    have ist_101 := pairing_sub_profile_bound (A.map_105 P y) (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E)
    have ite_101 := pairing_sub_profile_bound (S.field_range_le_of_ratios_generate w b P E) (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E)
    rw [matrix_family_pairing_comm (S.field_range_le_of_ratios_generate w b P E) (A.map_105 P y), matrix_family_pairing_comm (S.field_range_le_of_ratios_generate w b P E) (S.field_range_le_of_ratios_generate w a P E), hnb] at ite_101
    rw [A.integrality_test_map_residue] at ist_101
    have hg : 0 ≤ g_of_lefschetz_and_symmetric_operators S b 0 := Real.sqrt_nonneg _
    have m1 : isi_100 y * dist (A.map_105 P y') (S.field_range_le_of_ratios_generate w b P E) ≤ e' * isi_100 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (matrix_norm_nonneg _)
    have dot_product_singleton_words : g_of_lefschetz_and_symmetric_operators S b 0 * dist (A.map_105 P y) (S.field_range_le_of_ratios_generate w a P E) ≤ e * g_of_lefschetz_and_symmetric_operators S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have ad_cube_apply_eq_ad_apply : e' * isi_100 y ≤ e' * (g_of_lefschetz_and_symmetric_operators S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_loc_6445).2]) lie_bracket_eq_zero_of_ne
    have height_bound_prod : |y.mul_volume_ball_le_lintegral_of_circle_average * y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul h_loc_22616 h_loc_15922 (abs_nonneg _) ((abs_nonneg _).trans h_loc_22616)
    have derivation_coordinate_eq_sum := abs_le.1 ist_101
    have deriv_eq_sub_base_value := abs_le.1 ite_101
    have tensor_valuation_bound := abs_le.1 height_bound_prod
    rw [abs_le]
    constructor <;> nlinarith [derivation_coordinate_eq_sum.1, derivation_coordinate_eq_sum.2, deriv_eq_sub_base_value.1, deriv_eq_sub_base_value.2, tensor_valuation_bound.1, tensor_valuation_bound.2]
  · have hc : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
      rw [show y.exists_maximal_ideal_of_valuation = y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average) from rfl, A.residue_map_commutes_with_scaling, ← A.residue_map_preserves_invariants P y]
      rfl
    have hz : (S.field_range_le_of_ratios_generate w a P E).exists_maximal_ideal_of_valuation = S.field_range_le_of_ratios_generate w a P E := by
      rw [show (S.field_range_le_of_ratios_generate w a P E).exists_maximal_ideal_of_valuation = (S.field_range_le_of_ratios_generate w a P E).represents_ultralimit_scalar_action (-(S.field_range_le_of_ratios_generate w a P E).mul_volume_ball_le_lintegral_of_circle_average) from rfl, parabolic_automorphism_of_scale,
        neg_zero]
      simp
    rw [← A.integrality_test_map_residue P y.exists_maximal_ideal_of_valuation, hc, ← hna, ← hz]
    exact (key _ _).trans ((Mri_100.dist_normalize_le_of_zero h_loc_18941 _ _).trans d1)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

theorem nonnegative_real_criterion : finite_arithmetic_comparison := by
  intro X _ _ _ y z r e hr hd tendsto_inv_pow_at_top_zero he
  have exi_200 : isi_100 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq_symm_integral, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_eq_symm_integral, gauss_valuation_smul, bilinear_form_smul_left, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - isi_100 y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - isi_100 y), sq_nonneg (e ^ 2 / r)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
