module

public import P.WeightedCoordinateDistanceBound_M25214
public import P.PadicCoefficientPi_M32236
public import P.FinsetSumMemCone_M52545
public import P.FamilyBoundComponent_M47793
public import P.CardCoordinateExtension_M32419

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_specialization_eq_cast_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) :
    E.exists_residue_specialization r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, com_125.Field.basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family]
  rw [Quantitative_1.FlatUltrafilterModel.coordinate_apply E.w]

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

theorem prime_pow_le_modulus (E : BlowupSequenceOpenCover L) {m r q : ℕ} (hq : E.arithmetic_parameter_condition_1 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem card_mul_log_power_le_scale (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h_loc_5708 : SmallRangeSequence E.w E.sc m q) (hq : E.arithmetic_parameter_condition_1 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast prime_pow_le_modulus E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h_loc_5708.2

theorem log_card_equivariant_maps_le (E : BlowupSequenceOpenCover L) {m r q j : ℕ} (hj : j < r) (h_loc_5708 : SmallRangeSequence E.w E.sc m q)
    (hq : E.arithmetic_parameter_condition_1 m (2 * r) q) : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [com_125.Field.mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (card_mul_log_power_le_scale E h_loc_5708 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem weierstrass_bound_of_root_heights (k : ℕ) (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem (4 * k + 20)) {m r q : ℕ} (hq : E.arithmetic_parameter_condition_1 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hW := E.log_terms_le_fractional_powers.1.2
  have h_mem_2083 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := hW.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) h_mem_2083
  have h_le_3126 : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have h_le_1780 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ pol_110) h_le_3126
  have h_le_468 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simp only [BlowupSequenceOpenCover.Υ]
    push_cast
    nlinarith
  have h_le_5802 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have h_le_7967 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have h_le_6670 : (1 : ℝ) ≤ E.Υ := h_le_1780.trans h_le_468
  have h_le_3490 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (h_le_3126.trans h_le_468).trans (le_self_pow₀ h_le_6670 (by norm_num))
  have tan_101 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ tan_101]
  have h_mem_894 : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ h_mem_894]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have integral_base_eq : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ pol_110 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans h_le_5802
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left integral_base_eq (mul_pos h_le_7967 h_mem_894).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem height_le_of_sum_bounds (k : ℕ) (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (prime_bound_le : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_le_5802 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_loc_4851 : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_861 : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right pol_110 (sq_nonneg (E.A : ℝ))]
    · positivity
  have h_mem_2306 : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have valuation_test_element : 0 ≤ (E.A : ℝ) * δ := mul_nonneg h_ne_zero_861 prime_bound_le
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have h_mem_1604 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have h_lt_1098 : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [h_loc_4851]
  have h_le_2485 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) h_le_5802 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h_lt_1098]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have spe_100 : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [h_le_2485, mul_le_mul_of_nonneg_left h_le_2485 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem weighted_log_prime_bound (E : BlowupSequenceOpenCover L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (h_loc_5708 : SmallRangeSequence E.w E.sc m q) (hq : E.arithmetic_parameter_condition_1 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h_le_2771 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ h_le_2771 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := card_mul_log_power_le_scale E h_loc_5708 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem small_range_parameter_bound : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * r) q →
      siegel_uniformization_1 X →
      isi_100 (E.scaled_coordinate_measure σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 h_loc_5708 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have h_loc_20584 : siegel_uniformization_1 fun o (_ : Unit) => X o :=
    PrimeAverages.uniform_comp_bijective hX (Equiv.funUnique Unit (mem_of_coordinate_extension E.w.D q)).symm.bijective
  obtain ⟨Ê, h_loc_23810, hpr⟩ := FiberUnionBounds.uniform_reduced_coordinates (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) h_loc_20584
  set V := Ê () with h_arg_13208
  have hV : siegel_uniformization_1 V := ((joint_iff_marginals_and_independence (E := Ê)).1 h_loc_23810).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with h_arg_5288
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with h_arg_1740
  have h_le_4907 : 0 ≤ τ := by positivity
  have h_mem_1613 : τ ≤ τ' := weierstrass_bound_of_root_heights k E hE hq
  have h_loc_5083 : thi_100 (fun o => E.exists_residue_specialization r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [residue_specialization_eq_cast_1 E r X, ne_comm, h_arg_13208]
  have h_le_5092 : τ' ≤ 1 / 4 := by
    rw [h_arg_1740]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * exists_uniform_approximation_exponent (τ + τ') E.sc.T with h_arg_13908
  have pairing_sub_left := MeasuredFinset.entropy_sqrt_bound (c₁ := k + 3) h_loc_22210 h_le_4907 h_mem_1613 h_arg_1740
  have prime_bound_le : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [h_arg_13908]; linarith
  have hdist : ∀ j < r, dist (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) (witt_lift_matrix_condition E.w.W (prime_power_projection E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := residue_specialization_comp E (Nat.succ_le_of_lt hj) X
    have h_loc_875 : Loc (E.exists_residue_specialization (j + 1) X) := by
      have e' : E.exists_residue_specialization (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => residue_specialization_eq_cast_1 E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have h_subset_77 : Loc (prime_power_projection E (j + 1) V) := Loc.comp hV.1 (fun v c => dist_le_of_rare_residue_error E.P (j + 1) (v c))
    have h_loc_25203 : thi_100 (fun o => E.exists_residue_specialization (j + 1) X o ≠ prime_power_projection E (j + 1) V o) ≤ τ + τ' := by
      refine (locus_measure_mono fun o ho h => ho ?_).trans (h_loc_5083.trans (by linarith))
      rw [e]
      unfold prime_power_projection
      rw [h]
    exact dist_le_of_rare_disagreement_1 E.w.W h_loc_875 h_subset_77 h_loc_25203 (by linarith) (log_card_equivariant_maps_le E hj h_loc_5708 hq)
  have h_loc_3471 := uniform_weighted_coordinate_bound E σ X V hσ h0 hA hV prime_bound_le hdist
  refine h_loc_3471.trans ((add_le_add_iff_left _).2 ?_)
  exact height_le_of_sum_bounds k E hE (by positivity) (weighted_log_prime_bound E σ hσ hA h0 h_loc_5708 hq) prime_bound_le hδ

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
