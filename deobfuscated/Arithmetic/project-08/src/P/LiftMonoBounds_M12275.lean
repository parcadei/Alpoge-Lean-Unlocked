module

public import P.ExistsRelationWithNonzeroConstant_M11504
public import P.CoprimeSumHypotheses_M25581
public import P.CoprimeSumHypotheses_M25981
public import P.TendstoOfFlatValuationTransfer_M69479
public import P.EventuallyScaleEstimateOfLiftAndShadow_M09165
public import P.PrimePowerModulusComparison_M50001
public import P.ModularMeasureEstimateStep_M55865

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.ResidueBasisLifts
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

section FiltrationBreakpoints
variable [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem lift_mono_bounds {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    s.eval_append_rename_right a ≤ s.eval_append_rename_right a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_pos_and_antitone, eventually_scale_bounds] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem residue_measure_condition_2.mono {j a a' c c' : ℕ} (h : residue_measure_condition_2 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    residue_measure_condition_2 d n C₀ j a' c' := by
  filter_upwards [h, lift_mono_bounds ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem modular_measure_estimate.mono {C₁ : ℝ} {j a c c' : ℕ} (h : modular_measure_estimate d n C₀ C₁ j a c) (hc : c ≤ c') :
    modular_measure_estimate d n C₀ C₁ j a c' := by
  filter_upwards [h, lift_mono_bounds (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def coordinate_subspace : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * coordinate_subspace j + 1729
omit K in
theorem coordinate_subspace_closed_form (j : ℕ) : coordinate_subspace j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [coordinate_subspace, pow_succ]; omega

variable [has_normalized_inverse_data (n : ℝ)] [has_normalized_inverse_data (C₀ : ℝ)] [has_normalized_inverse_data C]

theorem residue_measure_at_coordinate (hA : d.UniformBoxBounds C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → coordinate_subspace j ≤ K.be → residue_measure_condition_2 d n C₀ j a (coordinate_subspace j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => residue_measure_zero hA a
  | succ j ih =>
    intro hj a₅ dependent_of_height_axioms hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ dependent_of_height_axioms)
    rw [coordinate_subspace] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := exists_auxiliary_scale hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := exists_admissible_scale_index hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := prime_power_modulus_comparison hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := exists_rescaled_parameter_bounds hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ dependent_of_height_axioms)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (coordinate_subspace j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨h_loc_8047, f₅, hle_110⟩ := h₅ c₄ (by omega)
    exact (hle_110 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem modular_measure_at_shifted_coordinate (hA : d.UniformBoxBounds C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [has_normalized_inverse_data C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → coordinate_subspace j + 225 ≤ K.be → modular_measure_estimate d n C₀ C₁ j a (coordinate_subspace j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (modular_measure_estimate_zero hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' dependent_of_height_axioms hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ dependent_of_height_axioms)
    have hS : coordinate_subspace (j + 1) = 2 * coordinate_subspace j + 1729 := rfl
    obtain ⟨a, complex_linear_part_basis, h⟩ := modular_measure_estimate_step hA h₀ C₁ hj a' (by omega)
    have h₁ := residue_measure_at_coordinate hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans dependent_of_height_axioms) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ dependent_of_height_axioms)) (by omega)
    obtain ⟨c, aeval_tower_eq_eval_map, hc⟩ := h (coordinate_subspace (j + 1)) (by omega)
    exact aeval_tower_eq_eval_map ▸ hc h₁ (h₂.mono (by omega))

theorem siegel_family_uniform_bound (hA : d.UniformBoxBounds C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [has_normalized_inverse_data C₁] (dependent_of_height_axioms : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ j : Fin n,
    ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J →
      siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.eval_append_rename_right 5) (s.finsum_over_fiber_eq_base_add_ite * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := coordinate_subspace_closed_form ((j : ℕ) + 1)
  exact (modular_measure_at_shifted_coordinate hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end FiltrationBreakpoints

open Classical in
def moment_bound_condition {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        NormalizedMomentBounds (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').normalized_moment_condition_1 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → locus_weight_bound J z L →
        ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ), A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * det_scaled_evaluations_eq_smul ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index), siegel_uniformization_1 E →
            RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I →
            finite_event_weight I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem uniform_box_degree_estimate {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C : ℝ} (h : d.UniformBoxBounds C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (exi_136 : n ≤ m) (h_arg_5746 : C₀ ≤ m) (h_arg_6738 : C₁ ≤ m) (polynomial_scale_index : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (h_loc_18716 : Real.log J ^ (b * c) ≤ J) :
    moment_bound_condition d (fun p _ _ _ 𝒥 => moment_admissibility (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : Ari_100 := ⟨m, b - 1, c, by omega, by omega⟩
  have : has_normalized_inverse_data (n : ℝ) := ⟨Nat.cast_le.2 exi_136⟩
  have : has_normalized_inverse_data (C₀ : ℝ) := ⟨Nat.cast_le.2 h_arg_5746⟩
  have : has_normalized_inverse_data C₁ := ⟨h_arg_6738⟩
  have : has_normalized_inverse_data C := ⟨polynomial_scale_index⟩
  have all := eventually_iff_affine_relations.1 ((siegel_family_uniform_bound (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((eventually_pairing_and_power_bounds n (C₀ := C₀) (by omega)).and (eventually_scale_bounds.and (eventually_mul_pow_le_scale 2 1 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))))))
  have place_mul_norm_pow_le_one : (7 : ℝ) ≤ Real.log J := (le_threshold_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have blo_104 : (7 : ℝ) ≤ J :=
    place_mul_norm_pow_le_one.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_loc_18716)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → Ari_100.AffineRelationSystem ⟨J, l⟩ := fun l hl hl' => by
    have ten_101 : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, ten_101, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) ten_101) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_loc_18716 place_mul_norm_pow_le_one
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have complex_coordinates : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_normalized_moment_bounds_1 (p := p) (A.res p) n _ Λ hη complex_coordinates (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (blo_104.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, reduction_of_canonical_height_hypotheses, h_loc_9509, hlo_168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, h_loc_9509, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.finsum_over_fiber_eq_base_add_ite, Sc.t, Sc.weight_pairing_of_twisted_conjugacy]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_linIndep_45 : DependsOn (fun ω => E ω ≠ derivation_residue_set _ L ω) (I : Set prime_measure_index) := fun ω ω' hω => by
      simp only [derivation_residue_set, depends_on_iff_kernel_condition.2 hI hω, depends_on_iff_kernel_condition.2 hI' hω]
    have := hlo_168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (event_weight_eq_finite_weight h_linIndep_45).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.eval_append_rename_right, Sc.t]; linarith)

end w_arith.ResidueBasisLifts
