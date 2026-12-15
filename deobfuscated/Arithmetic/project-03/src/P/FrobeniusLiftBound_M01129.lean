import P.ExistsLocalUniformCrt_M81176
import P.ComputableTowerConstant_M48566
import P.ExistsNormalizedGenericPoint_M58505

namespace IdealMatrices

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap NumberField

def number_field_degree_bound (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem frobenius_family_bound {K M : Equ_100} [NumberField K] [NumberField M] {A : Eff_100.Abe_100 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : Eff_100.dim A ≤ n) (hR : R ≠ 0) (h_loc_5131 : R ≤ n) (h_arg_5030 : 8 ∣ R)
    {S : Finset (Eff_100.Pad_200 K)} (good : ∀ w ∉ S, Eff_100.iterated_derivative_bound A w) {e ε} {X : Ab M e ε (Fin (Eff_100.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : PeriodIsogenyData (A := commuting_span_involution_bound A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : compatible_group_actions K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A), (8 * m) • P = 0 → γ • P = P) → AffineLieMorphism ε π φ γ) :
    ∃ (L : Equ_100) (_ : NumberField L) (y : NumberFieldEmbeddings_1.AlgebraicPeriodData g R L), y.Ω = W ∧ finrank ℚ L ≤ number_field_degree_bound n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ Eff_100.Isr_100 w (number_field_degree_bound n).factorial → ∀ γ, Eff_100.preserves_valuation_subring w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.dyadic_quadratic_valuation_bound.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have bounded_field_representation_one : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero h_arg_5030]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_le_7275 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, log_106, h_loc_20612⟩ := exi_133 (K := K) hN bounded_field_representation_one
  have h_loc_9582 : 8 * m ≠ 0 := by omega
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) h_loc_9582
  obtain ⟨K₂, _, le₂, logarithmic_constant_1, h_loc_16716⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))).comp (int_106.exists_residue_specialization le₁)) fin
    ((is_dependent_over_set.encard_ge_of_short_vector _ (commuting_span_involution_bound A) _ h_loc_9582).2.le.trans ((Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := exists_local_uniform_crt z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_loc_16716 (int_106.exists_residue_specialization le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_loc_13081, h_arg_14606, h_le_2282⟩ := torsion_action_of_finite_stabilizer Y.Φ (torsion_ncard_le hN).1 (((torsion_ncard_le hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_le_7275 _)) (Y.measure_estimate_of_continuous_graph.cont _ hN)
  have mem (b : FiniteRelationWitnesses (Fin g) R) : Y.θ (exists_coordinate_slice_degree_lt_three b) ∈ L := mem_range_of_fixed_by_aut_1 fun γ =>
    theta_fixed_of_multiple Y.measure_estimate_of_continuous_graph (g := int_106.exists_residue_specialization h_loc_13081 γ) hR ((h_le_2282 _).1 γ.2) (PolynomialSystems.smul_coordinate_mem hR b)
  have deg : finrank ℚ L ≤ number_field_degree_bound n := (h_arg_14606.trans (Nat.mul_le_mul_left _ (logarithmic_constant_1.trans
    (Nat.mul_le_mul_left _ (log_106.trans (Nat.mul_le_mul hK h_le_7275)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ number_field_degree_bound n := Nat.le_add_left n _
  generalize number_field_degree_bound n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_loc_13081 (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (exists_nonzero_quadratic_slice Y.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_loc_13081, fun w hw hf γ h => ?_⟩
  · rw [NumberFieldEmbeddings_1.theta_coefficient, show field_range_le_of_ratios_generate b = chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) by ext <;> simp [field_range_le_of_ratios_generate, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three], Y.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]
    rfl
  obtain ⟨F, h⟩ := h
  let E : TaggedMatrixPreservation w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_loc_15676 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.sub_is_relative_derivation_iff _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_loc_18163 := h_loc_15676 hR h_loc_5131
  have h_loc_6042 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_loc_18163 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_arg_5030)) hp.dvd_of_dvd_pow)
  have h_loc_17015 {a : ℕ} (c : Isr_100 w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.sub_is_relative_derivation_iff _).1 c)
  have exists_intertwining_endomorphism (a : ℕ) (P : PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : compatible_group_actions K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_loc_17015 c)
  have h₁ := h_loc_20612 γ (double_block_equiv.fixes_root_of_unity E (mt h_loc_17015 h_loc_6042) h bounded_field_representation_one)
  have h₂ := (h_loc_16716 ⟨γ.1, h₁⟩).2 fun P => exists_intertwining_endomorphism _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_loc_18163 (c.trans h_arg_5030)) (h_loc_15676 hm hmn)
  exact (h_le_2282 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp exists_intertwining_endomorphism _ h_loc_6042)

theorem frobenius_lift_bound {K M : Equ_100} [NumberField K] [NumberField M] {A : Eff_100.Abe_100 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : Eff_100.dim A ≤ n) (hR : R ≠ 0) (h_loc_5131 : R ≤ n) (h_arg_5030 : 8 ∣ R)
    {S : Finset (Eff_100.Pad_200 K)} (good : ∀ w ∉ S, Eff_100.iterated_derivative_bound A w) {e ε} {X : Ab M e ε (Fin (Eff_100.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : PeriodIsogenyData (A := commuting_span_involution_bound A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : compatible_group_actions K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A), (8 * m) • P = 0 → γ • P = P) → AffineLieMorphism ε π φ γ) :
    ∃ (L : Equ_100) (_ : NumberField L) (y : NumberFieldEmbeddings_1.AlgebraicPeriodData g R L), y.Ω = W ∧ finrank ℚ L ≤ number_field_degree_bound n ∧
      Real.log |(discr L : ℝ)| ≤ towerConst_1 (number_field_degree_bound n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := frobenius_family_bound hK hA hR h_loc_5131 h_arg_5030 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, log_discriminant_tower_le h₂ S h₃⟩

end IdealMatrices
