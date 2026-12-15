import P.LogResidueNormNonneg_M89280
import P.GaussianEvenMoment_M11322
import P.IndependentSumMatrixEstimate_M99878

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace prime_ramification_condition_2

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_row_transform {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_ring p) {M : Matrix σ 𝒜 (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) :
    IntegralDifferentialBasis (paired_row_transform top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IntegralDifferentialBasis at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeLocalAnalysis.padic_matrix_set_transform p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, paired_row_transform, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem map_constant_difference_operator {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* witt_vector_ring p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (weighted_incidence_operator top bot (fun _ => c) w α l)) =
      paired_row_transform top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [weighted_incidence_operator, paired_row_transform, map_add, map_sum, apply_ite f, map_mul]

end prime_ramification_condition_2

theorem existence_condition_holds : prime_ramification_of_extension := by
  intro h_loc_21951 h_arg_10365 h_loc_9872 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (h_loc_21951 S).mono ((h_loc_21951 S).and hrep (h_loc_9872 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, wed_100⟩, h_arg_13876, hunit, h_loc_10644⟩
  have h_loc_17764 : IntegralDifferentialBasis (paired_row_transform top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    prime_ramification_condition_2.lifted_basis_row_transform hinj _ hfr
  have h_loc_12983 : projective_direction_relation P (weighted_incidence_operator top bot (fun _ => s) w) := by
    unfold projective_direction_relation
    rw [prime_ramification_condition_2.map_constant_difference_operator]
    exact h_loc_17764
  refine ⟨h_loc_12983, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (witt_vector_ring P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.exists_residue_specialization P).M.F := fun v =>
      S.ξ P.1 E (paired_row_transform top bot ((N v : ℤ) : witt_vector_ring P.1) M) a with h_arg_14383
  set Y := S.ξ P.1 E (paired_row_transform top bot (P.2 s) M) a with h_arg_7064
  have hy : ∀ v, S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101)) w) a P E = y v := fun v => by
    simp only [h_arg_14383, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, map_intCast, hM]
  have hY : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) a P E = Y := by
    simp only [h_arg_7064, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, hM]
  have h_loc_6230 : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_arg_7064, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, prime_ramification_condition_2.map_constant_difference_operator, hM]
    exact cont.exists_nonsingular_derivative_matrix.smul _ _ _ _ hU h_loc_17764
  set r := g_of_lefschetz_and_symmetric_operators S a 0 with h_arg_1849
  have h_loc_24771 : isi_100 Y = r := hY ▸ ((h_arg_10365 S P _ E hP h_loc_12983 hU).metric a a).2.1
  have hny : ∀ v, isi_100 (y v) = r := fun v => hy v ▸ ((h_arg_10365 S P _ E hP (wed_100 v).1 hU).metric a a).2.1
  have form_nonneg_of_mem : isi_100 (S.ξ P.1 E M a) = r := ((h_arg_10365 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.map_105 P (z v)) (y v) ≤ e := fun v => hy v ▸ (wed_100 v).2 E hE
  have h_inj_110 : Function.Injective fun v => residue_point_over_closure (N v : ZMod P.1) :=
      ResidueIntegration_1.injective_of_injective_mod.comp h_arg_13876
  have exists_eval_growth_lipschitz := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 h_inj_110 (fun v => A.map_105 P (z v)) y (witt_to_projective_point (P.2 s))).1
  have norm_le_of_local_bound := (interpolate_dist_and_size_le (A.exists_residue_specialization P).mass P.1 h_inj_110 y y (witt_to_projective_point (P.2 s))).2
  set h := perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) y (witt_to_projective_point (P.2 s)) with hh
  have h_loc_11649 := cont.has_100 E M a top bot k N y (P.2 s) hU hfr hinj hint h_arg_13876 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (paired_row_transform top bot (N v : witt_vector_ring P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, form_nonneg_of_mem, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h_loc_11649
  have hip : k * r ^ 2 - μ ≤ matrix_family_bilinear_form h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h_loc_6109 : isi_100 h ≤ k * r := norm_le_of_local_bound.trans_eq (by simp [hny])
  have h_le_8549 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right, h_loc_24771, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (matrix_norm_nonneg h) h_loc_6109 2
    nlinarith
  have hsum : ∑ v, dist (A.map_105 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [h_loc_6230]
  calc dist (A.map_105 P (C.exi_113 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.map_105 P (C.exi_113 s)) (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v))
          (witt_to_projective_point (P.2 s))) +
        dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v))
            (witt_to_projective_point (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.number_field_prime_condition_7
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E.RationalUltrascale (FilteredValuationUnit)

theorem finite_filtration_action_eq_zero {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} (h : Pri_101.RelatedMatrixImages y) : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, h]
  exact integral_id_gaussianReal

theorem positive_tail_square_le_fourth_power {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem dist_approximation_le_1 {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} (h : Pri_101.RelatedMatrixImages y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.prime_weight_bound_of_uniform_estimate A) y ≤ 2 * isi_100 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := Mri_100.dist_truncate_sq A y
  rw [show y.exists_computable_theta_level = _ from h, Pri_101.ValuationIntegralityCriterion.gaussian_eq_map_mul_standard (isi_100 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|isi_100 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      isi_100 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_standard_gaussian_pow 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := positive_tail_square_le_fourth_power hA' (isi_100 y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gaussian_even_moment 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ isi_100 y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * isi_100 y ^ 4 / A ^ 2 := by
      have : 0 ≤ isi_100 y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * isi_100 y ^ 2 / A) ^ 2 := by ring

theorem linear_independent_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (wed_100 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at wed_100 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := wed_100 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := wed_100 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem lifted_basis_update_row {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (witt_vector_ring p)} (h : IntegralDifferentialBasis M) {α γ : σ} (eva_108 : α ≠ γ) (χ : witt_vector_ring p) :
    IntegralDifferentialBasis (M.updateRow α (M α + χ • M γ)) := by
  unfold IntegralDifferentialBasis at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_independent_update_add_smul h eva_108 _

theorem incidence_operator_at_bottom {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : FilteredValuationUnit top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : weighted_incidence_operator top bot c w (bot b) = w (bot b) := by
  funext l
  simp [weighted_incidence_operator, hs.2]

theorem incidence_operator_insert {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : FilteredValuationUnit top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    weighted_incidence_operator top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (weighted_incidence_operator top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (weighted_incidence_operator top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [weighted_incidence_operator, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [weighted_incidence_operator]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section FiniteFamilies_3
variable {A : MaskedCoefficientBounds} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem degree_pairing_symmetric (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ) : map_111 S a b = map_111 S b a := by
  unfold map_111
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : sum_100 σ n S.κ y x = sum_100 σ n S.κ x y := by
    unfold sum_100
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem degree_pairing_sub_self (S : SubobjectIntervalQuotient A n) (a b : σ × Fin n → ℝ) :
    map_111 S (fun x => a x - b x) (fun x => a x - b x) = map_111 S a a + map_111 S b b - 2 * map_111 S a b := by
  have h : map_111 S (fun x => a x - b x) (fun x => a x - b x) =
      map_111 S a a - map_111 S a b - map_111 S b a + map_111 S b b := by
    simp only [map_111, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, degree_pairing_symmetric S b a]
  ring

end FiniteFamilies_3

theorem _root_.w_arith.AllDegreesForm_1.NumberFieldPrimeSets.measure_independence_criterion : extension_hypothesis_1 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).exists_nonsingular_derivative_matrix
  have hip : ∀ a b, matrix_family_bilinear_form (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E) = map_111 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, isi_100 (S.field_range_le_of_ratios_generate w a P E) = g_of_lefschetz_and_symmetric_operators S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [g_of_lefschetz_and_symmetric_operators, h0, ← hip, pairing_self_eq_norm_sq, Real.sqrt_sq (matrix_norm_nonneg _)]
  have hnormal : ∀ a, Pri_101.RelatedMatrixImages (S.field_range_le_of_ratios_generate w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, finite_filtration_action_eq_zero (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [g_of_lefschetz_and_symmetric_operators, degree_pairing_sub_self, ← hip, ← hip, ← hip, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, ← dist_sq_eq_symm_integral, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, C.modular_action_equivariance E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab house_zero_2
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw house_zero_2
    rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, projective_direction_relation P (weighted_incidence_operator top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤
            norm_kronecker_eq_mul (fun j => a (bot β, j)) l) →
          S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.field_range_le_of_ratios_generate w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : weighted_incidence_operator top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [weighted_incidence_operator]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, homogeneous_system_of_integral_extension⟩ := ih
        set w₀ := weighted_incidence_operator top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have eva_108 : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (weighted_incidence_operator top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : witt_vector_ring P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [incidence_operator_insert hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, incidence_operator_at_bottom hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold projective_direction_relation
          rw [mat]
          exact lifted_basis_update_row frame eva_108 _
        · rw [← homogeneous_system_of_integral_extension a cond, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, SubobjectIntervalQuotient.field_range_le_of_ratios_generate, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.finite_polynomial_system_estimate E _ a (top b) (bot b) 0 _ eva_108 hU frame fun m => by simpa using hl m
    have e : weighted_incidence_operator top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        weighted_incidence_operator top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_approximation_le_1 (hnormal a) hx

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.number_field_prime_condition_7

end

end
