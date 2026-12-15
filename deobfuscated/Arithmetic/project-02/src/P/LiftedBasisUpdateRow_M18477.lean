import P.DisjointIndexBlocks_M18618
import P.GaussianEvenMoment_M11322
import P.IndependentSumMatrixEstimate_M99878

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

theorem dist_approximation_le_1 {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} (h : Pri_101.RelatedMatrixImages y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.prime_weight_bound_of_uniform_estimate A) y ≤ 2 * isi_100 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := Mri_100.dist_truncate_sq A y
  rw [show y.exists_computable_theta_level = _ from h, Pri_101.ValuationIntegralityCriterion.gaussian_eq_map_mul_standard (isi_100 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|isi_100 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, isi_100 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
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


theorem linear_independent_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (wed_100 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at wed_100 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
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

theorem incidence_operator_at_bottom {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : FilteredValuationUnit top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : weighted_incidence_operator top bot c w (bot b) = w (bot b) := by
  funext l
  simp [weighted_incidence_operator, hs.2]

theorem incidence_operator_insert {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : FilteredValuationUnit top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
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
  have h : map_111 S (fun x => a x - b x) (fun x => a x - b x) = map_111 S a a - map_111 S a b - map_111 S b a + map_111 S b b := by
    simp only [map_111, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, degree_pairing_symmetric S b a]
  ring

end FiniteFamilies_3

theorem _root_.w_arith.AllDegreesForm_1.NumberFieldPrimeSets.measure_independence_criterion : extension_hypothesis_1 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).exists_nonsingular_derivative_matrix
  have hip : ∀ a b, matrix_family_bilinear_form (S.field_range_le_of_ratios_generate w a P E) (S.field_range_le_of_ratios_generate w b P E) = map_111 S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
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
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤ norm_kronecker_eq_mul (fun j => a (bot β, j)) l) →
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
        have mat : (Matrix.of fun α l => P.2 (weighted_incidence_operator top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : witt_vector_ring P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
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
    have e : weighted_incidence_operator top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = weighted_incidence_operator top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_approximation_le_1 (hnormal a) hx

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.number_field_prime_condition_7
