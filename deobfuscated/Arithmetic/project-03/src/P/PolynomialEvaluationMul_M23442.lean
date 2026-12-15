module
public import P.PeriodNeighborhood_M54826
import P.DifferentiableThetaValue_M59562

public section

noncomputable section

namespace w_arith.AbelianHeights_1.NumberFieldTower_2

open MeasureTheory MvPolynomial ComplexDifferentialRank

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
  {ε : Der_100 g M → ℂ}

private theorem eval_hom_derivation_rank_polynomial (P : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * the_102 M τ z (σ c)) P z = twisted_theta_evaluation s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * the_102 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem polynomial_evaluation_mul (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P * Q) z =
      twisted_theta_evaluation s τ σ ε P z * twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_mul]

private theorem twisted_theta_add (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P + Q) z =
      twisted_theta_evaluation s τ σ ε P z + twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_add]

private theorem twisted_theta_eq_zero
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = 0 := by
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [← exists_det_difference_representation]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_derivation_rank_polynomial]
  exact h1

private theorem differentiable_theta_polynomial (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) :
    Differentiable ℂ (twisted_theta_evaluation s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_theta_evaluation s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_theta_evaluation]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z :=
      funext fun z => twisted_theta_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : twisted_theta_evaluation s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z
      rw [polynomial_evaluation_mul]
      simp [twisted_theta_evaluation]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiable_theta_value hτ.2 (σ c)))

private theorem twisted_theta_eval_congr
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P Q : MvPolynomial (Der_100 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = twisted_theta_evaluation s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := twisted_theta_eq_zero exists_det_difference_representation h0 z
  simp only [twisted_theta_evaluation, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem siegel_chart_of_local_analytic_data (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, twisted_theta_evaluation s τ σ ε P z ≠ 0 := by
  refine ae_ne_zero_of_differentiable_1 (differentiable_theta_polynomial hτ P) ?_
  by_contra szp_100
  push Not at szp_100
  apply h
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [twisted_theta_relation_ideal, RingHom.mem_ker]
    funext z
    rw [eval_hom_derivation_rank_polynomial]
    exact szp_100 z
  rw [← exists_det_difference_representation] at hP
  exact hP

private theorem exists_polynomial_fraction_2 (hM : 0 < M) (k : evaluation_field hM ρ) :
    ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem exists_polynomial_ratio (hM : 0 < M) (k : evaluation_field hM ρ) :
    ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := exists_polynomial_fraction_2 hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem theta_relation_of_ker_eq (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, twisted_period_evaluation s τ σ ε ρ k z =
        twisted_theta_evaluation s τ σ ε P z / twisted_theta_evaluation s τ σ ε Q z ∧
      DifferentiableAt ℂ (twisted_period_evaluation s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨h_arg_663, h_ne_zero_368, matrix_comparison_of_local_data, h_loc_24996⟩ : ∃ h_arg_663 : MvPolynomial (Der_100 g M) L ×
      MvPolynomial (Der_100 g M) L, ρ h_arg_663.2 ≠ 0 ∧ k = ρ h_arg_663.1 / ρ h_arg_663.2 ∧
      twisted_period_evaluation s τ σ ε ρ k = fun z =>
        twisted_theta_evaluation s τ σ ε h_arg_663.1 z / twisted_theta_evaluation s τ σ ε h_arg_663.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [twisted_period_evaluation, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have h_loc_4251 : ρ (h_arg_663.1 * Q) = ρ (P * h_arg_663.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h_ne_zero_368 hQ).1 (matrix_comparison_of_local_data.symm.trans hk)
  have hP0 := differentiable_theta_polynomial (s := s) (σ := σ) (ε := ε) hτ h_arg_663.1
  have h_loc_2149 := differentiable_theta_polynomial (s := s) (σ := σ) (ε := ε) hτ h_arg_663.2
  filter_upwards [siegel_chart_of_local_analytic_data hτ exists_det_difference_representation h_ne_zero_368,
    siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hQ] with z h_loc_8439 hz
  rw [h_loc_24996]
  refine ⟨?_, ?_⟩
  · have h1 := twisted_theta_eval_congr exists_det_difference_representation h_loc_4251 z
    rw [polynomial_evaluation_mul, polynomial_evaluation_mul] at h1
    rw [div_eq_div_iff h_loc_8439 hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((h_loc_2149 z).fun_inv h_loc_8439)

private theorem countable_of_fg_subalgebra [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem twisted_period_evaluation_mul [NumberField L] (hM : 0 < M) (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (R : Subalgebra L (evaluation_field hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, twisted_period_evaluation s τ σ ε ρ (((a * b : R) : evaluation_field hM ρ) : F) z =
        twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F) z *
          twisted_period_evaluation s τ σ ε ρ ((b : evaluation_field hM ρ) : F) z) ∧
      (∀ a b : R, twisted_period_evaluation s τ σ ε ρ (((a + b : R) : evaluation_field hM ρ) : F) z =
        twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F) z +
          twisted_period_evaluation s τ σ ε ρ ((b : evaluation_field hM ρ) : F) z) ∧
      (∀ a : L, twisted_period_evaluation s τ σ ε ρ
        (((algebraMap L R a : R) : evaluation_field hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := countable_of_fg_subalgebra R hR
  choose PQ h_loc_12907 hPQ using fun a : R => exists_polynomial_ratio hM (a : evaluation_field hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F) z =
        twisted_theta_evaluation s τ σ ε (PQ a).1 z / twisted_theta_evaluation s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F)) z) ∧
      twisted_theta_evaluation s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → twisted_theta_evaluation s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [theta_relation_of_ker_eq hτ exists_det_difference_representation (h_loc_12907 a) (hPQ a),
        siegel_chart_of_local_analytic_data hτ exists_det_difference_representation (h_loc_12907 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [theta_relation_of_ker_eq hτ exists_det_difference_representation (h_loc_12907 a) (hPQ a),
        siegel_chart_of_local_analytic_data hτ exists_det_difference_representation (h_loc_12907 a),
        siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hP] with z hz hz' h_loc_12379
      exact ⟨hz, hz', fun _ => h_loc_12379⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      twisted_period_evaluation s τ σ ε ρ (((a * b : R) : evaluation_field hM ρ) : F) z =
        twisted_theta_evaluation s τ σ ε ((PQ a).1 * (PQ b).1) z /
          twisted_theta_evaluation s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (theta_relation_of_ker_eq hτ exists_det_difference_representation (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_loc_12907 a) (h_loc_12907 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      twisted_period_evaluation s τ σ ε ρ (((a + b : R) : evaluation_field hM ρ) : F) z =
        twisted_theta_evaluation s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          twisted_theta_evaluation s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (theta_relation_of_ker_eq hτ exists_det_difference_representation
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_loc_12907 a) (h_loc_12907 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (h_loc_12907 a) (h_loc_12907 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, twisted_period_evaluation s τ σ ε ρ
      (((algebraMap L R a : R) : evaluation_field hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (theta_relation_of_ker_eq hτ exists_det_difference_representation
      (k := (((algebraMap L R a : R) : evaluation_field hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [twisted_theta_evaluation]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, polynomial_evaluation_mul, polynomial_evaluation_mul,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, twisted_theta_add, polynomial_evaluation_mul,
      polynomial_evaluation_mul, polynomial_evaluation_mul, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : evaluation_field hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem twisted_period_evaluation_div (hM : 0 < M) (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) (a b : evaluation_field hM ρ) :
    ∀ᵐ z, twisted_period_evaluation s τ σ ε ρ ((a / b : evaluation_field hM ρ) : F) z =
      twisted_period_evaluation s τ σ ε ρ (a : F) z / twisted_period_evaluation s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨has_bounded_polynomial_representation, h_arg_7977⟩, hQa, ha⟩ := exists_polynomial_ratio hM a
  obtain ⟨⟨Int_100, Alg_100⟩, hQb, hb⟩ := exists_polynomial_ratio hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ Int_100 = 0
  · have analytic_polynomial_condition_of_special_linear : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : evaluation_field      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  analytic_polynomial_condition_of_special_linear, div_zero, map_zero, zero_div]
    filter_upwards [theta_relation_of_ker_eq           hτ exists_det_difference_representation (by simp) hab,
      theta_relation_of_ker_eq hτ exists_det_difference_representation hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, twisted_theta_eq_zero          exists_det_difference_representation hPb z]
    simp [twisted_theta_evaluation]
  · have hab : ((a / b : evaluation_field hM ρ) : F) = ρ (has_bounded_polynomial_representation * Alg_100) / ρ (h_arg_7977 * Int_100) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [theta_relation_of_ker_eq hτ exists_det_difference_representation (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      theta_relation_of_ker_eq hτ exists_det_difference_representation hQa ha, theta_relation_of_ker_eq hτ exists_det_difference_representation hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, polynomial_evaluation_mul, polynomial_evaluation_mul, div_div_div_eq]

end Realize

theorem theta_permutation_field_criterion {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
    {ε : Der_100 g M → ℂ} (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (hsep : rank_permutation_multiplier_condition hM ρ s τ σ ε) :
    ∫⁻ z in period_neighborhood τ M, (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.archimedean_contribution s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : Der_100 g M =>
    IsFractionRing.div_surjective (A := m.ring) (evaluation_coordinate hM ρ c')
  have height_ratio_le : ∀ c', ∀ᵐ z, twisted_period_evaluation s τ σ ε ρ (ρ (X c') / ρ (X (standard_derivation_conditions hM))) z =
      twisted_period_evaluation s τ σ ε ρ ((p c' : evaluation_field hM ρ) : F) z /
        twisted_period_evaluation s τ σ ε ρ ((q c' : evaluation_field hM ρ) : F) z := by
    intro c'
    filter_upwards [twisted_period_evaluation_div hM hτ exists_det_difference_representation (p c' : evaluation_field hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (standard_derivation_conditions hM)) =
        (((p c' : evaluation_field hM ρ) / (q c' : evaluation_field hM ρ) :
          evaluation_field hM ρ) : F) := by
      rw [← (show ((evaluation_coordinate hM ρ c' : evaluation_field hM ρ) : F) =
        ρ (X c') / ρ (X (standard_derivation_conditions hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have szp_100 := (twisted_period_evaluation_mul hM hτ exists_det_difference_representation m.ring m.algebra_map_compatibility).and (ae_all_iff.2 height_ratio_le)
  obtain ⟨v, wed_100, h_mem_1051⟩ := szp_100.exists_mem
  obtain ⟨Z, int_109, h_arg_8671⟩ := hsep
  have adj_101 : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 wed_100, int_109⟩
  set exists_preimage_of_mem_degree_zero := period_neighborhood τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with h_ne_zero_861
  have h_measurable_10 : MeasurableSet exists_preimage_of_mem_degree_zero := (measurable_set_period_neighborhood hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    twisted_period_evaluation s τ σ ε ρ ((m.coord j : evaluation_field hM ρ) : F) z
  let h_loc_21107 : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have h_measurable_39 : Measurable h_loc_21107 := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have dif_105 : h_loc_21107 = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [h_loc_21107, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [dif_105]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := exists_preimage_of_mem_degree_zero ∩ h_loc_21107 ⁻¹' {0}ᶜ with hA
  have h_measurable_7 : MeasurableSet A := h_measurable_10.inter (h_measurable_39 (measurableSet_singleton 0).compl)
  have h_mem_1639 : ∀ z ∈ exists_preimage_of_mem_degree_zero, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have h_loc_6093 : ∀ z ∈ A, z ∈ v := fun z hz => h_mem_1639 z hz.1
  have h_mem_1466 : ∀ z ∈ A, z ∈ period_neighborhood τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => twisted_period_evaluation s τ σ ε ρ ((a : evaluation_field hM ρ) : F) z
      map_one' := by simpa using (h_mem_1051 z (h_loc_6093 z hz)).1.2.2.1 1
      map_mul' := (h_mem_1051 z (h_loc_6093 z hz)).1.1
      map_zero' := by simpa using (h_mem_1051 z (h_loc_6093 z hz)).1.2.2.1 0
      map_add' := (h_mem_1051 z (h_loc_6093 z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (h_mem_1051 _ (h_loc_6093 _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra eva_108
    obtain ⟨c', hc'⟩ := h_arg_8671 z.1 (h_mem_1466 _ z.2.1) z'.1 (h_mem_1466 _ z'.2.1)
      (fun e => eva_108 (Subtype.ext e))
    apply hc'
    rw [(h_mem_1051 _ (h_loc_6093 _ z.2.1)).2 c', (h_mem_1051 _ (h_loc_6093 _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (h_mem_1051 _ (h_loc_6093 _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h_loc_3858 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (h_loc_21107 z) := by
    intro z hz
    have h_loc_23454 : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [det_restrict_scalars_complex_1, h_loc_23454]
    rfl
  have complex_function_pairing : ∀ z, evaluation_field_comparison hM m s τ σ ε z =
      twisted_period_evaluation s τ σ ε ρ ((m.coeff : evaluation_field hM ρ) : F) z * h_loc_21107 z :=
    fun z => rfl
  have h_ne_zero_1276 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [h_loc_3858 z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in period_neighborhood τ M, (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in exists_preimage_of_mem_degree_zero, (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self adj_101)).symm
    _ = ∫⁻ z in exists_preimage_of_mem_degree_zero, A.indicator (fun z => (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun h_measurable_10 fun z hz => ?_
        by_cases h_analytic_18 : z ∈ A
        · rw [Set.indicator_of_mem h_analytic_18]
        · rw [Set.indicator_of_notMem h_analytic_18]
          have h0 : h_loc_21107 z = 0 := by
            by_contra h
            exact h_analytic_18 ⟨hz, h⟩
          rw [complex_function_pairing, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator h_measurable_7 _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖twisted_period_evaluation s τ σ ε ρ ((m.coeff : evaluation_field hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun h_measurable_7 fun z hz => ?_
        rw [h_loc_3858 z hz, key, ← complex_function_pairing]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖twisted_period_evaluation s τ σ ε ρ ((m.coeff : evaluation_field hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      haar_measure_differentiable_image_1 volume h_measurable_7 hfd h_ne_zero_1276 _
    _ ≤ m.archimedean_contribution s := by
      unfold AffineFunctionFieldModel.archimedean_contribution
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end w_arith.AbelianHeights_1.NumberFieldTower_2
