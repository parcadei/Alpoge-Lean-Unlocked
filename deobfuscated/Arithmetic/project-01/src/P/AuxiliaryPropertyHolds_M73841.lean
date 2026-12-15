module
public import P.AuxiliaryProperty_M32611
import P.SmoothHomogeneousPresentation_M58529
import P.AnalyticNumberFieldProperty_M50897
import P.MatrixFunctionBoundHolds_M63911
import P.AnalyticFinitenessPrinciple_M79849

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter IntermediateFieldDifferential

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private theorem smooth_presentation_of_period_eval (hτ : Siegel_1 τ) (hρ : period_evaluation_compatible L i τ M F ρ) :
    SmoothHomogeneousPresentation i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (matrix_function_bound_holds g M τ hτ c).differentiableOn
  outside_exceptional_set Q hQ :=
    analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle g M τ hτ L i Q hQ

private theorem analytic_on_complex_polynomial_evaluation (hτ : Siegel_1 τ) (P : MvPolynomial (Der_100 g M) L) :
    AnalyticOnNhd ℂ (complex_polynomial_evaluation i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : complex_polynomial_evaluation i τ (C a : MvPolynomial (Der_100 g M) L) = fun _ => i a :=
      funext fun z => complex_evaluation_constant a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : complex_polynomial_evaluation i τ (p + q) = fun z => complex_polynomial_evaluation i τ p z + complex_polynomial_evaluation i τ q z :=
      funext fun z => complex_eval_add p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : complex_polynomial_evaluation i τ (p * X c) = fun z => complex_polynomial_evaluation i τ p z * the_102 M τ z c := by
      funext z
      rw [complex_polynomial_evaluation_mul]
      simp [complex_polynomial_evaluation, twisted_theta_evaluation]
    rw [h]
    exact fun z hz => (hp z hz).mul (matrix_function_bound_holds g M τ hτ c z hz)

private theorem eventually_eval_map_eq_zero {hM : 0 < M} (hS : SmoothHomogeneousPresentation i τ ρ)
    (k : evaluation_field hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in complex_vector_filter g, Polynomial.eval (evaluation_field_function i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have h_loc_5629 : ∀ᶠ z in complex_vector_filter g, ∀ j ∈ Finset.range n,
      evaluation_field_function i τ (p.coeff j • k ^ j) z = i (p.coeff j) * evaluation_field_function i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [evaluation_field_mul hS (algebraMap L (evaluation_field hM ρ) (p.coeff j)) (k ^ j),
      evaluation_extends_embedding hS (p.coeff j), eventually_evaluation_pow hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [h_loc_5629, evaluation_field_function_sum hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    evaluation_extends_embedding hS (0 : L)] with z hz hsum house_zero_2
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (evaluation_field hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, house_zero_2, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem auxiliary_property_holds : auxiliary_property_1 := by
  intro g M hM hC τ hτ L _ _ i y hy h_loc_20176 hζ F _ _ ρ hρ k hk
  have hS : SmoothHomogeneousPresentation i τ ρ := smooth_presentation_of_period_eval hτ hρ
  have exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = period_relation_ideal L i τ M from hρ]
    simp [period_relation_ideal, twisted_theta_relation_ideal]
  refine hC τ hτ L i y hy hζ h_loc_20176 F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    exists_det_difference_representation k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, h_arg_2084⟩ := exists_local_quotient_1 k
  have scaled_root_bound := eventually_eval_map_eq_zero hS k p hpk
  have height_ratio_le := evaluation_div hS hQ h_arg_2084
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have h_loc_9473 := analytic_on_complex_polynomial_evaluation (i := i) hτ P
  have h_loc_500 := analytic_on_complex_polynomial_evaluation (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, complex_polynomial_evaluation i τ P z = c * complex_polynomial_evaluation i τ Q z := by
    by_contra eva_108
    push Not at eva_108
    have h_loc_13536 : ∀ c ∈ S,
        volume {z | complex_polynomial_evaluation i τ P z - c * complex_polynomial_evaluation i τ Q z = 0} = 0 := fun c hc =>
      analytic_finiteness_principle g _ (fun z hz => (h_loc_9473 z hz).sub (analyticAt_const.mul (h_loc_500 z hz)))
        (let ⟨z, hz⟩ := eva_108 c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | complex_polynomial_evaluation i τ P z - c * complex_polynomial_evaluation i τ Q z = 0}
    have szp_100 : ∀ᵐ z, z ∈ U := by
      filter_upwards [ae_of_eventually (scaled_root_bound.and height_ratio_le)] with z hz
      obtain ⟨coordinate_height_bound_one, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := evaluation_field_function i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 coordinate_height_bound_one)
      · change complex_polynomial_evaluation i τ P z - complex_coordinate_function i τ ρ (k : F) z * complex_polynomial_evaluation i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 h_loc_13536
    rw [ae_iff] at szp_100
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU szp_100)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [ae_of_eventually height_ratio_le] with z hz
  obtain ⟨coordinate_height_bound_one, hz2⟩ := hz
  change complex_coordinate_function i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ coordinate_height_bound_one]

end w_arith.AbelianHeights_1
