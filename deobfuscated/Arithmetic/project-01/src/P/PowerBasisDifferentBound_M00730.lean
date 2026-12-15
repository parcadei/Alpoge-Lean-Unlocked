import P.MollifySupportAndFderiv_M13943
import P.NaturalScalarFamilyCondition_M50520
import P.ExistsBoundedConjugateCocharacter_M38281
import P.NumberFieldEvaluationEstimate_M93328

set_option autoImplicit false
noncomputable section
namespace Ana_100.EvaluationMap
open MvPolynomial MeasureTheory Filter Topology Ana_100.A ValuedFieldExtensions_6
open scoped ENNReal BoundedContinuousFunction

theorem pow_100 (r : ℕ) : ∃ (ν : Measure (Fin r → ℂ)) (c : ℝ), ReductionCompatible ν c := by
  let S : Set (Fin r → ℂ) := Set.univ.pi fun _ => {t | 1 < ‖t‖ ∧ ‖t‖ < 2}
  have o : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have b : volume S ≠ ⊤ := ((measure_mono fun t h => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
    fun i => (h i trivial).2.le)).trans_lt (measure_closedBall_lt_top (x := 0) (r := 2))).ne
  have n : volume S ≠ 0 := (o.measure_pos _ ⟨fun _ => 3 / 2, fun _ _ => by norm_num⟩).ne'
  have pr := ProbabilityTheory.cond_isProbabilityMeasure_of_finite n b
  refine ⟨ProbabilityTheory.cond volume S, r, pr, ProbabilityTheory.cond_absolutelyContinuous, fun θ h => ?_, ?_, Nat.cast_nonneg _⟩
  · have m : MeasurePreserving (θ * ·) volume volume := volume_preserving_pi fun i =>
      (rotation ⟨θ i, mem_sphere_zero_iff_norm.2 (h i)⟩).measurePreserving
    have e : (θ * ·) ⁻¹' S = S := by ext t; simp [S, h]
    have := (m.restrict_preimage o.measurableSet).map_eq
    rw [e] at this
    rw [ProbabilityTheory.cond, Measure.map_smul, this]
    exact m.measurable.aemeasurable
  · refine (lintegral_mono_ae (g := fun _ => .ofReal r) ?_).trans (by simp)
    filter_upwards [ProbabilityTheory.ae_cond_mem o.measurableSet] with t ht
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    have := ht i trivial
    rw [abs_of_nonneg (Real.log_nonneg this.1.le)]
    exact (Real.log_le_sub_one_of_pos (by linarith [this.1])).trans (by linarith [this.2])

variable {ι : Type}
theorem eval_smul_of_homogeneous {P : PadicComplexValuation ι} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  have := IntegralPolynomialCoefficients.hom h c x
  rwa [mul_comm, show (fun i => x i * c) = c • x from funext fun i => mul_comm _ _] at this
theorem small {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} (h : ∀ l, (d : ℝ) ^ l * a ≤ c) : a ≤ 0 := le_of_not_gt fun a0 => by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c / a) (show (1 : ℝ) < d by exact_mod_cast hd)
  exact (h l).not_gt ((div_lt_iff₀ a0).1 hl)

section cn
variable {d : ℕ} (A : ConjugateIntegralOrder) (C : PeriodGrowthBounds d) {x : C.κ → ℂ}
theorem iterate_mem_locus_ne_zero (m : x ∈ period_solution_locus C.J) (n : x ≠ 0) (l : ℕ) : (ev C.F)^[l] x ∈ period_solution_locus C.J ∧ (ev C.F)^[l] x ≠ 0 := by
  induction l with
  | zero => exact ⟨m, n⟩
  | succ l h => rw [Function.iterate_succ_apply']; exact ⟨C.maps h.1, fun z => h.2 (C.nz _ h.1 z)⟩
theorem iterate_eval_smul (c : ℂ) (l : ℕ) : (ev C.F)^[l] (c • x) = c ^ d ^ l • (ev C.F)^[l] x := by
  induction l with
  | zero => simp
  | succ l h =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, pow_succ d, pow_mul]
    exact funext fun k => eval_smul_of_homogeneous (C.hom k) (c ^ d ^ l) ((ev C.F)^[l] x)
theorem height_smul_of_ne_zero_1 (h0 : automorphism_height_estimates) (m : x ∈ period_solution_locus C.J) (n : x ≠ 0) {c : ℂ} (c0 : c ≠ 0) : transfer_derivation_bounds A C (c • x) = transfer_derivation_bounds A C x := by
  unfold transfer_derivation_bounds
  congr 1
  funext l
  rw [iterate_eval_smul, (h0 A.toAutomorphismHeightMeasure _ Unit _ (iterate_mem_locus_ne_zero C m n l).2).2.2.1 _ (pow_ne_zero _ c0)]
theorem height_nonneg_of_mem_locus (h0 : automorphism_height_estimates) (h : period_comparison_family) (hd : 2 ≤ d) (m : x ∈ period_solution_locus C.J) (n : x ≠ 0) : 0 ≤ transfer_derivation_bounds A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  refine neg_nonpos.1 (small hd (c := c) fun l => ?_)
  linarith [(abs_le.1 ((hc x m n).1 l)).2, (h0 A.toAutomorphismHeightMeasure _ Unit _ (iterate_mem_locus_ne_zero C m n l).2).2.1]
theorem height_iterate_eq_pow_mul (h : period_comparison_family) (hd : 2 ≤ d) (m : x ∈ period_solution_locus C.J) (n : x ≠ 0) (k : ℕ) : transfer_derivation_bounds A C ((ev C.F)^[k] x) = d ^ k * transfer_derivation_bounds A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  have e : ∀ l, |(d : ℝ) ^ l * (transfer_derivation_bounds A C ((ev C.F)^[k] x) - d ^ k * transfer_derivation_bounds A C x)| ≤ 2 * c := fun l => by
    have h1 := abs_le.1 ((hc x m n).1 (l + k))
    have h2 := abs_le.1 ((hc _ (iterate_mem_locus_ne_zero C m n k).1 (iterate_mem_locus_ne_zero C m n k).2).1 l)
    rw [Function.iterate_add_apply, pow_add] at h1
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (small hd (c := 2 * c) fun l => ?_))
  simpa [abs_mul] using e l
abbrev exists_bounded_homogeneous_matrix (p : Ideal (PadicComplexValuation C.κ)) := cont_diff_at_smul_fderiv_apply A p (fun _ : Unit => C) fun _ => X
theorem ev_variable : ev (X : ι → PadicComplexValuation ι) = id := by ext x k; simp [ev]
theorem filter_eq_gen_inf_comap (p : Ideal (PadicComplexValuation C.κ)) : exists_bounded_homogeneous_matrix A C p = gen p ⊓ Filter.comap (transfer_derivation_bounds A C) (𝓝 0) := by simp [exists_bounded_homogeneous_matrix, cont_diff_at_smul_fderiv_apply, ev_variable]
theorem small_points_ne_bot_iff (p : Ideal (PadicComplexValuation C.κ)) : (exists_bounded_homogeneous_matrix A C p).NeBot ↔ ∀ ε > 0, ∃ᶠ x in gen p, |transfer_derivation_bounds A C x| < ε := by
  rw [filter_eq_gen_inf_comap, inf_comm, (Metric.nhds_basis_ball.comap _).inf_neBot_iff]
  simp only [frequently_iff]
  exact forall₂_congr fun ε _ => forall₂_congr fun s _ => exists_congr fun x => by simp [and_comm]
end cn

theorem frame_generator_lift_property {p : Ideal (PadicComplexValuation ι)} {g : PadicComplexValuation ι} (h : g ∉ p) : ∀ᶠ x in gen p, x ∈ period_solution_locus p ∧ eval x g ≠ 0 :=
  mem_iInf_of_mem g (mem_iInf_of_mem h (mem_principal_self _))
def iterate_coordinate (F : ι → PadicComplexValuation ι) (n : ℕ) (k : ι) : PadicComplexValuation ι := (bind₁ F)^[n] (X k)
theorem bind_iterate_eq_iterate_bind (F : ι → PadicComplexValuation ι) (n : ℕ) (P : PadicComplexValuation ι) : bind₁ (iterate_coordinate F n) P = (bind₁ F)^[n] P := by
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun (algHom_ext fun k => by rw [bind₁_X_right, AlgHom.coe_pow]; rfl) P
theorem iterate_comap_bind (F : ι → PadicComplexValuation ι) (n : ℕ) (p : Ideal (PadicComplexValuation ι)) : (Ideal.comap (bind₁ F))^[n] p = p.comap (bind₁ (iterate_coordinate F n)) := by
  ext P
  rw [Ideal.mem_comap, bind_iterate_eq_iterate_bind]
  induction n generalizing P with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', Ideal.mem_comap, h, Function.iterate_succ_apply]
theorem eval_bind_2 {κ : Type} (a : κ → PadicComplexValuation ι) (x : ι → ℂ) (P : PadicComplexValuation κ) : eval x (bind₁ a P) = eval (ev a x) P := aeval_bind₁ x a P
theorem eval_iterate (F : ι → PadicComplexValuation ι) (n : ℕ) (x : ι → ℂ) : ev (iterate_coordinate F n) x = (ev F)^[n] x := by
  induction n generalizing x with
  | zero => exact congrFun ev_variable x
  | succ n h =>
    rw [Function.iterate_succ_apply, ← h]
    funext k
    rw [ev, iterate_coordinate, Function.iterate_succ_apply', eval_bind_2]; rfl
theorem homogeneous_iterate_of_homogeneous {F : ι → PadicComplexValuation ι} {d : ℕ} (h : ∀ k, (F k).IsHomogeneous d) (n : ℕ) (k : ι) : (iterate_coordinate F n k).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X _ _
  | succ n ih => rw [iterate_coordinate, Function.iterate_succ_apply', pow_succ']; exact ih.aeval F h
theorem homogeneous_comap_bind {κ : Type} {a : κ → PadicComplexValuation ι} {e : ℕ} (e0 : 0 < e) (h : ∀ k, (a k).IsHomogeneous e) {p : Ideal (PadicComplexValuation ι)} (hp : Hom p) :
    Hom (p.comap (bind₁ a)) := fun P m j => by
  have := hp _ m (e * j)
  have H : ∀ i, bind₁ a (homogeneousComponent i P) ∈ homogeneousSubmodule ι ℂ (e * i) := fun i => (homogeneousComponent_isHomogeneous i P).aeval a h
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_eq_single j] at this
  · rwa [homogeneousComponent_of_mem (H j), ite_eq_left rfl] at this
  · intro i _ n
    rw [homogeneousComponent_of_mem (H i), ite_eq_right fun z => n (Nat.eq_of_mul_eq_mul_left e0 z).symm]
  · intro n
    rw [homogeneousComponent_eq_zero j P (by simpa using n), map_zero, map_zero]

abbrev height_estimate_of_quartic_duplication (p : Ideal (PadicComplexValuation ι)) (o : ι) : Ideal (PadicComplexValuation ι) := p ⊔ .span {X o - 1}
theorem variable_sub_one_mem (p : Ideal (PadicComplexValuation ι)) (o : ι) : X o - 1 ∈ height_estimate_of_quartic_duplication p o := Ideal.mem_sup_right (Ideal.subset_span rfl)
theorem exists_homogeneous_specialization (o : ι) (P : PadicComplexValuation ι) : ∃ (D : ℕ) (H : PadicComplexValuation ι), H.IsHomogeneous D ∧ ∀ q : Ideal (PadicComplexValuation ι), X o - 1 ∈ q → (H ∈ q ↔ P ∈ q) := by
  obtain ⟨D, H, h, e⟩ := IntegralPolynomialCoefficients.exists_homogeneous_substitution o P
  refine ⟨D, H, h, fun q m => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e _ _ ((Ideal.Quotient.eq.2 m).trans (map_one _))]
theorem eq_dehomogenization_of_homogeneous_iff {p q : Ideal (PadicComplexValuation ι)} {o : ι} (hp : Hom p) (m : X o - 1 ∈ q) (h : ∀ e (P : PadicComplexValuation ι), P.IsHomogeneous e → (P ∈ q ↔ P ∈ p)) :
    q = height_estimate_of_quartic_duplication p o := by
  refine le_antisymm (fun P n => ?_) (sup_le (fun P n => ?_) ((Ideal.span_singleton_le_iff_mem _).2 m))
  · obtain ⟨D, H, hH, e⟩ := exists_homogeneous_specialization o P
    exact (e _ (variable_sub_one_mem p o)).1 (Ideal.mem_sup_left ((h _ _ hH).1 ((e q m).2 n)))
  · rw [← sum_homogeneousComponent P]
    exact sum_mem fun j _ => (h _ _ (homogeneousComponent_isHomogeneous j P)).2 (hp P n j)
theorem mem_vanishing_ideal_div_iff {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ι → Ω} {c : Ω} (n : c ≠ 0) {e : ℕ} {P : PadicComplexValuation ι} (h : P.IsHomogeneous e) :
    P ∈ eval_eq_zero_of_mapped_theta_vanishing ℂ (fun k => y k / c) ↔ P ∈ eval_eq_zero_of_mapped_theta_vanishing ℂ y := by
  simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, div_eq_mul_inv]
  rw [IntegralPolynomialCoefficients.hom h, mul_eq_zero, or_iff_left (pow_ne_zero _ (inv_ne_zero n))]
theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top {p : Ideal (PadicComplexValuation ι)} (h : p.IsPrime) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), eval_eq_zero_of_mapped_theta_vanishing ℂ y = p := by
  let f := (IsScalarTower.toAlgHom ℂ (PadicComplexValuation ι ⧸ p) (FractionRing (PadicComplexValuation ι ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun P => ?_⟩
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← aeval_unique f]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (PadicComplexValuation ι ⧸ p) (FractionRing (PadicComplexValuation ι ⧸ p)))).trans Ideal.Quotient.eq_zero_iff_mem
theorem transport_locus_eq_normalized_slice (τ : ProductFieldAutomorphism) (p : Ideal (PadicComplexValuation ι)) (o : ι) : period_solution_locus (transport_ideal τ (height_estimate_of_quartic_duplication p o)) = {x ∈ period_solution_locus (transport_ideal τ p) | x o = 1} := by
  ext x
  simp [period_solution_locus, transport_ideal, Ideal.map_sup, Ideal.map_span, eval_eq_zero_of_mapped_theta_vanishing, sub_eq_zero]
theorem prime_contains_normalizing_relation {d : ℕ} (C : PeriodGrowthBounds d) {q : Ideal (PadicComplexValuation C.κ)} (h : q.IsPrime) {o : C.κ} (m : X o - 1 ∈ q) :
    ContainsSpecialLinear_1 q (exists_ring_model_of_product_independence (fun _ : Unit => C) (fun _ => X) 0) := by
  refine ⟨0, 1, 1, one_ne_zero, ?_, ⟨{1}, by simp [Submodule.one_eq_span]⟩, ?_⟩
  · rw [Submodule.one_eq_span, Ne, Submodule.span_singleton_eq_bot]; exact one_ne_zero
  rw [← Submodule.one_eq_span, one_mul, mul_one, mul_one, zero_add, pow_one]
  refine Submodule.span_mono ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨fun _ => o, by simpa [exists_ring_model_of_product_independence, vanishing_of_homogeneous_saturation] using Ideal.Quotient.eq.2 m⟩
  · exact ⟨fun _ => k, by simp [exists_ring_model_of_product_independence, vanishing_of_homogeneous_saturation]⟩
theorem admissible_height_set_of_subset {S T : Set ℕ} (l : S ⊆ T) (h : A.is_admissible_height_set T) : A.is_admissible_height_set S := squeeze_zero (fun _ => by positivity) (fun n =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ l) ((Set.finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)) h
theorem filter_condition_congr_ae {A : ConjugateIntegralOrder} {p : Ideal (PadicComplexValuation ι)} {𝓕 : Filter (ι → ℂ)} {μ μ' : NatBoundIndex ι} (h : ideal_filter_condition A p 𝓕 μ) (e : ∀ᵐ τ ∂A.P, μ' τ = μ τ) :
    ideal_filter_condition A p 𝓕 μ' := by
  refine ⟨⟨?_, fun ψ => (h.1.2.1 ψ).congr (e.mono fun τ z => by simp only [z]), fun g n => ?_⟩, fun χ ψ w => (h.2 χ ψ w).congr fun y => ?_⟩
  · filter_upwards [h.1.1, e] with τ a b using b ▸ a
  · filter_upwards [h.1.2.2 g n, e] with τ a b using b ▸ a
  · exact integral_congr_ae (e.mono fun τ z => by simp only [z])
end Ana_100.EvaluationMap
