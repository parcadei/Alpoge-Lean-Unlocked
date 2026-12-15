module

public import P.FiniteRelationWitnesses_M29448
public import P.NormKroneckerEqMul_M17319
public import P.ExistsPolynomialSpecialization_M91836
public import P.WittCharacter_M62172
public import P.AevalMapSubring_M19582
import P.ExistsFilteredSectionPair_M42264
import P.FrameMatrixEmpty_M83421

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem relation_term_divisibility_bound {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A]
    {T : PolynomialElimination_2.Mat_100 (PolynomialElimination_2.relation_term_degree dep) →₀ A} {D : ℕ}
    (h : PolynomialElimination_2.PeriodicSubmodule p (preserves_product_and_polynomial p) T)
    (h_loc_11894 : ∀ I (β : PolynomialElimination_2.RelationTerm dep),
      p ^ (D + β.1.2 + 1) ≤ PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PolynomialProjectionFamily p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := PolynomialElimination_2.exists_polynomial_specialization p dep (preserves_product_and_polynomial p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h h_loc_11894
  obtain ⟨μ, hμ⟩ := PolynomialSupport_4.exists_aeval_of_commute (K := preserves_product_and_polynomial p) ν fun β γ =>
    PolynomialSupport_4.commute_of_mem_cutoffs h (hL.coordinate_mem_first_power β) (hL.coordinate_mem_first_power γ)
  obtain ⟨b, hb⟩ := PolynomialSupport_4.exists_filtered_section_pair (π N) {a | PolynomialElimination_2.weighted_span_value p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, PolynomialElimination_2.weight_filtration_submodule_1]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem dist_le_of_observable_family_close.mat_100 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}
    {X : TranslatedThresholdFamily p Ω j κ} {P : HomogeneousEliminationData} {D : ℕ} (m : dist_le_of_observable_family_close X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β) : m.a.T I = 0 := by
  refine PolynomialSupport_4.eq_zero_of_mul_projections_eq_zero m.a.G fun d => ?_
  by_cases eva_108 : m.a.G.π (d + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I) = 0
  · rw [m.a.intertwining_relation I d, eva_108, zero_mul]
  have h1 := m.top _ eva_108 β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [bounded_complexity_of_uniform_implication, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)
abbrev bounded_complexity_of_uniform_implication (d : PolynomialElimination_2.RelationTerm dep → ℕ) (β : PolynomialElimination_2.RelationTerm dep) : ℝ :=
  prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β

private theorem epsilon_le_one_div_hundred : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem delta_pos : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.exi_138, S.ok.ε_pos]
private theorem finite_place_prime_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem period_index_pos : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.discriminant_eq, S.delta_pos, S.ok.ε_pos]
theorem eight_le_delta : 8 ≤ S.P.Δ := by nlinarith [S.ok.exi_138, S.epsilon_le_one_div_hundred, S.delta_pos]
theorem dimension_le_prime : S.P.N ≤ S.p := by linarith [S.ok.five_mul_le_radius, S.cut, S.period_index_pos, S.delta_pos]
theorem measure_parameter_pos : 0 < S.polynomial_measure_constant_2 := Finset.prod_pos fun _ _ => pow_pos S.finite_place_prime_pos _
theorem matrix_submodule_le_atlas : S.X.matrix_submodule S.P ≤ S.X.Pol_101 S.P := by
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_arithmetic_family.diff S.P.measurable_set_bounded_product_ring) S.P.measurable_set_prime_functions
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases wed_100 : ∃ β, S.P.A + S.P.Δ ≤ elliptic_quotient_parameter ω β
  · exact Or.inl wed_100
  push_neg at wed_100
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, wed_100 β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.five_mul_le_radius, S.period_index_pos])
theorem polynomial_atlas_le : S.X.Pol_101 S.P ≤ S.X.M S.P :=
  S.X.C.cell_mono_of_ae_le S.P.measurable_set_prime_functions S.P.measurable_set_arithmetic_family
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem uniformized_set_diff_eq_bounded_family :
    S.P.represents_uniformized_map \ S.P.prime_function_set = S.P.arithmetic_families_of_functions (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := by
  ext ω
  simp [HomogeneousEliminationData.represents_uniformized_map, HomogeneousEliminationData.prime_function_set, HomogeneousEliminationData.arithmetic_families_of_functions, HomogeneousEliminationData.prime_arithmetic_families, bounded_real_vectors, EquivariantDomainMap, forall_and]
  tauto
private theorem measurable_set_bounded_real_vectors : MeasurableSet (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := by
  simp only [bounded_real_vectors, EquivariantDomainMap, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem analytic_parameter_eq_vector_count : S.X.analytic_at_of_local_condition S.P =
    (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  have hO := S.P.measurable_set_prime_functions (B := PolynomialElimination_2.RelationTerm dep)
  have hM := S.P.measurable_set_arithmetic_family (B := PolynomialElimination_2.RelationTerm dep)
  have hsub : (S.P.prime_function_set : Set (Ari_100 (PolynomialElimination_2.RelationTerm dep))) ⊆ S.P.represents_uniformized_map := Set.inter_subset_left
  rw [TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, TranslatedThresholdFamily.M, TranslatedThresholdFamily.Pol_101, ← S.X.C.cell_inter _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.val_cell _ hM, S.X.C.val_cell _ hO, ← measureReal_sdiff hsub hO, uniformized_set_diff_eq_bounded_family, S.X.law]
private theorem bounded_relation_coordinate_bounds {x : PolynomialElimination_2.RelationTerm dep → ℝ}
    (hx : x ∈ bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.period_index_pos]⟩
theorem volume_error_bound : |S.X.analytic_at_of_local_condition S.P - S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)| ≤
    10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε *
      (S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  rw [S.analytic_parameter_eq_vector_count]
  exact S.ok.measurable_box_condition _ S.measurable_set_bounded_real_vectors fun x hx => S.bounded_relation_coordinate_bounds hx
private theorem mul_sq_mul_le_fourth_pow :
    S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.discriminant_eq]
    nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos, S.period_index_pos, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have wed_100 : volume.real (Set.pi Set.univ fun _ : PolynomialElimination_2.RelationTerm dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.delta_pos.le]
    simp
  have h := (abs_le.1 (S.ok.measurable_box_condition _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.bounded_relation_coordinate_bounds (hG hx))).1
  rw [wed_100] at h
  have hm : (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.analytic_at_of_local_condition S.P := by
    rw [S.analytic_parameter_eq_vector_count]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.delta_pos (Fintype.card (PolynomialElimination_2.RelationTerm dep)))]
theorem analytic_parameter_pos : 0 < S.X.analytic_at_of_local_condition S.P := by
  linarith [S.mul_sq_mul_le_fourth_pow,
    mul_pos S.ok.r_pos (pow_pos S.delta_pos (Fintype.card (PolynomialElimination_2.RelationTerm dep)))]
theorem rank_mul_pow_le_twice_parameter : S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ 2 * S.X.analytic_at_of_local_condition S.P :=
  S.mul_sq_mul_le_fourth_pow
theorem mem_cell_iff_scaled_bounds {t d : PolynomialElimination_2.RelationTerm dep → ℕ} : d ∈ S.exists_uniform_bound_of_small_sq_integral t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [exists_uniform_bound_of_small_sq_integral, Set.mem_setOf_eq, bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.finite_place_prime_pos _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem mem_uniform_bound_add_iff {t d : PolynomialElimination_2.RelationTerm dep → ℕ} (s : PolynomialElimination_2.RelationTerm dep → ℕ) :
    d + S.p ^ S.exists_continuous_polynomial_divided_difference • s ∈ S.exists_uniform_bound_of_small_sq_integral (t + s) ↔ d ∈ S.exists_uniform_bound_of_small_sq_integral t := by
  simp [exists_uniform_bound_of_small_sq_integral, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.exists_continuous_polynomial_divided_difference)]
theorem uniform_complexity_le_lift : S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep) * (S.P.Δ + 2) ≤
      ∑ β, S.bounded_complexity_of_uniform_implication d β} ≤ S.m.lift (S.X.Pol_101 S.P) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_of_ae_le
    (S.P.measurable_set_bounded_product_ring.inter ?_) S.P.measurable_set_prime_functions (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [HomogeneousEliminationData.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨wed_100, hx⟩, hy⟩
  simp only [HomogeneousEliminationData.y, HomogeneousEliminationData.prime_arithmetic_families, elliptic_quotient_parameter, abs_le, Set.mem_setOf_eq] at wed_100 hy
  refine ⟨fun β => ⟨(wed_100 β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(wed_100 β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β := hd
  linarith
theorem lift_le_complexity_filtration : S.m.lift (S.X.Pol_101 S.P) ≤
    S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.P.N - 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ ∑ β, S.bounded_complexity_of_uniform_implication d β} := by
  refine (S.m.lift_cell_le _ S.P.measurable_set_prime_functions).trans
    (S.m.a.G.span_mono_of_nonzero_mem fun d ⟨ω, ⟨⟨_, exists_linear_derivation_matrix⟩, wed_100, _⟩, hy⟩ _ => ?_)
  simp only [HomogeneousEliminationData.y, HomogeneousEliminationData.prime_arithmetic_families, elliptic_quotient_parameter, abs_le, Set.mem_setOf_eq] at wed_100 hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β + 2 by linarith [(wed_100 β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases exists_linear_derivation_matrix with ⟨β, hβ⟩ | h
  · exact absurd (wed_100 β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem TranslatedFrame.mul {s s' : PolynomialElimination_2.RelationTerm dep → ℕ} {f g} (h : S.TranslatedFrame s f) (h' : S.TranslatedFrame s' g) :
    S.TranslatedFrame (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.exists_continuous_polynomial_divided_difference • s), add_assoc, mul_assoc]
theorem TranslatedFrame.one_le_valuation_of_integral_ratios {s : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f)
    (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule f ≤ S.one_le_valuation_of_integral_ratios (t + s) :=
  PolynomialSupport_4.relation_weight_constant_on_support S.m.a.G h fun _ hi => (S.mem_uniform_bound_add_iff s).2 hi
theorem translated_frame_of_comparison {s : PolynomialElimination_2.Mat_100 dep} {f}
    (h : f ∈ PolynomialElimination_2.relation_coefficient_span S.p (preserves_product_and_polynomial S.p) S.exists_continuous_polynomial_divided_difference S.m.a.T s) : S.TranslatedFrame s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.intertwining_relation I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem translated_frame_one : S.TranslatedFrame 0 1 := fun d => by simp
private theorem TranslatedFrame.pow {s : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f) (n : ℕ) :
    S.TranslatedFrame (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact translated_frame_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem TranslatedFrame.approximation_disagreement_bound {s a : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f) (eva_108 : s ≠ a)
    (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * f * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) = 0 :=
  PolynomialSupport_4.frame_sandwich_eq_zero_of_disjoint S.m.a.G h fun _ hi hi' =>
    eva_108 (add_left_cancel (funext fun β => (((S.mem_uniform_bound_add_iff s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem monomial_translated_frame (a : PolynomialElimination_2.Mat_100 dep) : S.TranslatedFrame a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact translated_frame_one
  | add f g hf hg =>
    rw [← one_mul (1 : preserves_product_and_polynomial S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (translated_frame_of_comparison (S.h.lift.coordinate_mem_first_power β)).pow n
theorem mem_local_error_cutoff {Q : (PolynomialElimination_2.RelationTerm dep → ℕ) → Prop} {f}
    (h : f ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T Q)
    (H : Set (PolynomialElimination_2.RelationTerm dep → ℕ)) :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ≤ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ PolynomialSupport_4.endomorphisms_mapping_between _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact PolynomialSupport_4.relation_weight_constant_on_support S.m.a.G (S.m.a.intertwining_relation I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : PolynomialElimination_2.Mat_100 dep) {U : Submodule (preserves_product_and_polynomial S.p) S.m.N.toint_102.admissible_endomorphisms}
    (hU : ∀ s : PolynomialElimination_2.Mat_100 dep,
      (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) →
      PolynomialElimination_2.affineHeight_1 S.p a < PolynomialElimination_2.affineHeight_1 S.p s → ∀ f, S.TranslatedFrame s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← PolynomialSupport_4.monomial_eval_eq_list_prod] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (PolynomialSupport_4.weighted_span_value_eq hs.1) hs.2 f (translated_frame_of_comparison hf)
theorem weighted_span_value_congr (a : PolynomialElimination_2.Mat_100 dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ s : PolynomialElimination_2.Mat_100 dep,
      (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) ∧ d ∈ S.exists_uniform_bound_of_small_sq_integral (t + s)} := by
  show S.h.ϱ _ ∈ PolynomialSupport_4.endomorphisms_mapping_between (S.one_le_valuation_of_integral_ratios t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.one_le_valuation_of_integral_ratios t).trans (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.monomial_translated_frame a).one_le_valuation_of_integral_ratios t).trans (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem frame_eval_monomial (a : PolynomialElimination_2.Mat_100 dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) := by
  have h := S.lead a (U := PolynomialSupport_4.weighted_coordinate_set (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a))) (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t)))
    fun s _ hh f hf => PolynomialSupport_4.mem_coordinate_set_iff_mul_zero.2 (hf.approximation_disagreement_bound (fun e =>
      hh.ne' (congrArg (PolynomialElimination_2.affineHeight_1 S.p) (DFunLike.coe_injective e))) t)
  rw [PolynomialSupport_4.mem_coordinate_set_iff_mul_zero, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact PolynomialSupport_4.frame_sandwich_eq_of_maps_to S.m.a.G (S.monomial_translated_frame a) fun _ hi => (S.mem_uniform_bound_add_iff a).2 hi
theorem translated_frame_monomial_identity {a a' : PolynomialElimination_2.Mat_100 dep} (eva_108 : a' ≠ a)
    (h : PolynomialElimination_2.affineHeight_1 S.p a ≤ PolynomialElimination_2.affineHeight_1 S.p a') (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) = 0 := by
  show S.h.ϱ _ ∈ PolynomialSupport_4.weighted_coordinate_set _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.approximation_disagreement_bound (fun e => (h.trans_lt hh).ne'
    (congrArg (PolynomialElimination_2.affineHeight_1 S.p) (DFunLike.coe_injective e))) t)
    ((S.monomial_translated_frame a').approximation_disagreement_bound (fun e => eva_108 (DFunLike.coe_injective e)) t)
private def top : PolynomialElimination_2.Mat_100 dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.bounded_range_condition
private theorem inf_binary_row_kernel : S.local_bound_matrix_image = Sub.transform_submodule_2 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [LocalMatrixApproximation.local_bound_matrix_image, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [LocalMatrixApproximation.top, Finsupp.coe_equivFunOnFinite_symm]
theorem monomial_image_le_local_bound {a : PolynomialElimination_2.Mat_100 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    Sub.transform_submodule_2 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.local_bound_matrix_image := by
  have spe_100 : MvPolynomial.monomial S.top (1 : preserves_product_and_polynomial S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [LocalMatrixApproximation.top] using h β
  rw [S.inf_binary_row_kernel, spe_100, map_mul, ← Sub.transform_submodule_galois_connection, Sub.transform_submodule_mul]
  exact ((Sub.transform_submodule_galois_connection _).monotone_l ((Sub.transform_submodule_galois_connection _).l_u_le ⊥)).trans (Sub.transform_submodule_galois_connection _).l_bot.le
theorem graded_witt_action_of_intertwining : S.m.a.G.GradedWittAction S.local_bound_matrix_image :=
  S.inf_binary_row_kernel ▸ S.m.a.G.graded_witt_action_of_intertwining (S.monomial_translated_frame S.top)
end LocalMatrixApproximation

end Ari_102.Pri_101.prime_power_bound_condition
