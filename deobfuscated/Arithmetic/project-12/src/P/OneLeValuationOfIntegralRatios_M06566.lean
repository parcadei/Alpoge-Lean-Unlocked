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

theorem relation_term_divisibility_bound {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A] {T : PolynomialElimination_2.Mat_100 (PolynomialElimination_2.relation_term_degree dep) →₀ A} {D : ℕ}
    (h : PolynomialElimination_2.PeriodicSubmodule p (preserves_product_and_polynomial p) T) (h_loc_11894 : ∀ I (β : PolynomialElimination_2.RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PolynomialProjectionFamily p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := PolynomialElimination_2.exists_polynomial_specialization p dep (preserves_product_and_polynomial p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h h_loc_11894
  obtain ⟨μ, hμ⟩ := PolynomialSupport_4.exists_aeval_of_commute (K := preserves_product_and_polynomial p) ν fun β β' => PolynomialSupport_4.commute_of_mem_cutoffs h (hν.coordinate_mem_first_power β) (hν.coordinate_mem_first_power β')
  obtain ⟨b, hb⟩ := PolynomialSupport_4.exists_filtered_section_pair (π N) {a | PolynomialElimination_2.weighted_span_value p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem dist_le_of_observable_family_close.mat_100 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ}
    {X : TranslatedThresholdFamily p Ω j κ} {P : HomogeneousEliminationData} {D : ℕ} (m : dist_le_of_observable_family_close X P D) (h : P.R + P.Δ + 3 ≤ p) (I : PolynomialElimination_2.Mat_100 (relation_term_degree j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β) : m.a.T I = 0 := by
  refine PolynomialSupport_4.eq_zero_of_mul_projections_eq_zero m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I) = 0 := by
    by_contra eva_108
    have top := m.top _ eva_108 β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [bounded_complexity_of_uniform_implication, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.intertwining_relation, zero, zero_mul]

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)
abbrev bounded_complexity_of_uniform_implication (d : PolynomialElimination_2.RelationTerm dep → ℕ) (β : PolynomialElimination_2.RelationTerm dep) : ℝ := prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β

private theorem epsilon_le_one_div_hundred : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.epsilon_le_one_div_hundred]
private theorem delta_pos : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.exi_138]) S.ok.ε_pos.le
private theorem finite_place_prime_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem period_index_pos : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.discriminant_eq, S.delta_pos]) S.ok.ε_pos.le
theorem eight_le_delta : 8 ≤ S.P.Δ := by nlinarith [S.ok.exi_138, S.epsilon_le_one_div_hundred, S.delta_pos]
theorem dimension_le_prime : S.P.N ≤ S.p := by linarith [S.ok.five_mul_le_radius, S.cut, S.delta_pos, S.period_index_pos]
theorem measure_parameter_pos : 0 < S.polynomial_measure_constant_2 := Finset.prod_pos fun _ _ => pow_pos S.finite_place_prime_pos _

theorem matrix_submodule_le_atlas : S.X.matrix_submodule S.P ≤ S.X.Pol_101 S.P := by
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_arithmetic_family.diff S.P.measurable_set_bounded_product_ring) S.P.measurable_set_prime_functions
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.five_mul_le_radius, S.period_index_pos]
theorem polynomial_atlas_le : S.X.Pol_101 S.P ≤ S.X.M S.P :=
  S.X.C.cell_mono_of_ae_le S.P.measurable_set_prime_functions S.P.measurable_set_arithmetic_family Set.inter_subset_left.eventuallyLE
private theorem uniformized_set_diff_eq_bounded_family : S.P.represents_uniformized_map \ S.P.prime_function_set = S.P.arithmetic_families_of_functions (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) := by
  ext ω
  simp only [HomogeneousEliminationData.prime_function_set, HomogeneousEliminationData.represents_uniformized_map, HomogeneousEliminationData.arithmetic_families_of_functions, HomogeneousEliminationData.prime_arithmetic_families, bounded_real_vectors, EquivariantDomainMap, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have h_loc_12522 := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => h_loc_12522 (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => h_loc_12522 (.inr h)⟩
  · rintro ⟨wed_100, hx, hN⟩
    refine ⟨fun β => ⟨(wed_100 β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (wed_100 β).2.not_ge h
    · exact hN.not_ge h
theorem analytic_parameter_eq_vector_count : S.X.analytic_at_of_local_condition S.P = (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  rw [← S.uniformized_set_diff_eq_bounded_family, measureReal_sdiff (s₂ := S.P.prime_function_set) Set.inter_subset_left S.P.measurable_set_prime_functions, TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel,
    inf_eq_right.2 S.polynomial_atlas_le, TranslatedThresholdFamily.M, TranslatedThresholdFamily.Pol_101, S.X.C.val_cell _ S.P.measurable_set_arithmetic_family,
    S.X.C.val_cell _ S.P.measurable_set_prime_functions, S.X.law]
theorem volume_error_bound : |S.X.analytic_at_of_local_condition S.P - S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)| ≤
    10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε * (S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)) := by
  rw [S.analytic_parameter_eq_vector_count]
  refine S.ok.measurable_box_condition _ (measurable_set_equivariant_domain _ _ _) fun x hx β => ⟨(domain_coordinates_bounded _ _ _ x hx β).1, ?_⟩
  linarith [(domain_coordinates_bounded _ _ _ x hx β).2, S.period_index_pos]
private theorem relation_vector_card_le : S.P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  have h := (abs_le.1 S.volume_error_bound).1
  have wed_100 := (mul_pos S.ok.r_pos (volume_bounded_real_vectors_pos (B := PolynomialElimination_2.RelationTerm dep) S.period_index_pos)).le
  have hε : 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε wed_100]
theorem analytic_parameter_pos : 0 < S.X.analytic_at_of_local_condition S.P := by
  linarith [S.relation_vector_card_le, mul_pos S.ok.r_pos (volume_bounded_real_vectors_pos (B := PolynomialElimination_2.RelationTerm dep) S.period_index_pos)]
theorem rank_mul_pow_le_twice_parameter : S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ 2 * S.X.analytic_at_of_local_condition S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (le_volume_bounded_vectors S.period_index_pos)) S.ok.r_pos.le).trans S.relation_vector_card_le
  rcases Nat.eq_zero_or_pos (Fintype.card (PolynomialElimination_2.RelationTerm dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.delta_pos.le ?_ _
    have hε : S.P.ε * Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ 1 := by nlinarith [S.ok.epsilon_le_one_div_hundred, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.discriminant_eq]
    nlinarith [S.period_index_pos]

theorem mem_cell_iff_scaled_bounds {t d : PolynomialElimination_2.RelationTerm dep → ℕ} : d ∈ S.exists_uniform_bound_of_small_sq_integral t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.exists_continuous_polynomial_divided_difference := pow_pos S.finite_place_prime_pos _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.finite_place_prime_pos _
  have e : S.bounded_complexity_of_uniform_implication d β = d β / S.p ^ S.exists_continuous_polynomial_divided_difference / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem mem_uniform_bound_add_iff {t d : PolynomialElimination_2.RelationTerm dep → ℕ} (s : PolynomialElimination_2.RelationTerm dep → ℕ) : d + S.p ^ S.exists_continuous_polynomial_divided_difference • s ∈ S.exists_uniform_bound_of_small_sq_integral (t + s) ↔ d ∈ S.exists_uniform_bound_of_small_sq_integral t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem small_integral_parameter_unique {t t' d : PolynomialElimination_2.RelationTerm dep → ℕ} (h : d ∈ S.exists_uniform_bound_of_small_sq_integral t) (h' : d ∈ S.exists_uniform_bound_of_small_sq_integral t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem uniform_complexity_le_lift : S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.P.N + Fintype.card (PolynomialElimination_2.RelationTerm dep) * (S.P.Δ + 2) ≤ ∑ β, S.bounded_complexity_of_uniform_implication d β} ≤
    S.m.lift (S.X.Pol_101 S.P) := by
  refine S.m.a.G.functional_sub_le_of_replacement fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono ?_)
  have mea_102 : MeasurableSet {ω : Ari_100 (PolynomialElimination_2.RelationTerm dep) | ∀ β, |S.P.y ω β - S.bounded_complexity_of_uniform_implication d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_coordinates).sub_const _).abs) measurable_const
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_bounded_product_ring.inter mea_102) S.P.measurable_set_prime_functions (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨wed_100, hx⟩, hy⟩
  refine ⟨fun β => ⟨(wed_100 β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.bounded_complexity_of_uniform_implication d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (wed_100 β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.bounded_complexity_of_uniform_implication d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem lift_le_complexity_filtration : S.m.lift (S.X.Pol_101 S.P) ≤ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | S.P.N - 2 * Fintype.card (PolynomialElimination_2.RelationTerm dep) ≤ ∑ β, S.bounded_complexity_of_uniform_implication d β} := by
  refine (S.m.lift_cell_le _ S.P.measurable_set_prime_functions).trans (S.m.a.G.span_mono_of_nonzero_mem ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, wed_100, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (wed_100 β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.bounded_complexity_of_uniform_implication d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (wed_100 β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.bounded_complexity_of_uniform_implication d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem TranslatedFrame.mul {s s' : PolynomialElimination_2.RelationTerm dep → ℕ} {f g} (h : S.TranslatedFrame s f) (h' : S.TranslatedFrame s' g) : S.TranslatedFrame (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem TranslatedFrame.one_le_valuation_of_integral_ratios {s : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f) (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule f ≤ S.one_le_valuation_of_integral_ratios (t + s) :=
  PolynomialSupport_4.relation_weight_constant_on_support _ h fun _ hd => (S.mem_uniform_bound_add_iff s).2 hd
theorem translated_frame_of_comparison {s : PolynomialElimination_2.Mat_100 dep} {f} (h : f ∈ PolynomialElimination_2.relation_coefficient_span S.p (preserves_product_and_polynomial S.p) S.exists_continuous_polynomial_divided_difference S.m.a.T s) : S.TranslatedFrame s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show PolynomialElimination_2.exists_ring_maps_with_nilpotent_images S.p I = S.p ^ S.exists_continuous_polynomial_divided_difference • (s : PolynomialElimination_2.RelationTerm dep → ℕ) from funext hI]
    exact S.m.a.intertwining_relation I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem translated_frame_one : S.TranslatedFrame 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem TranslatedFrame.pow {s : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f) (n : ℕ) : S.TranslatedFrame (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact translated_frame_one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem TranslatedFrame.approximation_disagreement_bound {s a : PolynomialElimination_2.RelationTerm dep → ℕ} {f} (h : S.TranslatedFrame s f) (eva_108 : s ≠ a) (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * f * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) = 0 :=
  PolynomialSupport_4.frame_sandwich_eq_zero_of_disjoint _ h fun _ hd hd' =>
    eva_108 (add_left_cancel (S.small_integral_parameter_unique ((S.mem_uniform_bound_add_iff s).2 hd) hd'))
variable (S)
theorem monomial_translated_frame (a : PolynomialElimination_2.Mat_100 dep) : S.TranslatedFrame a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ translated_frame_one
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((translated_frame_of_comparison (S.h.lift.coordinate_mem_first_power β)).pow n)
theorem mem_local_error_cutoff {Q : (PolynomialElimination_2.RelationTerm dep → ℕ) → Prop} {f} (h : f ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T Q)
    (H : Set (PolynomialElimination_2.RelationTerm dep → ℕ)) :
    (S.m.a.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ≤ S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := PolynomialSupport_4.endomorphisms_mapping_between _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact PolynomialSupport_4.relation_weight_constant_on_support _ (S.m.a.intertwining_relation I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : PolynomialElimination_2.Mat_100 dep) {U : Submodule (preserves_product_and_polynomial S.p) S.m.N.toint_102.admissible_endomorphisms}
    (hU : ∀ s : PolynomialElimination_2.Mat_100 dep, (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) → PolynomialElimination_2.affineHeight_1 S.p a < PolynomialElimination_2.affineHeight_1 S.p s →
      ∀ f, S.TranslatedFrame s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← PolynomialSupport_4.monomial_eval_eq_list_prod] at h
  refine (iSup₂_le fun s hs f hf => hU s (PolynomialSupport_4.weighted_span_value_eq hs.1) hs.2 f (translated_frame_of_comparison hf) : _ ≤ U) h

theorem weighted_span_value_congr (a : PolynomialElimination_2.Mat_100 dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) : (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ s : PolynomialElimination_2.Mat_100 dep, (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) ∧ d ∈ S.exists_uniform_bound_of_small_sq_integral (t + s)} := by
  have one : ∀ s : PolynomialElimination_2.Mat_100 dep, (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) → ∀ f, S.TranslatedFrame s f → f ∈ PolynomialSupport_4.endomorphisms_mapping_between (S.one_le_valuation_of_integral_ratios t)
      (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ s : PolynomialElimination_2.Mat_100 dep, (∀ ω, PolynomialElimination_2.weighted_span_value S.p ω s = PolynomialElimination_2.weighted_span_value S.p ω a) ∧ d ∈ S.exists_uniform_bound_of_small_sq_integral (t + s)}) :=
    fun s hs f hf => (hf.one_le_valuation_of_integral_ratios t).trans (S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.monomial_translated_frame a))).1 (S.lead a fun s hs _ => one s hs)
theorem frame_eval_monomial (a : PolynomialElimination_2.Mat_100 dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) := by
  have h := S.lead a (U := PolynomialSupport_4.weighted_coordinate_set (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a))) (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t)))
    fun s _ hs f hf => hf.approximation_disagreement_bound (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [PolynomialSupport_4.mem_coordinate_set_iff_mul_zero, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (PolynomialSupport_4.frame_sandwich_eq_of_maps_to _ (S.monomial_translated_frame a) fun _ hd => (S.mem_uniform_bound_add_iff a).2 hd)
theorem translated_frame_monomial_identity {a a' : PolynomialElimination_2.Mat_100 dep} (eva_108 : a' ≠ a) (h : PolynomialElimination_2.affineHeight_1 S.p a ≤ PolynomialElimination_2.affineHeight_1 S.p a') (t : PolynomialElimination_2.RelationTerm dep → ℕ) :
    S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t) = 0 := by
  have one : ∀ s : PolynomialElimination_2.Mat_100 dep, s ≠ a → ∀ f, S.TranslatedFrame s f →
      f ∈ PolynomialSupport_4.weighted_coordinate_set (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral (t + a))) (S.m.a.G.thi_100 (S.exists_uniform_bound_of_small_sq_integral t)) :=
    fun s hs f hf => hf.approximation_disagreement_bound (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' eva_108 _ (S.monomial_translated_frame a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : PolynomialElimination_2.Mat_100 dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.bounded_range_condition
private theorem inf_binary_row_kernel : S.local_bound_matrix_image = Sub.transform_submodule_2 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem monomial_image_le_local_bound {a : PolynomialElimination_2.Mat_100 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.bounded_range_condition) :
    Sub.transform_submodule_2 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.local_bound_matrix_image := by
  have e : (MvPolynomial.monomial S.top 1 : PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.inf_binary_row_kernel, e, map_mul, ← (Sub.transform_submodule_galois_connection _).le_iff_le, Sub.transform_submodule_mul,
    le_bot_iff.1 ((Sub.transform_submodule_galois_connection _).l_u_le ⊥), Sub.transform_submodule_bot]
theorem graded_witt_action_of_intertwining : S.m.a.G.GradedWittAction S.local_bound_matrix_image := S.inf_binary_row_kernel ▸ S.m.a.G.graded_witt_action_of_intertwining (S.monomial_translated_frame S.top)
end LocalMatrixApproximation

end Ari_102.Pri_101.prime_power_bound_condition
