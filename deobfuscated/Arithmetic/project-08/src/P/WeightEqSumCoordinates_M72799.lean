import P.MeasureBoundOfPrimeDecomposition_M57609
import P.ExistsPolynomialSpecialization_M91836
import P.ExistsFilteredSectionPair_M42264
import P.FrameMatrixEmpty_M83421

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial Ari_100 exists_bounded_eliminant_of_invariant_family MonodromySubspaceConditions PeriodicTranslationRepresentation TranslatedThresholdFamily HomogeneousEliminationData complex_coordinate_components transform_germ_unique)
open Ari_102.Pri_101.prime_power_bound_condition.PolynomialSupport_4 (frame_matrix_empty frame_sandwich_eq_of_maps_to frame_sandwich_eq_zero_of_disjoint
  eq_zero_of_mul_projections_eq_zero relation_weight_constant_on_support endomorphisms_mapping_between commute_of_mem_cutoffs weighted_span_value_eq)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 integer_witt_lift weighted_span_value affineHeight_1 coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Lift local_sq_error_cutoff_estimate relation_coefficient_span exists_ring_maps_with_nilpotent_images val)

section ultrascale_compatible
variable {K : Type} [Field K] {N : Fin_101.{0} K} {B : Type}

private def scaled_degree (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem quotient_add_prime_pow_smul {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    scaled_degree p D (d + p ^ D • s) = scaled_degree p D d + s :=
  funext fun β => by
    simp only [scaled_degree, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem frame_matrix_indicator_preimage (p : ℕ) (G : MonodromySubspaceConditions N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (scaled_degree p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.thi_100 (scaled_degree p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem finsupp_sum_ite_singleton {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem map_mass_eq_preimage_mass (p : ℕ) (G : MonodromySubspaceConditions N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (scaled_degree p D) G.π t = G.thi_100 (scaled_degree p D ⁻¹' {t}) := by
  rw [← frame_matrix_indicator_preimage]
  classical
  convert (finsupp_sum_ite_singleton _ t).symm

private def truncate_monodromy_conditions (p : ℕ) (G : MonodromySubspaceConditions N (B → ℕ)) (D : ℕ) : MonodromySubspaceConditions N (B → ℕ) where
  π := Finsupp.mapDomain (scaled_degree p D) G.π
  idem t := by rw [map_mass_eq_preimage_mass, G.frame_matrix_mul, Set.inter_self]
  ske_100 t t' h := by
    rw [map_mass_eq_preimage_mass, map_mass_eq_preimage_mass, G.frame_matrix_mul, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      frame_matrix_empty]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem pushforward_mass_apply (p : ℕ) (G : MonodromySubspaceConditions N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (truncate_monodromy_conditions p G D).π t = G.thi_100 (scaled_degree p D ⁻¹' {t}) :=
  map_mass_eq_preimage_mass p G D t

private theorem pushforward_measure_apply (p : ℕ) (G : MonodromySubspaceConditions N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (truncate_monodromy_conditions p G D).fg_adjoin_and_is_transcendence_basis H = G.fg_adjoin_and_is_transcendence_basis (scaled_degree p D ⁻¹' H) := by
  change Sub.transform_submodule ((truncate_monodromy_conditions p G D).thi_100 H) ⊤ = Sub.transform_submodule (G.thi_100 _) ⊤
  rw [← frame_matrix_indicator_preimage]
  rfl

private theorem transform_frame_le_self {ι : Type} {G : MonodromySubspaceConditions N ι} {S : N.Sub Unit} (h : G.GradedWittAction S)
    (s : Set ι) : S.transform_submodule (G.thi_100 s) ≤ S := by
  classical
  unfold MonodromySubspaceConditions.thi_100 Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.transform_submodule f ≤ S)
    (fun f g hf hg => (Sub.transform_add_le_sup f g S).trans (sup_le hf hg))
    ((Sub.transform_zero S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.transform_zero S).trans_le bot_le

private theorem graded_witt_action_shift {p D : ℕ} {G : MonodromySubspaceConditions N (B → ℕ)} {S : N.Sub Unit} (h : G.GradedWittAction S) :
    (truncate_monodromy_conditions p G D).GradedWittAction S :=
  fun t => by rw [pushforward_mass_apply]; exact transform_frame_le_self h _

private theorem mul_projection_eq_shift_mul {p : ℕ} (hp : 0 < p) {G : MonodromySubspaceConditions N (B → ℕ)} {D : ℕ} {f : N.toint_102.admissible_endomorphisms}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (truncate_monodromy_conditions p G D).π t = (truncate_monodromy_conditions p G D).π (t + s) * f := by
  rw [pushforward_mass_apply, pushforward_mass_apply]
  set A := scaled_degree p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ scaled_degree p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, quotient_add_prime_pow_smul hp]
    exact add_left_inj s
  have split : G.thi_100 A + G.thi_100 Aᶜ = 1 := by
    rw [← G.frame_matrix_disjoint_union disjoint_compl_right, Set.union_compl_self, G.frame_measure_univ]
  calc f * G.thi_100 A = G.thi_100 (scaled_degree p D ⁻¹' {t + s}) * f * G.thi_100 A :=
        (frame_sandwich_eq_of_maps_to G h fun d hd => (mem d).2 hd).symm
    _ = G.thi_100 (scaled_degree p D ⁻¹' {t + s}) * f * (G.thi_100 A + G.thi_100 Aᶜ) := by
        rw [mul_add, frame_sandwich_eq_zero_of_disjoint (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end ultrascale_compatible

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem relation_weight_le_add_one (D : ℕ) (d : RelationTerm dep → ℕ) (β : RelationTerm dep) :
    relation_multiplicity_div_pow p (scaled_degree p D d) β ≤ Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β ∧
      Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β ≤ relation_multiplicity_div_pow p (scaled_degree p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have matrix_comparison_of_local_data : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one matrix_comparison_of_local_data).2 hk
  simp only [relation_multiplicity_div_pow, scaled_degree]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo matrix_comparison_of_local_data.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi matrix_comparison_of_local_data.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem relation_weight_error_le_add_one {D : ℕ} {d : RelationTerm dep → ℕ} {β : RelationTerm dep} {y r : ℝ}
    (h : |y - Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β| ≤ r) :
    |y - relation_multiplicity_div_pow p (scaled_degree p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := relation_weight_le_add_one (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem shifted_complexity_bound {D : ℕ} {d w : RelationTerm dep → ℕ} {β : RelationTerm dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D (d + w) β ≤
      Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D (d + w) β =
      Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measure_complexity_sublevel_bound (P : HomogeneousEliminationData) (a : RelationTerm dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : Ari_100 (RelationTerm dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_coordinates).sub_const _).abs) measurable_const

variable {N : Fin_101.{0} (preserves_product_and_polynomial p)}

omit [Finite ι] in
private theorem local_square_error_cutoff_mono {E : Type} [Ring E] [Algebra (preserves_product_and_polynomial p) E] {C : RelationTerm dep → ℕ}
    {t : Mat_100 C →₀ E} {Q Q' : (RelationTerm dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) t Q ≤ local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem mul_projection_eq_scaled_shift_mul (a : PeriodicTranslationRepresentation N (transform_germ_unique dep)) {D : ℕ} {s : Mat_100 dep} {f : N.toint_102.admissible_endomorphisms}
    (h : f ∈ relation_coefficient_span p (preserves_product_and_polynomial p) D a.T s) (d : RelationTerm dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show exists_ring_maps_with_nilpotent_images p I = p ^ D • (s : RelationTerm dep → ℕ) from funext hI]
    exact a.intertwining_relation I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem norm_submodule_le_generated_span (a : PeriodicTranslationRepresentation N (transform_germ_unique dep)) {Q : (RelationTerm dep → ℕ) → Prop}
    {f : N.toint_102.admissible_endomorphisms} (h : f ∈ local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) a.T Q) (H : Set (RelationTerm dep → ℕ)) :
    (a.G.fg_adjoin_and_is_transcendence_basis H).transform_submodule f ≤ a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := endomorphisms_mapping_between _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact relation_weight_constant_on_support _ (a.intertwining_relation I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem eq_zero_of_local_cutoff_estimate (a : PeriodicTranslationRepresentation N (transform_germ_unique dep)) {Q : (RelationTerm dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toint_102.admissible_endomorphisms} (h : f ∈ local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (preserves_product_and_polynomial p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (preserves_product_and_polynomial p)).2
    (eq_zero_of_mul_projections_eq_zero a.G fun d => by rw [a.intertwining_relation, hQ d _ hI, zero_mul])

variable {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} {X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ} {P : HomogeneousEliminationData} {D : ℕ} {η : ℝ}

private theorem threshold_coefficient_eq_zero_of_weight (g : ThresholdMeasureWitness X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : Mat_100 (Ari_102.Pri_101.prime_power_bound_condition.relation_term_degree (transform_germ_unique dep))) (β : RelationTerm dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine eq_zero_of_mul_projections_eq_zero g.a.G fun d => ?_
  have zero : g.a.G.π (d + exists_ring_maps_with_nilpotent_images p I) = 0 := by
    by_contra eva_108
    have top := g.L.top _ eva_108 β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + exists_ring_maps_with_nilpotent_images p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.intertwining_relation, zero, zero_mul]

private theorem eq_zero_of_weighted_cutoff (g : ThresholdMeasureWitness X P D η)
    (hp : Fintype.card (RelationTerm dep) * (P.R + P.Δ + 2) < p) {f : g.N.toint_102.admissible_endomorphisms}
    (h : f ∈ local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine eq_zero_of_local_cutoff_estimate g.a (fun d w hw => ?_) h
  by_contra eva_108
  have up : ∑ β, Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D (d + w) β ≤
      Fintype.card (RelationTerm dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D (d + w) β ≤ ∑ _β : RelationTerm dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ eva_108 β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, Pri_101.prime_power_bound_condition.bounded_complexity_of_uniform_implication p (transform_germ_unique dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

private def threshold_subspace_lift (g : ThresholdMeasureWitness X P D η) :
    ThresholdSubspaceLift X P η (truncate_monodromy_conditions p g.a.G D) (relation_multiplicity_div_pow p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  lift_inf_sup := g.L.lift_inf_sup
  length := g.L.length
  eventually_filtration_succ_eq S h := graded_witt_action_shift (g.L.eventually_filtration_succ_eq S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(relation_weight_le_add_one (p := p) D d β).1]
  le_lift t := by
    rw [pushforward_measure_apply]
    refine g.a.G.functional_sub_le_of_replacement fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cell_mono_of_ae_le
      (P.measurable_set_bounded_product_ring.inter (measure_complexity_sublevel_bound P _ _))
      (P.measurable_set_bounded_product_ring.inter (measure_complexity_sublevel_bound P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : scaled_degree p D d = t := hd
    rw [← e]
    linarith [relation_weight_error_le_add_one (p := p) (hy β)]
  lift_le E hE := by
    rw [pushforward_measure_apply]
    refine (g.L.lift_le E hE).trans (g.a.G.span_mono_of_nonzero_mem fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [relation_weight_error_le_add_one (p := p) (hy β)]

private theorem bounded_relation_weight_estimate (g : ThresholdMeasureWitness X P D η) (z : RelationTerm dep → ℤ) (T : Finset (RelationTerm dep))
    {J : g.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ local_sq_error_cutoff_estimate p (preserves_product_and_polynomial p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : RelationTerm dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - relation_multiplicity_div_pow p t β)) :
    ((truncate_monodromy_conditions p g.a.G D).fg_adjoin_and_is_transcendence_basis {t}).transform_submodule (complex_coordinate_components g.a.T (integer_witt_lift p (preserves_product_and_polynomial p) z) * J) ≤
      g.L.lift (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 c) := by
  rw [pushforward_measure_apply, Sub.transform_submodule_mul]
  refine ((Sub.transform_submodule_galois_connection _).monotone_l (norm_submodule_le_generated_span g.a blo_104 _)).trans
    (g.a.G.transform_le_of_singletons fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : scaled_degree p D d = t := hd
  have h₁ := shifted_complexity_bound (p := p) (d := d) (hw β hβ)
  have h₂ := (relation_weight_le_add_one (p := p) D d β).2
  rw [← e]
  linarith

private theorem wei_101 {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem support_constraint_of_height_lt {β : RelationTerm dep} {s : Mat_100 dep}
    (exists_weighted_homogeneous_monic_relation : ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) (Finsupp.single β 1))
    (h_le_1509 : affineHeight_1 p (Finsupp.single β 1) < affineHeight_1 p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_span_value p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : RelationTerm dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} l' := fun l l' => by
    simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := exists_weighted_homogeneous_monic_relation l
    rwa [weighted_span_value, weighted_span_value, single, wei_101] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [affineHeight_1, affineHeight_1, single, wei_101] at h_le_1509
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have tower_1 : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra eva_108
    have h := deg γ.1.1
    have zero : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {γ.1.1} β.1.1 = 0 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Ne.symm eva_108]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨tower_1 γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : RelationTerm dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} γ'.1.1 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, tower_1 γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} β.1.1 = 1 := by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have exi_138 : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have h_loc_11747 : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, h_loc_11747, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [weighted_span_value_eq exists_weighted_homogeneous_monic_relation 1, weighted_span_value, single]
    simp

omit [Finite ι] in
private theorem relation_evaluation_compatibility [Fintype ι] {E : Type} [Ring E] [Algebra (preserves_product_and_polynomial p) E]
    {T : Mat_100 (Ari_102.Pri_101.PolynomialElimination_2.relation_term_degree dep) →₀ E} {e : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep}
    {ϱ : Pol_101 (preserves_product_and_polynomial p) dep →ₐ[preserves_product_and_polynomial p] E} {ν : RelationTerm dep → E} (hl : Lift p (preserves_product_and_polynomial p) D T e ϱ ν) (β : RelationTerm dep) :
    ∃ r : Mat_100 dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ relation_coefficient_span p (preserves_product_and_polynomial p) D T s ∧ (s ∈ r.support →
        (∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) (Finsupp.single β 1)) ∧
          affineHeight_1 p (Finsupp.single β 1) < affineHeight_1 p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : Mat_100 dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' eva_108 _ => by simp [Ne.symm eva_108],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra eva_108
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (preserves_product_and_polynomial p)).1 (SetLike.le_def.1 (iSup_le fun h => (eva_108 h).elim) (hr s)))

omit [Finite ι] in
private theorem bounded_eliminant_singleton (β : RelationTerm dep) : exists_bounded_eliminant_of_invariant_family {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [exists_bounded_eliminant_of_invariant_family, h]

end Action

theorem prime_cell_decomposition : polynomial_measure_lower_bound := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := Ari_102.Pri_101.PolynomialElimination_2.exists_polynomial_specialization p dep (preserves_product_and_polynomial p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : RelationTerm dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toint_102.admissible_endomorphisms D g.a.T g.a.rep fun I β hI =>
    threshold_coefficient_eq_zero_of_weight g (cut β) I β hI
  choose r hr using relation_evaluation_compatibility hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := truncate_monodromy_conditions p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            mat_109 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact mul_projection_eq_shift_mul hp0 (mul_projection_eq_scaled_shift_mul g.a (hlift.coordinate_mem_first_power β)) t
            translation_intertwines := fun β s t => mul_projection_eq_shift_mul hp0 (mul_projection_eq_scaled_shift_mul g.a ((hr β).2 s).1) t
            support_condition_1 := fun β s hs => support_constraint_of_height_lt (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute_of_mem_cutoffs g.a.rep (hlift.coordinate_mem_first_power β) (hlift.coordinate_mem_first_power β'),
                commute_of_mem_cutoffs g.a.rep (hlift.coordinate_mem_first_power β) ((hr β').2 s').1,
                commute_of_mem_cutoffs g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := threshold_subspace_lift g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, blo_104, hlo_101⟩ := hlift.point z
    rw [sub_eq_zero.1 (eq_zero_of_weighted_cutoff g hp hlo_101)]
    exact bounded_relation_weight_estimate g _ T (local_square_error_cutoff_mono (fun w hw β _ => hw β) blo_104) t c hc
  · obtain ⟨J, blo_104, f, eq_zero_of_rat_mul_integral, hf⟩ := hlift.top β
    refine ⟨f, eq_zero_of_rat_mul_integral, fun t c hc => ?_⟩
    rw [← hf, ← bounded_eliminant_singleton β]
    refine bounded_relation_weight_estimate g _ {β} (local_square_error_cutoff_mono (fun w hw β' hβ' => ?_) blo_104) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end w_arith.PrimeSumEstimates
