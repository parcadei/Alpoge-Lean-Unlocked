import P.WronskianBoundsOfGroupData_M51281
import P.VanishingOfMonomialRelations_M35380
import P.ContDiffClmApplyOfContDiff_M67292
import P.NotCountableImageBall_M88619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition RealInnerProductSpace IsUltrametricDist
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over)
variable {D : IsHypersurfacePresentation} {r : ℕ} [hr : Fact r.Prime]

structure ArithmeticProjectorData {G : Type} [Group G] [TopologicalSpace G] (x : Fin 3 → Fin 3 → ℚ_[r] → G) : Prop where
  matrix_reduction_of_auxiliary_bounds : ∀ i j, i ≠ j → Continuous (x i j) ∧ x i j 0 = 1 ∧ ∀ a b, x i j (a + b) = x i j a * x i j b
  adjoint_commutator_estimate : ∀ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j → ∀ a b, x i j a * x j k b = x j k b * x i j a * x i k (a * b) ∧
    Commute (x i k a) (x i j b) ∧ Commute (x i k a) (x j k b)
theorem prime_weight_index_unique {Z} (T : AdjointGeneratingTriple D Z) (G : Subgroup (GL (Fin D.n) ℚ_[r])) (m : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, nilpotent_ad_exp n t ∈ G) :
    ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ArithmeticProjectorData x ∧ ∀ i j (d : i ≠ j) t, (x i j t).1 = nilpotent_ad_exp (T.aeval_zero_of_universal_vanishing d) t := by
  obtain ⟨x, h⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ∀ i j (d : i ≠ j) t, x i j t = ⟨nilpotent_ad_exp (T.aeval_zero_of_universal_vanishing d) t, m _ _ t⟩ :=
    ⟨fun i j t => if d : i ≠ j then ⟨nilpotent_ad_exp (T.aeval_zero_of_universal_vanishing d) t, m _ _ t⟩ else 1, fun i j d t => dif_pos d⟩
  have c0 : ∀ {A B : complex_coordinate_condition D.n ℚ_[r]}, ad D.L _ A *ᵥ B = 0 → ∀ a b : ℚ_[r], Commute (ad D.L _ (a • A)) (ad D.L _ (b • B)) := fun e a b =>
    sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, ad_smul_of_comm_ring a, smul_mulVec, mulVec_smul, e, smul_zero, smul_zero, ad_zero_2])
  have c1 : ∀ {i j k l} (d : i ≠ j) (d' : k ≠ l), ad D.L _ (Z i j) *ᵥ Z k l = 0 → ∀ a b, Commute (x i j a) (x k l b) := fun d d' e a b => by
    rw [h _ _ d, h _ _ d']
    exact Subtype.ext (Units.ext (map_aeval_eq_aeval_map_of_compatible (map_aeval_eq_aeval_map_of_compatible (c0 e a b).symm.eq (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d) a) (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d) a)).symm
      (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d') b) (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d') b)))
  refine ⟨x, ⟨fun i j d => ?_, fun i j k ⟨d, p, q⟩ a b => ?_⟩, fun i j d t => by rw [h i j d]⟩
  · rw [funext (h i j d)]
    exact ⟨(nilpotent_ad_exp_continuous_and_zero (T.aeval_zero_of_universal_vanishing d)).1.subtype_mk _, Subtype.ext (nilpotent_ad_exp_continuous_and_zero (T.aeval_zero_of_universal_vanishing d)).2, fun a b => Subtype.ext (Units.ext (show definable_of_reindexed_polynomials D _ = definable_of_reindexed_polynomials D _ * definable_of_reindexed_polynomials D _ by
      rw [definable_of_reindexed_polynomials, add_smul, ad_add_3]
      exact IsNilpotent.exp_add_of_commute (c0 (ad_mul_vec_self_1 _) a b) (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d) a) (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d) b)))⟩
  obtain ⟨-, e1, e2⟩ := (T.rel i k p.symm).2 j d.symm q.symm
  refine ⟨?_, c1 p.symm d e1 a b, c1 p.symm q.symm e2 a b⟩
  rw [h _ _ d, h _ _ q.symm, h _ _ p.symm]
  exact Subtype.ext (Units.ext (pderiv_weighted_sum_homogeneous (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing d) a) (nilpotent_ad_smul (T.aeval_zero_of_universal_vanishing q.symm) b) (by
    rw [← ad_mul_vec_eq_commutator, ad_smul_of_comm_ring a, smul_mulVec, mulVec_smul, smul_smul, show ad D.L _ (Z i j) *ᵥ Z j k = _ from ((T.rel i j d).2 k p q).1])
    (c0 e1 _ a) (c0 e2 _ b)))
section
variable {G : Type} [Group G] [TopologicalSpace G] {x : Fin 3 → Fin 3 → ℚ_[r] → G} (h : ArithmeticProjectorData x)
include h
theorem ArithmeticProjectorData.exi_104 {i j} (d : i ≠ j) (a) : (x i j a)⁻¹ = x i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← (h.matrix_reduction_of_auxiliary_bounds i j d).2.2, add_neg_cancel, (h.matrix_reduction_of_auxiliary_bounds i j d).2.1])
theorem ArithmeticProjectorData.uniform_bound_of_projective_generators {i j} (d : i ≠ j) (a) : Tendsto (fun m : ℕ => x i j a ^ r ^ m) atTop (𝓝 1) := by
  have : ∀ N : ℕ, x i j (N * a) = x i j a ^ N := fun N => by
    induction N with
    | zero => simp [(h.matrix_reduction_of_auxiliary_bounds i j d).2.1]
    | succ N ih => rw [Nat.cast_succ, add_one_mul, (h.matrix_reduction_of_auxiliary_bounds i j d).2.2, ih, pow_succ]
  simp only [← this, Nat.cast_pow, ← (h.matrix_reduction_of_auxiliary_bounds i j d).2.1]
  exact ((h.matrix_reduction_of_auxiliary_bounds i j d).1.tendsto 0).comp (zero_mul a ▸ weight_lt_of_forall_direction_lt.mul_const a)
theorem ArithmeticProjectorData.exists_extension_matrix_data {g k : G} (a : g ∈ Subgroup.zpowers (x 2 0 (r : ℚ_[r])⁻¹)) (b : k ∈ Subgroup.closure {x 0 1 1, x 1 2 1}) :
    (∃ t, ‖t‖ ≤ r ∧ g = x 2 0 t) ∧ ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ k = x 0 1 a * x 1 2 b * x 0 2 c := by
  have u : ∀ {a b : ℚ_[r]} {c : ℝ}, ‖a‖ ≤ c → ‖b‖ ≤ c → ‖a + b‖ ≤ c := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have ad := fun i j d => (h.matrix_reduction_of_auxiliary_bounds i j d).2.2
  refine ⟨(Subgroup.zpowers_le (H := ⟨⟨⟨{g | ∃ t : ℚ_[r], ‖t‖ ≤ r ∧ g = x 2 0 t}, fun ⟨s, a, e⟩ ⟨t, b, f⟩ =>
    ⟨s + t, u a b, by rw [e, f, ad 2 0 (by decide)]⟩⟩, 0, by simp, (h.matrix_reduction_of_auxiliary_bounds 2 0 (by decide)).2.1.symm⟩, fun ⟨s, a, e⟩ =>
      ⟨-s, by rwa [norm_neg], by rw [e, h.exi_104 (by decide)]⟩⟩)).2 ⟨_, by simp, rfl⟩ a, ?_⟩
  have st : ∀ s : ℚ_[r], ‖s‖ ≤ 1 → ∀ g, g = x 0 1 s ∨ g = x 1 2 s → ∀ k, (∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧
      k = x 0 1 a * x 1 2 b * x 0 2 c) → ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ g * k = x 0 1 a * x 1 2 b * x 0 2 c := by
    rintro s n _ (rfl | rfl) _ ⟨a, b, c, ⟨p, q, w⟩, rfl⟩
    · exact ⟨s + a, b, c, ⟨u n p, q, w⟩, by simp only [ad 0 1 (by decide), mul_assoc]⟩
    refine ⟨a, s + b, -(a * s) + c, ⟨p, u n q, u (by rw [norm_neg, norm_mul]; exact mul_le_one₀ p (norm_nonneg _) n) w⟩, ?_⟩
    rw [ad 1 2 (by decide), ad 0 2 (by decide), ← h.exi_104 (by decide), ← mul_assoc (x 0 1 a), (h.adjoint_commutator_estimate 0 1 2 (by decide) a s).1,
      mul_assoc _ (x 0 2 _), (h.adjoint_commutator_estimate 0 1 2 (by decide) _ b).2.2.eq]
    group
  induction b using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp, by simp [h.matrix_reduction_of_auxiliary_bounds]⟩
  | mul_left g m k _ ih => exact st 1 (by simp) g m k ih
  | inv_mul_cancel g m k _ ih =>
    exact st (-1) (by simp) _ (m.imp (fun e => e ▸ h.exi_104 (by decide) 1) fun e : g = _ => e ▸ h.exi_104 (by decide) 1) k ih
end

theorem exists_iterate_close_to_constant (tau : prime_continuity_condition) (matrix_condition_of_eq_one : analytic_continuity_criterion) (analytic_polynomial_of_matrix_bounds : graded_fraction_analytic_polynomial_bound) (sp : W.valuative_differential_condition D) (linear_bound_le_ack : 16 ≤ r) {Z} (T : AdjointGeneratingTriple D Z) {ν : transform_compatible D.n ℚ_[r] → ℝ → Prop} {c : ℝ}
    (n1 : ν 1 1) (power_growth_estimate_of_le_pow : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) (polynomial_bound_by_sixth_power : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (definable_of_reindexed_polynomials D (t • Z i j)) c)
    {Δ : Type} [Group Δ] (a : Δ →* transform_compatible D.n ℚ) (ha : ∀ α, α ∈ PeriodIsogenyData D r 3 ↔ ∃ δ, a δ = α) (R : SubmoduleLimitModel Δ)
    (cont_diff_at_smul_fderiv_apply : Dense {v | ∃ j, R.bou_100 {δ | ∃ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), pairing_condition_of_abs_det_le γ = a δ} v}) {u v e : R.H} (e1 : R.bou_100 Set.univ e) (e2 : ‖e‖ = 1)
    (eg : ∀ w j, R.bou_100 {δ | ∃ γ ∈ D.norm_kronecker_eq_mul (3 * r ^ j), pairing_condition_of_abs_det_le γ = a δ} w → BoundedCentralizerWitness D ⊆ closure (bifiltration_and_deriv_compatibility_of_over '' (a '' {δ | R.π δ w = w})) → ⟪w, u⟫ = ⟪w, v⟫)
    {j : ℕ} (lt : ‖u‖ * ‖v‖ < 2 ^ j * ⟪u, e⟫ ^ 2) : ∃ δ g, ⟪R.π δ u, v⟫ ≠ 0 ∧ ν g ((c ^ 4) ^ (j + 1)) ∧ ‖complex_linear_map_of_rational (a δ) - g‖ < 1 := by
  have add_le_mul_add_div : 3 < r := by omega
  obtain ⟨p, hp⟩ : ∃ p : Δ →* GL (Fin D.n) ℚ_[r], ∀ δ, (p δ).1 = complex_linear_map_of_rational (a δ) := ⟨((intermediate_field_of_polynomial_hypotheses ℚ_[r]).toMonoidHom.comp a).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (GL (Fin D.n) ℚ_[r]), (G : Set _) = closure (Set.range p) := ⟨p.range.topologicalClosure, rfl⟩
  have cG : IsClosed (G : Set (GL (Fin D.n) ℚ_[r])) := hG ▸ isClosed_closure
  have h_loc_23127 : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, nilpotent_ad_exp n t ∈ G := fun Y n t => hG.ge
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (Metric.mem_closure_iff.2 fun ε e => by
      obtain ⟨α, m, d⟩ := analytic_polynomial_of_matrix_bounds D r 3 _ (finitary_prime_condition.MatrixAction.not_countable_image_ball sp) three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 add_le_mul_add_div.ne) (nilpotent_ad_smul n t) ε e
      obtain ⟨δ, rfl⟩ := (ha α).1 m
      exact ⟨_, ⟨_, ⟨δ, rfl⟩, hp δ⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff e).2 d⟩))
  obtain ⟨q, hq⟩ : ∃ q : Δ →* G, ∀ δ, (q δ).1 = p δ := ⟨p.codRestrict G fun δ => hG.ge (subset_closure ⟨δ, rfl⟩), fun _ => rfl⟩
  have dq : DenseRange q := Subtype.dense_iff.2 (hG.le.trans (closure_mono (by rintro _ ⟨δ, rfl⟩; exact ⟨_, ⟨δ, rfl⟩, hq δ⟩)))
  have commuting_span_involution_bound : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  replace cont_diff_at_smul_fderiv_apply : Dense {v | ∃ O, IsOpen O ∧ 1 ∈ O ∧ R.bou_100 (q ⁻¹' O) v} := cont_diff_at_smul_fderiv_apply.mono fun w h => h.elim fun j f =>
    ⟨_, isOpen_lt (commuting_span_involution_bound.sub continuous_const).norm continuous_const, show ‖(1 : transform_compatible D.n ℚ_[r]) - 1‖ < ‖(r : ℚ_[r])‖ ^ j by
      rw [sub_self, norm_zero]; exact pow_pos tendsto_inv_pow_at_top_zero j, fun δ m => f δ (prime_isogeny_norm_estimate add_le_mul_add_div ((ha _).2 ⟨δ, rfl⟩) (by rw [← hp, ← hq]; exact m))⟩
  obtain ⟨π, p1, p2⟩ := vanishing_of_monomial_relations Δ G q R dq (cont_diff_at_smul_fderiv_apply.mono fun w h => h.imp fun O o => ⟨o.1.mem_nhds o.2.1, o.2.2⟩)
  obtain ⟨x, hx, ex⟩ := prime_weight_index_unique T G h_loc_23127
  obtain ⟨y, hy⟩ : ∃ y, y = ![x 0 1 1, x 1 2 1, x 2 0 (r : ℚ_[r])⁻¹] := ⟨_, rfl⟩
  obtain ⟨u₀, pair_eq_code_of_equality, zero_dependent_over_transport⟩ : ∃ u₀, (∀ i, π (y i) u₀ = u₀) ∧ ∀ w, (∀ i, π (y i) w = w) → ⟪w, u - u₀⟫ = 0 := by
    obtain ⟨P, hP⟩ := W.split ⟨⟨⟨{w | ∀ i, π (y i) w = w}, fun a b i => by rw [map_add, a i, b i]⟩, fun i => map_zero _⟩,
      fun c w a i => by rw [map_smul, a i]⟩ (show IsClosed {w | ∀ i, π (y i) w = w} from
        Set.setOf_forall _ ▸ isClosed_iInter fun i => isClosed_eq (π (y i)).continuous continuous_id)
    exact ⟨P u, hP u⟩
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ π g u₀ = u₀ :=
    ⟨⟨⟨⟨{g | π g u₀ = u₀}, fun {g _} a b => by rw [Set.mem_setOf_eq, map_mul]; exact (congrArg (π g) b).trans a⟩, by simp⟩,
      fun {g} a => by rw [Set.mem_setOf_eq, map_inv]; exact (π g).symm_apply_eq.2 (Eq.symm a)⟩, fun _ => Iff.rfl⟩
  have cS : IsClosed (S : Set G) := Set.ext hS ▸ isClosed_eq (p2 u₀).1 continuous_const
  have power_series_ideal_1 : ∀ δ, (∃ g ∈ S.map G.subtype, g.1 = complex_linear_map_of_rational (a δ)) → R.π δ u₀ = u₀ := by
    rintro δ ⟨_, ⟨g, m, rfl⟩, e⟩
    rw [← p1, show q δ = g from Subtype.ext (Units.ext (by rw [hq, hp]; exact e.symm))]
    exact (hS g).1 m
  have subring_mem_of_generators : ∀ i j t, i ≠ j → x i j t ∈ S := (gen G r).1 x S cS (fun i j d => ⟨(hx.matrix_reduction_of_auxiliary_bounds i j d).1, fun a b => ⟨(hx.matrix_reduction_of_auxiliary_bounds i j d).2.2 a b,
    fun k p q => by
      have c := hx.adjoint_commutator_estimate i j k ⟨d, p, q⟩
      rw [(c a b).1, ← ((c _ b).2.2.mul_right (c _ a).2.1).eq]; group⟩⟩)
    ((hS _).2 (by subst hy; exact pair_eq_code_of_equality 0)) ((hS _).2 (by subst hy; exact pair_eq_code_of_equality 1)) ((hS _).2 (by subst hy; exact pair_eq_code_of_equality 2))
  obtain ⟨⟨i, g1⟩, g2⟩ := closed_subgroup_of_adjoint_generators tau matrix_condition_of_eq_one D r (S.map G.subtype) sp add_le_mul_add_div T (cG.isClosedEmbedding_subtypeVal.isClosedMap _ cS)
    (fun i j d t => ⟨_, subring_mem_of_generators i j t d, ex i j d t⟩) (by
      rintro _ ⟨s, m, rfl⟩ Y n t
      exact ⟨⟨_, h_loc_23127 Y n 1⟩, (hS _).2 ((gen G r).2 ⟨R.H, π⟩ u₀ s _ (p2 u₀).1 ((hS s).1 m) (tendsto_subtype_rng.2 t)), rfl⟩)
  have shifted_commutator_sandwich_eq_zero : ⟪u₀, u⟫ = ⟪u₀, v⟫ := eg u₀ i (fun δ h => h.elim fun γ m => power_series_ideal_1 δ (m.2 ▸ g1 γ m.1)) (g2.trans (closure_mono (Set.image_mono
    fun α m => ((ha α).1 m.1).elim fun δ e => ⟨δ, power_series_ideal_1 δ (by rw [e]; exact m.2), e⟩)))
  have mul_106 : ⟪u, e⟫ ^ 2 ≤ |⟪u₀, v⟫| := by
    have a := zero_dependent_over_transport u₀ pair_eq_code_of_equality
    have b := zero_dependent_over_transport e fun i => (p2 e).2 _ isOpen_univ e1 _ trivial
    rw [inner_sub_right, sub_eq_zero] at a b
    rw [← shifted_commutator_sandwich_eq_zero, a, real_inner_comm, b, real_inner_self_eq_norm_sq, abs_pow]
    exact sq_le_sq.2 (by simpa [e2] using abs_real_inner_le_norm e u₀)
  have derivation_eq_on_transcendence_basis : ∀ i j t, i ≠ j → Dense {w | ∃ m, π (x i j t ^ r ^ m) w = w} := fun i j t d => cont_diff_at_smul_fderiv_apply.mono fun w h => h.elim fun O o =>
    ((hx.uniform_bound_of_projective_generators d t).eventually (o.1.mem_nhds o.2.1)).exists.imp fun _ => (p2 w).2 O o.1 o.2.2 _
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun i j k d a b => And.intro (hx.adjoint_commutator_estimate i j k d a b).1 (And.intro (hx.adjoint_commutator_estimate i j k d (a * b) a).2.1
    (And.intro (hx.adjoint_commutator_estimate i j k d (a * b) b).2.2 (derivation_eq_on_transcendence_basis i k (a * b) d.2.1.symm)))
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := field_tower_derivation_property_of_uniformity G ⟨R.H, π⟩ y ![x 0 2 (1 * 1), x 1 0 (1 * (r : ℚ_[r])⁻¹), x 2 1 ((r : ℚ_[r])⁻¹ * 1)] r j u v u₀ hr.1 linear_bound_le_ack
    (fun i => by
      subst hy
      fin_cases i
      exacts [ad_mul_vec_eq_inclusion_mul_ad_mul_projection 0 1 2 (by decide) _ _, ad_mul_vec_eq_inclusion_mul_ad_mul_projection 1 2 0 (by decide) _ _, ad_mul_vec_eq_inclusion_mul_ad_mul_projection 2 0 1 (by decide) _ _])
    (Set.forall_mem_range.2 pair_eq_code_of_equality) (fun w f => (real_inner_comm _ _).trans (zero_dependent_over_transport w (Set.forall_mem_range.1 f)))
    (lt.trans_le (mul_le_mul_of_nonneg_left mul_106 (by positivity)))
  have sz : ν (s.map fun p : G × G => p.1 * p.2).prod.1.1 ((c ^ 4) ^ s.length) := by
    clear s1 mul_vec_eq_zero_of_det_ne_zero
    subst hy
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.pos
    have eight_mul_sq_le_add_three_cube : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (x i j t).1.1 c := fun i j d t m => by rw [ex i j d]; exact polynomial_bound_by_sixth_power i j d t m
    induction s with
    | nil => exact n1
    | cons b s ih =>
      obtain ⟨⟨m1, dot_product_singleton_words⟩, ad_cube_apply_eq_ad_apply⟩ := List.forall_mem_cons.1 s2
      obtain ⟨⟨t, a1, a2⟩, a, b', c', ⟨evr_100, blm_100, def_100⟩, par_102⟩ := hx.exists_extension_matrix_data m1 dot_product_singleton_words
      rw [List.map_cons, List.prod_cons, List.length_cons, a2, par_102, show (c ^ 4) ^ (s.length + 1) = c * (c * c * c) * (c ^ 4) ^ s.length by ring]
      exact power_growth_estimate_of_le_pow _ _ _ _ (power_growth_estimate_of_le_pow _ _ _ _ (eight_mul_sq_le_add_three_cube 2 0 (by decide) t a1) (power_growth_estimate_of_le_pow _ _ _ _ (power_growth_estimate_of_le_pow _ _ _ _ (eight_mul_sq_le_add_three_cube 0 1 (by decide) a (evr_100.trans r1))
        (eight_mul_sq_le_add_three_cube 1 2 (by decide) b' (blm_100.trans r1))) (eight_mul_sq_le_add_three_cube 0 2 (by decide) c' (def_100.trans r1)))) (ih ad_cube_apply_eq_ad_apply)
  generalize (s.map fun p : G × G => p.1 * p.2).prod = w at mul_vec_eq_zero_of_det_ne_zero sz
  obtain ⟨δ, d1, d2⟩ := dq.exists_mem_open ((isOpen_ne_fun ((p2 u).1.inner (continuous_const (y := v))) (continuous_const (y := 0))).inter
    (isOpen_lt (commuting_span_involution_bound.sub (continuous_const (y := w.1.1))).norm (continuous_const (y := 1)))) ⟨w, mul_vec_eq_zero_of_det_ne_zero, by simp⟩
  exact ⟨δ, _, p1 δ ▸ d1, s1 ▸ sz, by rw [← hp, ← hq]; exact d2⟩

end finite_scale_index.polynomial_differentiation_condition_1.M
