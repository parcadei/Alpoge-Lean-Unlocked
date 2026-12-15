import P.ExistsCompatibleNinefoldCover_M38097
import P.AddSubgroupMemOfEq_M65476

namespace NumberFieldEmbeddings_1

private theorem eq_zero_of_three_primary_relation {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (coprime_annihilators_force_zero ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem principal_unit_fixed_on_torsion {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine eq_zero_of_three_primary_relation (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine eq_zero_of_three_primary_relation U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem fixed_of_pow_fixed_on_torsion {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (principal_unit_fixed_on_torsion (div 3 three_ne_zero) k₀ S h j P o)

section Model

open IdealMatrices int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap

theorem algebraic_label_condition.prime_relation_of_rescaling {g p : ℕ} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p} {e : Alg_100 →+* ℂ} {c c' : ℂ}
    {y y' : FiniteRelationWitnesses (Fin g) 9 → Alg_100} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : algebraic_label_condition ι y) :
    algebraic_label_condition ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := maximal_coordinate_of_proportional ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : Equ_100} [NumberField K] [NumberField M] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ TranslatedThresholdFamily A} [Fact p.Prime] {ι : Alg_100 →+* PadicAlgCl p}

omit [NumberField K] in
theorem fixes_prime_to_p_torsion (b : TorsionUniformization_1 A X π) (t : p ≠ 3)
    (all : (∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (j : ℕ) (P : TranslatedThresholdFamily A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (N : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ (N : ℕ) (P : TranslatedThresholdFamily A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : compatible_group_actions K, padic_automorphism_condition ι 1 γ.1 → ∀ P : TranslatedThresholdFamily A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, padic_coefficient_condition ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (exists_bounded_principal_multiple t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_annihilators_force_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.exists_independent_descent τ (int_106.exists_residue_specialization b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (int_106.exists_residue_specialization b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.measure_estimate_of_continuous_graph.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixing_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : Alg_100))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : padic_automorphism_condition ι 1 (γ ^ k).1 := by simpa only [one_pow] using padic_automorphism_condition_pow f k
  refine fixed_of_pow_fixed_on_torsion (fun n z => (is_dependent_over_set.encard_ge_of_short_vector K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine torsion_difference_annihilated m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.exists_theta_mem_mul_with_smul_identity (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.exists_theta_mem_mul_with_smul_identity P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.exists_independent_descent ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.group_condition_of_coprime t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open Eff_100 ComplexArithmetic.K

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ}

theorem Com_100.derivative_bound_iff_uniformization (F : Com_100 A e g) {Ω} {y : FiniteRelationWitnesses (Fin g) 9 → Alg_100} (k₀ : k ≠ 0)
    (cover : lattice_matrix_condition F.exp.ker Ω k) (rep : is_etale_polynomial_presentation e y (theta_coefficient 9 Ω)) (exists_bounded_rational_representation : abelian_variety_condition_3 A) {w : Pad_200 K}
    (t : ¬ Isr_100 w 3) : iterated_derivative_bound A w ↔ ∀ E : TaggedMatrixPreservation w, algebraic_label_condition E.e y ∧ ∀ s : compatible_group_actions K, padic_automorphism_condition E.e 1 s.1 →
      ∀ P : TranslatedThresholdFamily A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_bounds_1, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := exists_bounded_rational_representation e g F
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  let j : V (Fin g) →+ finite_place_sum.ControlledFiberMap.BoundedCoefficientFamily (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (eve_101 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    finite_place_sum.ControlledFiberMap.exists_torsion_uniformization_of_periods (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact DualLieFrames.T.mem_lattice_iff_exists_embedding.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := DualLieFrames.T.mem_lattice_iff_exists_embedding.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, N₀, hj⟩ hε
  have point (c : FiniteRelationWitnesses (Fin g) 9) : is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three c) = field_range_le_of_ratios_generate c := by ext <;> simp [field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three]
  have value (c) : κ * e (y c) = X.c * e (X.θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three c) :)
  have c₀ : X.c ≠ 0 := (PlaneCurveParametrizationData.exists_nonzero_quadratic_slice X.dyadic_quadratic_valuation_bound 0).elim fun _ => left_ne_zero_of_mul
  have exists_monic_division_degree_bound (E : TaggedMatrixPreservation w) (m : ℕ) : Isr_100 w m ↔ E.p ∣ m :=
    (PairedCoreHypotheses.TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : TaggedMatrixPreservation w) : E.p ≠ 3 := fun q => t ((exists_monic_division_degree_bound E 3).2 q.dvd)
  have key (E : TaggedMatrixPreservation w) := fixes_prime_to_p_torsion (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.padic_action_on_torsion (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (prime_relation_slice_iff (ne E)).2
    ((h E).1.prime_relation_of_rescaling infinite_place_bounds_1 value)⟩ γ f m R fun d => o ((exists_monic_division_degree_bound E m).2 d)⟩
  obtain ⟨three, exists_derivation_value_of_ne_zero⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((exists_monic_division_degree_bound E m).1 d)
  exact ⟨((prime_relation_slice_iff (ne E)).1 exists_derivation_value_of_ne_zero).prime_relation_of_rescaling c₀ fun a => (value a).symm, three⟩

end NumberFieldEmbeddings_1
