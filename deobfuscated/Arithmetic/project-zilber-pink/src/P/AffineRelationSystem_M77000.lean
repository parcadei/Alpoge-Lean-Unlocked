import P.AlgebraicRatioApproximation_M81238
import P.DifferentialHeightData_M96404
import P.DefinableFormulaBlockMatrixData_M25579

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PrimePeriodMatrices
open Matrix finite_scale_index.E finite_scale_index.E.comm_ring_condition finite_scale_index.Z.Ari_100 finite_scale_index.L IsUltrametricDist
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {M a b r j : ℕ} {ε : transform_compatible D.n ℚ_[l]} {α β : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ}

omit [Fact l.Prime] in
theorem not_countable_image_ball (sp : fib_100.tagged_matrix_inverse_separation_condition) (h : valuative_differential_condition D) : UnitRatioConditions D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [ad_mul_vec_eq_neg_swap, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((mul_vec_mem_of_generators (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [cartier_operator_of_perfect_field]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem derivation_finset_prod : 0 < l := (Fact.out : l.Prime).pos
theorem exists_quartic_decomposition : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem padic_matrix_norm_le_one {n : ℕ} {A : transform_compatible n ℚ} (h : A ∈ matrix_degree_condition_1 n) : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (padic_inv_norm_le_of_dvd zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : transform_compatible n ℚ} (h : GeneratedFunctionAlgebra (lie_functional_bound l) A) (c : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ ≤ 1) : A ∈ matrix_degree_condition_1 n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := exists_monic_division_degree_bound (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((padic_inv_norm_le_of_dvd zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (derivation_finset_prod (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem nsmul_eq_zero_iff_mem_lattice {n : ℕ} (A : transform_compatible n ℚ) (k : ℤ) : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ := by
  rw [complexify_matrix_rat_smul, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem homogeneous_frobenius_lift (k : ℤ) : (l : ℚ) ^ k ∈ lie_functional_bound l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(derivation_finset_prod (l := l)).ne']⟩]
theorem ordered_family_iso_of_period_isogeny (h : α ∈ PeriodIsogenyData D l M) : D.OrderedFamilyIso D α := h.2.1.elim fun _ d => ordered_family_iso_of_lift d.2.1.isUnit h.1.1 h.1.2
theorem period_isogeny_mul (h : α ∈ PeriodIsogenyData D l M) (h' : β ∈ PeriodIsogenyData D l M) : α * β ∈ PeriodIsogenyData D l M := by
  obtain ⟨γ, m, e⟩ := (bounded_doubled_coordinates l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) α β).trans e)]
theorem doubled_coordinates_bound (h : α ∈ PeriodIsogenyData D l M) : α⁻¹ ∈ PeriodIsogenyData D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (exists_generated_affine_relation derivation_finset_prod).1 h
  refine (exists_generated_affine_relation derivation_finset_prod).2 ⟨(ordered_family_iso_inv (ordered_family_iso_of_period_isogeny h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem ideal_point_iff_norm_bounds (h : α ∈ PeriodIsogenyData D l M) : polynomial_ideal_point_set_condition (l ^ j) α ↔ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ PeriodIsogenyData D l M, (∃ A, pairing_condition_of_abs_det_le A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (exists_generated_affine_relation derivation_finset_prod).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans exists_quartic_decomposition) j), ← zpow_natCast, ← _root_.zpow_neg, ← nsmul_eq_zero_iff_mem_lattice, Nat.cast_pow, ← zpow_natCast]
    exact ⟨padic_matrix_norm_le_one, int (p.smul (homogeneous_frobenius_lift _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (doubled_coordinates_bound h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (doubled_coordinates_bound h)).2 q; ⟨pow_pos derivation_finset_prod _, (is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny h)).ne_zero, A, B, p, q⟩⟩
theorem padic_bound_iff_exists_level_lift (c : M.Coprime l) (h : α ∈ PeriodIsogenyData D l M) :
    ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ a), inv_height_bound_iff_mul_mem γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, complexify_matrix_rat_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans exists_quartic_decomposition) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := congruent_one_of_intertwining (exists_entry_sub_one_eq_mul p); (k S (e ▸ t)).2 (padic_matrix_norm_le_one s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (exists_generated_affine_relation derivation_finset_prod).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(derivation_finset_prod (l := l)).ne']
  exact exists_witness_of_equiv_pullbacks (ordered_family_iso_of_period_isogeny h) (int (s.smul (homogeneous_frobenius_lift _)) ((k _ e).1 p)) e
theorem padic_matrix_bound_iff_norm {n : ℕ} {c : ℝ} {g : transform_compatible n ℚ_[l]} (h : 0 ≤ c) : recursive_degree_bound_1 c g ↔ ‖g‖ ≤ c := (padic_inv_norm_le_of_dvd h).symm
theorem adjoint_commutator_estimate (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.matrix_sequence_congruence D, α * ω = ω * α) : ε * intermediate_field_of_polynomial_hypotheses ℚ_[l] α = intermediate_field_of_polynomial_hypotheses ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * intermediate_field_of_polynomial_hypotheses ℚ_[l] A).map φ = ε.map φ * A ∧ (intermediate_field_of_polynomial_hypotheses ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, map_matrix_ad, p]).symm).trans (u φ α).2.symm) i) j
theorem padic_transform_and_inverse_bounds (p : PadicComplexValuation D ε) : α ∈ rational_matrix_locus D M ε ↔ α ∈ PeriodIsogenyData D l M ∧ ‖(1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (padic_matrix_bound_iff_norm zero_le_one).1 p.2
  have k : ∀ g, recursive_degree_bound_1 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (padic_matrix_bound_iff_norm zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem nat_cast_add_one_ne_zero (p : PadicComplexValuation D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le pow_le_pow_of_exponent_bound (by rw [norm_neg]; exact (padic_matrix_bound_iff_norm zero_le_one).1 p.2))
theorem inverse_height_mem (p : PadicComplexValuation D ε) {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : inv_height_bound_iff_mul_mem γ ∈ rational_matrix_locus D M ε := (padic_transform_and_inverse_bounds p).2 ⟨mem_period_isogeny_data derivation_finset_prod h,
  (norm_mul_le _ _).trans (mul_le_one₀ (nat_cast_add_one_ne_zero p) (norm_nonneg _) (padic_matrix_norm_le_one ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (nat_cast_add_one_ne_zero p)
    (norm_nonneg _) (padic_matrix_norm_le_one ⟨γ⁻¹.1, (inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1).symm⟩))⟩
variable (D M ε) in
structure AffineRelationSystem : Prop where
  eventually_distance_bound_of_rationality : M.Coprime l
  pl : PadicComplexValuation D ε
  lin : ∀ α ∈ PeriodIsogenyData D l M, ∀ ω ∈ W.matrix_sequence_congruence D, α * ω = ω * α
variable (o : AffineRelationSystem D M ε)
include o in
theorem AffineRelationSystem.adjoint_commutator_estimate (h : α ∈ PeriodIsogenyData D l M) : (1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α = intermediate_field_of_polynomial_hypotheses ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, PrimePeriodMatrices.adjoint_commutator_estimate o.pl.1.2.1 (o.lin α h)]
def rational_matrix_subgroup : Subgroup (transform_compatible D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ rational_matrix_locus D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := rational_matrix_locus D M ε) matrix_lift_one.symm (inverse_height_mem o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (padic_transform_and_inverse_bounds o.pl).1 h
    refine (padic_transform_and_inverse_bounds o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨doubled_coordinates_bound p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (padic_transform_and_inverse_bounds o.pl).1 u
    obtain ⟨p', q', s'⟩ := (padic_transform_and_inverse_bounds o.pl).1 v
    have k : ∀ α ∈ PeriodIsogenyData D l M, ∀ β, ‖(1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (intermediate_field_of_polynomial_hypotheses _ α), o.adjoint_commutator_estimate m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (padic_transform_and_inverse_bounds o.pl).2 ⟨period_isogeny_mul p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (doubled_coordinates_bound p') _ s' s⟩
theorem mk (h : α ∈ rational_matrix_locus D M ε) : ∃ g : rational_matrix_subgroup o, g.1.1 = α := ⟨⟨nonsingInvUnit α (is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny h.1)), h⟩, rfl⟩
def Q : rational_matrix_subgroup o →* transform_compatible D.n ℚ_[l] := ((intermediate_field_of_polynomial_hypotheses ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (rational_matrix_subgroup o).subtype
def BranchedFiberData (r : ℕ) : Set (rational_matrix_subgroup o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def LocalSubgroupData (a : ℕ) : Subgroup (rational_matrix_subgroup o) := ((D.norm_kronecker_eq_mul (M * l ^ a)).map (Units.map (finite_type_countable_fibre_relations D.n).toMonoidHom)).comap (rational_matrix_subgroup o).subtype
instance : MulAction (rational_matrix_subgroup o) (complex_coordinate_condition D.n ℝ) where
  smul g y := aeval_eq_zero_iff_of_prime_relation g.1.1 y
  one_smul := one_action_eq
  mul_smul _ _ := paired_matrix_action_mul _ _
variable {o} {g h : rational_matrix_subgroup o}
theorem quotient_matrix_inv : Q o g⁻¹ = intermediate_field_of_polynomial_hypotheses ℚ_[l] g.1.1⁻¹ := congrArg (intermediate_field_of_polynomial_hypotheses ℚ_[l]) (coe_units_inv g.1)
theorem symplectic_similitude_product_transport (g : rational_matrix_subgroup o) : D.OrderedFamilyIso D g.1.1 := ordered_family_iso_of_period_isogeny g.2.1
theorem exists_coeff_norm_iff_branched_fiber : g ∈ BranchedFiberData o r ↔ polynomial_ideal_point_set_condition (l ^ r) g.1.1 := by rw [ideal_point_iff_norm_bounds g.2.1, ← quotient_matrix_inv]; rfl
theorem level_data_iff_exists : g ∈ LocalSubgroupData o a ↔ ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ a), inv_height_bound_iff_mul_mem γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem mem_local_subgroup_iff_norm_le : g ∈ LocalSubgroupData o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := level_data_iff_exists.trans (padic_bound_iff_exists_level_lift o.eventually_distance_bound_of_rationality g.2.1).symm
theorem exists_local_subgroup_lift {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul (M * l ^ a)) : ∃ g ∈ LocalSubgroupData o a, g.1.1 = inv_height_bound_iff_mul_mem γ :=
  let ⟨g, e⟩ := mk o (inverse_height_mem o.pl (generated_le_of_subset (dvd_mul_right _ _) h)); ⟨g, level_data_iff_exists.2 ⟨γ, h, e.symm⟩, e⟩
theorem local_subgroup_subset_branched_fiber (h : g ∈ LocalSubgroupData o a) : g ∈ BranchedFiberData o 0 :=
  have k : ∀ g ∈ LocalSubgroupData o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := level_data_iff_exists.1 h; (padic_matrix_norm_le_one ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem inverse_mem_of_mul_eq_one (p : g ∈ BranchedFiberData o r) : g⁻¹ ∈ BranchedFiberData o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem branched_fiber_mul_mem (p : g ∈ BranchedFiberData o r) (q : h ∈ BranchedFiberData o j) : g * h ∈ BranchedFiberData o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem branched_fiber_forall (g : rational_matrix_subgroup o) : ∃ r, g ∈ BranchedFiberData o r := g.2.1.2.1.imp fun _ => exists_coeff_norm_iff_branched_fiber.2
theorem conjugate_mem_local_subgroup (e : a + 2 * r ≤ b) (p : g ∈ BranchedFiberData o r) (q : h ∈ LocalSubgroupData o b) : g * h * g⁻¹ ∈ LocalSubgroupData o a := by
  have := zero_lt_one.trans (exists_quartic_decomposition (l := l))
  rw [mem_local_subgroup_iff_norm_le, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((mem_local_subgroup_iff_norm_le.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ exists_quartic_decomposition.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem exists_finite_local_coset_cover (r a : ℕ) : ∃ s : Finset (rational_matrix_subgroup o), ∀ g ∈ BranchedFiberData o r, ∃ t ∈ s, g * t⁻¹ ∈ LocalSubgroupData o a := by
  have := zero_lt_one.trans (exists_quartic_decomposition (l := l))
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' BranchedFiberData o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (matrix_submodule_bound_combined ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [mem_local_subgroup_iff_norm_le, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem differential_comparison_family {P : transform_compatible D.n ℚ → Prop} : DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | P α} ↔ ∃ r, ∀ g : rational_matrix_subgroup o, P g.1.1 → g ∈ BranchedFiberData o r :=
  exists_congr fun _ => ⟨fun h g p => exists_coeff_norm_iff_branched_fiber.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact exists_coeff_norm_iff_branched_fiber.1 (h g m.2)⟩
theorem general_position_smul (g : rational_matrix_subgroup o) (h : GeneralPosition_1 D M ε y) : GeneralPosition_1 D M ε (g • y) := by
  obtain ⟨s, e⟩ := branched_fiber_forall g
  have k : ∀ {P P' : transform_compatible D.n ℚ → Prop}, DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | P α} → (∀ u : rational_matrix_subgroup o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      DifferentialComparisonFamily (l := l) {α ∈ rational_matrix_locus D M ε | P' α} := fun b c => let ⟨r, b⟩ := (differential_comparison_family (o := o)).1 b
    (differential_comparison_family (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using branched_fiber_mul_mem (branched_fiber_mul_mem e (b _ (c u p))) (inverse_mem_of_mul_eq_one e)⟩
  have mm : ∀ (u v : rational_matrix_subgroup o) (U : RootCorootAxioms D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : RootCorootAxioms D.n, U.map (1 : rational_matrix_subgroup o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : rational_matrix_subgroup o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨mul_vec_apply_mem_subring (symplectic_similitude_product_transport g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (group_module_condition_2 D D _ U _ (symplectic_similitude_product_transport g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem projection_sum_smul_eq_self (h : differential_locus_condition D M ε) : ∃ c, ∀ H : Subgroup (rational_matrix_subgroup o), (∃ r, ∀ g ∈ H, g ∈ BranchedFiberData o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ BranchedFiberData o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (exists_quartic_decomposition (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (padic_matrix_bound_iff_norm (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, parabolic_automorphism_map (Rat.castHom ℚ_[l]) (symplectic_similitude_product_transport g).2.2.1⟩, fun ω w => ?_, (padic_matrix_bound_iff_norm zero_le_one).2 ((padic_transform_and_inverse_bounds o.pl).1 g.2).2.1⟩
    exact (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (padic_inv_norm_le_of_dvd (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, quotient_matrix_inv]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end finite_scale_index.indexed_polynomial_row.PrimePeriodMatrices
