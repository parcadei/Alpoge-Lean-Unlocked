import P.ExistsAlgClosedValuationExtension_M97280
import P.FieldRangeLeOfRatiosGenerate_M91080
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial NumberFieldPolynomials_1
noncomputable section

theorem iterate_homogeneous_smul {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : WittCoordinateLift k 2}
theorem exists_distinct_prime_factor_family (G : GeneratedDegreeBound k 2) : CommonFormallyEtaleHypersurfaceChart G → ∃ (r : ℕ) (C : Fin r → WittCoordinateLift k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.integral_condition_of_dvd (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := specialize_of_kernel_inclusion (h.integral_condition_of_dvd (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).prime_height.associated_of_dvd P.prime_height s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem aeval_eq_zero_of_many_places {A : GeneratedDegreeBound k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (Place_1 k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.valuation_tuple_compatibility P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := card_places_le_degree_mul_height hA n S fun v wed_100 => (hS v wed_100).elim fun x s => (s.1.pullback_place_iff hA).2 s.2
  rw [← P.eval_fderiv_eq_sum] at this
  exact_mod_cast this)
theorem exists_nonvanishing_of_degree_lt_card {ι : Type} (t : Finset ι) (C : ι → WittCoordinateLift k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : GeneratedDegreeBound k 2} (hG : CommonFormallyEtaleHypersurfaceChart G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).prime_height.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).laurent_aeval_eq_zero_iff hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).singular_etale_chart_holds.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).singular_etale_chart_holds.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).ramification_index_pos
  rw [smul_eq_mul] at h2
  omega
theorem prime_power_modulus_comparison {g : E291425.DifferentialLieComparison k 2} (o : Over g P' P) (n' : ¬ analytic_function_subring P') (n : ¬ analytic_function_subring P) {U : Finset (Place_1 k P.Φ)} (hU : U.card = 3)
    {G : GeneratedDegreeBound k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, exists_residue_specialization o.φ v ∈ U → v.padic_matrix_polynomial_condition P'.y G 1) : exi_111 o.φ ≤ r * P'.e := by
  classical
  have h1 := sum_place_terms_sub_one_le o.φ (U.biUnion (exists_nearby_value_with_bounded_finset o.φ))
  have h2 := card_places_le_degree_mul_height hG h0 (U.biUnion (exists_nearby_value_with_bounded_finset o.φ)) fun v wed_100 => h v (by simpa using wed_100)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((mem_glued_image_iff.1 s).symm.trans (mem_glued_image_iff.1 t)), eliminant_degree_eq_two n, eliminant_degree_eq_two n'] at h1
  simp only [sum_reindex_successor, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.eval_fderiv_eq_sum, ← Nat.cast_mul] at h2
  omega
theorem analytic_subring_of_over {g : E291425.DifferentialLieComparison k 2} (o : Over g P' P) (n : analytic_function_subring P) : analytic_function_subring P' := fun O a r e => by
  obtain ⟨z, hz⟩ := exists_minimal_pole P (exists_residue_specialization o.φ O)
  have := (con_101 o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : E291425.DifferentialLieComparison k 2) (b : ℕ)
def determinant_product_equations (x : Fin 3 → k) : Prop := ∃ G : GeneratedDegreeBound k 2, CommonFormallyEtaleHypersurfaceChart G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.cont_diff_at_complex_linear_apply^[m] y = c • g.cont_diff_at_complex_linear_apply^[n] x) → eval y G = 0
def witt_places (P : WittCoordinateLift k 2) : Set (Place_1 k P.Φ) := {v | ∃ x, v.valuation_tuple_compatibility P.y x ∧ determinant_product_equations g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem determinant_equations_smul_iterate {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : determinant_product_equations g b (a • g.cont_diff_at_complex_linear_apply^[r] x) ↔ determinant_product_equations g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, iterate_homogeneous_smul g.eval_homogeneous_smul, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, iterate_homogeneous_smul g.eval_homogeneous_smul, iterate_homogeneous_smul g.eval_homogeneous_smul, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem mem_witt_places_iff {g' : E291425.DifferentialLieComparison k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.cont_diff_at_complex_linear_apply x = g.cont_diff_at_complex_linear_apply^[r] x) (o : Over g' P' P)
    (v : Place_1 k P'.Φ) : v ∈ witt_places g b P' ↔ exists_residue_specialization o.φ v ∈ witt_places g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.exists_balanced_affine_rescaling s, by rw [h, ← one_smul k (_^[r] x)]; exact (determinant_equations_smul_iterate one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.exists_center_of_proper_1 P'.witt_lift_y_ne_zero
  obtain ⟨c, rfl⟩ := (o.exists_balanced_affine_rescaling hx).plane_interpolation_bound s
  exact ⟨x, hx, (determinant_equations_smul_iterate (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : ProjectiveEndomorphismData K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem pre_smul_eq_smul_succ {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.FermionicVacuumRelations p) : f.FermionicVacuumRelations (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := iterate_homogeneous_smul (F := f.arithmeticAction_1) fun (c : K) x => _root_.funext fun i => aeval_smul_of_homogeneous_3 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem exists_invariant_projective_set (S : Finset (PadicComplexValuation K)) (h : ∀ p ∈ S, f.FermionicVacuumRelations p.rep) : ∃ Z : Set (PadicComplexValuation K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (bounded_comparison_of_total_degree f) Z Z ∧ ∀ p ∈ Z, f.FermionicVacuumRelations p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (bounded_comparison_of_total_degree f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := iterated_finite_family_bound f p m
    obtain ⟨a', -, e2⟩ := iterated_finite_family_bound f p n
    have spe_100 : (bounded_comparison_of_total_degree f)^[n] p = (bounded_comparison_of_total_degree f)^[m] p := by
      rw [← ((bounded_comparison_of_total_degree f)^[n] p).mk_rep, ← ((bounded_comparison_of_total_degree f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (bounded_comparison_of_total_degree f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, spe_100, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (bounded_comparison_of_total_degree f) (⋃ p ∈ S, Set.range fun n => (bounded_comparison_of_total_degree f)^[n] p) (⋃ p ∈ S, Set.range fun n => (bounded_comparison_of_total_degree f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := iterated_finite_family_bound f p m
  obtain ⟨a', a0, e2⟩ := iterated_finite_family_bound f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure Inv_100 (D : ℕ) where
  r : ℕ
  C : Fin r → WittCoordinateLift (padic_matrix_set_transform K) 2
  X : ∀ i, Finset (Place_1 (padic_matrix_set_transform K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, bou_100 (C i) v ∧ ∃ p, f.FermionicVacuumRelations p ∧ v.valuation_tuple_compatibility (C i).y (up p)
  transfer_definable_iff_from_distinguished_model : ∀ i, δ * D * D < (X i).card → HasBoundedRelationComplexity (C i)
  mem_succ_of_bounded_iteration : Fin r → Fin r
  exists_invariant_of_bounded_degree : ∀ i, δ * D * D < (X i).card → ∃ o : Over (disjoint_average_norm_dist_bounds f δ0) (C i) (C (mem_succ_of_bounded_iteration i)), ∀ v ∈ X i, exists_residue_specialization o.φ v ∈ X (mem_succ_of_bounded_iteration i)

theorem exists_large_invariant_siegel_fiber {D M : ℕ} (S : Finset (PadicComplexValuation K)) (hG : ¬ GeneralPosition_1 D {x : finite_coordinate_space K 2 | x ≠ 0 ∧ f.FermionicVacuumRelations x})
    (hS : ∀ p ∈ S, f.FermionicVacuumRelations p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : Inv_100 f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, h_loc_6351⟩ := exists_invariant_projective_set f S hS
  obtain ⟨G, m, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := not_not.1 hG
  obtain ⟨level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (g1.map (algebraMap K (padic_matrix_set_transform K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (padic_matrix_set_transform K)).injective)).2 symmetric_shear_conjugation)
  have determinant_bounds_of_local_subgroups : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (padic_matrix_set_transform K)) G) = 0 := fun p hp => (eval_map_lift _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (lift_compatibility_of_intertwining _ ⟨p.rep_nonzero, h_loc_6351 p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_distinct_prime_factor_family _ level_subgroup_of_matrix_and_polynomial
  generalize map (algebraMap K (padic_matrix_set_transform K)) G = G at level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups c1 c2
  have integer_ring_criterion_of_saturation : ∀ {L : Type} [Field L] [Algebra (padic_matrix_set_transform K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := trdeg_quotient_succ_le_of_lt y G level_subgroup_of_matrix_and_polynomial.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have lie_derivation_defects : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have lie_representation_prod : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).ramification_index_pos
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (Place_1 (padic_matrix_set_transform K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, EtaleSolution (C i) v p :=
    ⟨fun i => ((map_zeta_ratio_inv_action.biUnion fun p _ => finite_compatible_places (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, EtaleSolution (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have transfer_definable_iff_from_distinguished_model : ∀ i, δ * D * D < (X i).card → HasBoundedRelationComplexity (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K)) (C i).y (by
      rw [← eval₂_map]
      refine aeval_eq_zero_of_many_places ((C i).singular_etale_chart_holds.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((lie_derivation_defects i).trans (Nat.le_mul_of_pos_left D δ0)) (lie_derivation_defects i)) h) fun v wed_100 => ?_
      obtain ⟨p, -, -, wed_100⟩ := (hX i v).1 wed_100
      have h1 := (wed_100.pullback_place_iff (C i).singular_etale_chart_holds.2).1 ((Place_1.pullback_place_iff (C i).singular_etale_chart_holds.2).2 (by
        rw [((C i).laurent_aeval_eq_zero_iff (C i).singular_etale_chart_holds.2).2 dvd_rfl]; exact v.local_rank_bound_of_over _))
      have h2 := MvPolynomial.map_eval (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : padic_matrix_set_transform K →+* padic_matrix_set_transform K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, wed_100, h2.symm⟩) fun c x => not_mem_range_of_order_neg (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have mem_succ_of_bounded_iteration : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (disjoint_average_norm_dist_bounds f δ0) (C i) (C j), ∀ v ∈ X i, exists_residue_specialization o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, mul_106⟩ := integer_ring_criterion_of_saturation _ (((disjoint_average_norm_dist_bounds f δ0).aeval_pull _ G).symm.trans (aeval_eq_zero_of_many_places ((disjoint_average_norm_dist_bounds f δ0).is_homogeneous_pull level_subgroup_of_matrix_and_polynomial.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (polynomial_bound_of_joint_filtration.le.trans g2)) (lie_derivation_defects i)) h) fun v wed_100 => by
        obtain ⟨p, a, -, wed_100⟩ := (hX i v).1 wed_100
        obtain ⟨c, c0, e⟩ := coordinate_estimate_at_lift f δ0 p
        have mul_106 := determinant_bounds_of_local_subgroups _ (unit_equation_ratio_height_le a)
        rw [e, aeval_smul_of_homogeneous_3 level_subgroup_of_matrix_and_polynomial.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at mul_106
        exact ⟨_, wed_100, ((disjoint_average_norm_dist_bounds f δ0).aeval_pull _ G).trans mul_106⟩))
    obtain ⟨o⟩ := meromorphic_coordinate_criterion _ (((C i).laurent_aeval_eq_zero_iff ((disjoint_average_norm_dist_bounds f δ0).is_homogeneous_pull (C j).singular_etale_chart_holds.2)).1
      (((disjoint_average_norm_dist_bounds f δ0).aeval_pull _ _).trans mul_106))
    refine ⟨j, fun _ => ⟨o, fun v wed_100 => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 wed_100
    obtain ⟨c, c0, e⟩ := coordinate_estimate_at_lift f δ0 p
    exact (hX j _).2 ⟨_, unit_equation_ratio_height_le a, b.exists_residue_specialization (fun _ => ⟨_, rfl⟩) o (transfer_definable_iff_from_distinguished_model i h), e ▸ valuation_tuple_smul (o.exists_balanced_affine_rescaling s) c0⟩
  choose mem_succ_of_bounded_iteration exists_invariant_of_bounded_degree using mem_succ_of_bounded_iteration
  refine ⟨⟨r, C, X, lie_derivation_defects, curve_point_vanishing_of_fiber_hypotheses, fun i v wed_100 => let ⟨p, a, b⟩ := (hX i v).1 wed_100; ⟨b.1, _, h_loc_6351 p a, b.2⟩, transfer_definable_iff_from_distinguished_model, mem_succ_of_bounded_iteration, exists_invariant_of_bounded_degree⟩, ?_⟩
  choose c v wed_100 using fun p : S => (integer_ring_criterion_of_saturation _ (determinant_bounds_of_local_subgroups _ (determinant_product_equations_of_fintype _ p.2))).imp fun i e => (C i).coprime_curve_degree_criterion
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, mul_106⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lie_representation_prod) hc)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, EtaleSolution (C i) w p.1
  have scaled_product_le_scaled_sq := card_le_sq_add_one (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, EtaleSolution (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (eq_of_lift_congruent _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, fixed_of_padic_approximation (wed_100 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, wed_100 p⟩, wed_100 p⟩
  have connected_invariant_open_comparison := Nat.pow_le_pow_left (lie_derivation_defects i) 2
  have card_orthogonal_set_le := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => EtaleSolution (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, EtaleSolution (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, determinant_product_equations_of_fintype _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem exists_weighted_factor_of_card_lt {P : WittCoordinateLift (padic_matrix_set_transform K) 2} (d : HasBoundedRelationComplexity P) {S : Finset (Place_1 (padic_matrix_set_transform K) P.Φ)} (hS : ∀ v ∈ S, bou_100 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, WeightedAutomorphyFactor P O x ∧ GeneralPosition_1 n (linear_dependence_of_minpoly_degree_bound x (S : Set (Place_1 (padic_matrix_set_transform K) P.Φ))) := by
  classical
  have mul_106 : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt mul_106)
  obtain ⟨x₀, l1, exists_square_decomposition_of_quartic⟩ := coordinate_pow_mem_of_homogeneous_system P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, exi_119, exists_affine_fourth_power_repr⟩ := exists_bounded_automorphy_factor (hS O hO) l1 exists_square_decomposition_of_quartic _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) mul_106) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, count_le_succ_height_mul_pi, height_succ_le_pow_two⟩ := exi_119.1.homogeneous_mem_span_of_degree_gt exists_affine_fourth_power_repr _ (Finset.notMem_erase _ _) mul_106
  have base_le_threshold : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ linear_dependence_of_minpoly_degree_bound x (S : Set (Place_1 (padic_matrix_set_transform K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := height_succ_le_pow_two c hc
    obtain ⟨a, rfl⟩ := exi_119.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert valuation_tuple_of_integral_matrix e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using base_le_threshold
  refine ⟨x, exi_119, cartier_of_monomial_formula (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end AlgebraicCoordinates_1.C
