import P.ExistsBoundedAnnihilatorOfAeval_M11868
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : DifferentialLieComparison K N e) (g : DifferentialLieComparison K N e') : DifferentialLieComparison K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.eq_zero_of_residue_pairings x (congrFun
    (g.eq_zero_of_residue_pairings (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem primitive_element_presentation_comp {N e e' : ℕ} {f : DifferentialLieComparison K N e} {g : DifferentialLieComparison K N e'} {X Y Z : Set (finite_coordinate_space K N)} (h : f.PrimitiveElementPresentation X Y)
    (h' : g.PrimitiveElementPresentation Y Z) : (comp f g).PrimitiveElementPresentation X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, exi_122, evr_100⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero exi_122 (pow_ne_zero _ a0), ?_⟩
  convert evr_100 using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (aeval_smul_of_homogeneous_3 (g.hom i) a (f.arithmeticAction_1 x)).symm))

theorem exists_differential_lie_comparison [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (finite_coordinate_space K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ GeneralPosition_1 n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : DifferentialLieComparison K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.PrimitiveElementPresentation (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : ProjectiveKobayashiChain K q n T, ∀ ν ≤ T, wit_100 H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have jump_1 : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : DifferentialLieComparison K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.PrimitiveElementPresentation (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, primitive_element_presentation_comp p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose mem_succ_of_bounded_iteration m ψ a p using fun s => jump_1 (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => mem_succ_of_bounded_iteration
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem cartier_of_monomial_formula [Infinite K] {n : ℕ} {Y : Set (finite_coordinate_space K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    GeneralPosition_1 n Y := by
  rintro ⟨G, m, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (lift_compatibility_of_intertwining _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero symmetric_shear_conjugation (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_of_homogeneous_3 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem exists_bounded_irreducible_cover {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : GeneratedDegreeBound k 2) : CommonFormallyEtaleHypersurfaceChart G →
    ∃ (r : ℕ) (C : Fin r → WittCoordinateLift k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.integral_condition_of_dvd (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := specialize_of_kernel_inclusion (h.integral_condition_of_dvd (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev PadicComplexValuation (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem eq_of_lift_congruent (p q : PadicComplexValuation K) (c : padic_matrix_set_transform K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (padic_matrix_set_transform K)).injective ?_⟩
  have a : algebraMap K (padic_matrix_set_transform K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem eval_map_lift (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (padic_matrix_set_transform K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : ProjectiveEndomorphismData K δ)
theorem arithmetic_action_ne_zero {x : Fin 3 → K} (h : x ≠ 0) : f.arithmeticAction_1 x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.eq_zero_of_residue_pairings (up x) fun j => by rw [aeval_def, ← eval_map, eval_map_lift, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def bounded_comparison_of_total_degree (p : PadicComplexValuation K) : PadicComplexValuation K := .mk K _ (arithmetic_action_ne_zero f p.rep_nonzero)
theorem iterated_finite_family_bound (p : PadicComplexValuation K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((bounded_comparison_of_total_degree f)^[n] p).rep = c • f.arithmeticAction_1^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (arithmetic_action_ne_zero f ((bounded_comparison_of_total_degree f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => aeval_smul_of_homogeneous_3 (f.hom i) c _
theorem exists_finite_invariant_extension (S : Finset (PadicComplexValuation K)) (h : ∀ p ∈ S, f.EquivariantAnalyticProjection p.rep) : ∃ Z : Set (PadicComplexValuation K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (bounded_comparison_of_total_degree f) Z Z ∧ Set.InjOn (bounded_comparison_of_total_degree f) Z ∧ ∀ p ∈ Z, f.FermionicVacuumRelations p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (bounded_comparison_of_total_degree f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := iterated_finite_family_bound f p n
    refine ⟨n, n0, ?_⟩
    change (bounded_comparison_of_total_degree f)^[n] p = p
    rw [← ((bounded_comparison_of_total_degree f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (bounded_comparison_of_total_degree f)^[n] p) ⊆ Function.periodicPts (bounded_comparison_of_total_degree f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (bounded_comparison_of_total_degree f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (bounded_comparison_of_total_degree f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (bounded_comparison_of_total_degree f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := iterated_finite_family_bound f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def disjoint_average_norm_dist_bounds (h : 0 < δ) : E291425.DifferentialLieComparison (padic_matrix_set_transform K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.eq_zero_of_residue_pairings y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem coordinate_estimate_at_lift (h : 0 < δ) (p : PadicComplexValuation K) : ∃ a : padic_matrix_set_transform K, a ≠ 0 ∧ up (bounded_comparison_of_total_degree f p).rep = a • (disjoint_average_norm_dist_bounds f h).cont_diff_at_complex_linear_apply (up p.rep) := by
  obtain ⟨a, a0, e⟩ := iterated_finite_family_bound f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (padic_matrix_set_transform K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (eval_map_lift p.rep (f.F i)).symm))
end

def EtaleSolution (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (v : Place_1 (padic_matrix_set_transform K) P.Φ) (p : PadicComplexValuation K) : Prop := bou_100 P v ∧ v.valuation_tuple_compatibility P.y (up p.rep)
theorem EtaleSolution.eq {P : WittCoordinateLift (padic_matrix_set_transform K) 2} {v : Place_1 (padic_matrix_set_transform K) P.Φ} {p q : PadicComplexValuation K} (h : EtaleSolution P v p) (h' : EtaleSolution P v q) : p = q :=
  (h'.2.plane_interpolation_bound h.2).elim (eq_of_lift_congruent p q)

theorem number_field_finset_property_1 : exists_bounded_projective_kobayashi_chains := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := exists_finite_invariant_extension f S hS
  obtain ⟨G, m, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := not_not.1 hG
  obtain ⟨level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (g1.map (algebraMap K (padic_matrix_set_transform K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (padic_matrix_set_transform K)).injective)).2 symmetric_shear_conjugation)
  have determinant_bounds_of_local_subgroups : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (padic_matrix_set_transform K)) G) = 0 := fun p hp => by
    rw [eval_map_lift, show eval p.rep G = 0 from by_contra (lift_compatibility_of_intertwining _ ⟨p.rep_nonzero, h_loc_6351 p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := exists_bounded_irreducible_cover _ level_subgroup_of_matrix_and_polynomial
  generalize map (algebraMap K (padic_matrix_set_transform K)) G = G at level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups c1 c2
  have lie_derivation_defects : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have lie_representation_prod : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).ramification_index_pos
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have le_one_sub_inv_mul : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨PairedRepresentationBounds, h_loc_19712⟩ : ∃ PairedRepresentationBounds : (Σ i, Place_1 (padic_matrix_set_transform K) (C i).Φ × PadicComplexValuation K) → Prop, ∀ s, PairedRepresentationBounds s ↔ s.2.2 ∈ Z ∧ EtaleSolution (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (PadicComplexValuation K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, EtaleSolution (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have transfer_definable_iff_from_distinguished_model : ∀ s, PairedRepresentationBounds s → HasBoundedRelationComplexity (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (h_loc_19712 s).1 h
    exact bounded_complexity_of_valuation_tuples t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((lie_derivation_defects _).trans (Nat.le_mul_of_pos_left D δ0))
      (lie_derivation_defects _)).trans n1) a) eq_of_lift_congruent fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, PairedRepresentationBounds s → WeightedAutomorphyFactor (C s.1) s.2.1 x ∧
      GeneralPosition_1 n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, EtaleSolution (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : PairedRepresentationBounds s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (h_loc_19712 s).1 h
    choose v wed_100 using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have shifted_commutator_sandwich_eq_zero : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ EtaleSolution (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, wed_100 p⟩
    have mul_106 : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((wed_100 p).eq (e ▸ wed_100 q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (lie_derivation_defects s.1)) 3) (lie_derivation_defects s.1))
      omega
    generalize Finset.univ.image v = T at shifted_commutator_sandwich_eq_zero mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := shifted_commutator_sandwich_eq_zero _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt mul_106)
    obtain ⟨x₀, l1, exists_square_decomposition_of_quartic⟩ := coordinate_pow_mem_of_homogeneous_system (C s.1) (ne_of_mem_of_not_mem hw ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
    obtain ⟨x, exi_119, exists_affine_fourth_power_repr⟩ := exists_bounded_automorphy_factor h1.1 l1 exists_square_decomposition_of_quartic T ad_mul_vec_eq_inclusion_mul_ad_mul_projection (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) mul_106)
      fun w hw => let ⟨_, _, _, b⟩ := shifted_commutator_sandwich_eq_zero w hw; b.1
    obtain ⟨V, count_le_succ_height_mul_pi, height_succ_le_pow_two⟩ := exi_119.1.homogeneous_mem_span_of_degree_gt exists_affine_fourth_power_repr T ad_mul_vec_eq_inclusion_mul_ad_mul_projection mul_106
    have base_le_threshold : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, EtaleSolution (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := height_succ_le_pow_two c hc
        obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := shifted_commutator_sandwich_eq_zero w hw
        obtain ⟨a, rfl⟩ := exi_119.val (transfer_definable_iff_from_distinguished_model s h) projection_eq_of_bracket_eq_zero.1 e
        exact ⟨a, rfl, p, p1, p2, w, projection_eq_of_bracket_eq_zero, e⟩
    choose! a a1 a2 using base_le_threshold
    refine ⟨x, exi_119, cartier_of_monomial_formula (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have mem_succ_of_bounded_iteration : ∀ s, PairedRepresentationBounds s → ∃ (i : Fin r) (o : Over (disjoint_average_norm_dist_bounds f δ0) (C s.1) (C i)),
      (∀ v p, EtaleSolution (C s.1) v p → EtaleSolution (C i) (exists_residue_specialization o.φ v) (bounded_comparison_of_total_degree f p)) ∧ PairedRepresentationBounds ⟨i, exists_residue_specialization o.φ s.2.1, bounded_comparison_of_total_degree f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (h_loc_19712 s).1 h
    have com_109 := (disjoint_average_norm_dist_bounds f δ0).is_homogeneous_pull level_subgroup_of_matrix_and_polynomial.2
    have shifted_commutator_sandwich_eq_zero := (((C s.1).laurent_aeval_eq_zero_iff com_109).1 (projective_zero_count_bound (C s.1) com_109 t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (polynomial_bound_of_joint_filtration.le.trans g2)) (lie_derivation_defects _)).trans n1) a) eq_of_lift_congruent fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := coordinate_estimate_at_lift f δ0 p
        have mul_106 : aeval (up (bounded_comparison_of_total_degree f p).rep) G = 0 := determinant_bounds_of_local_subgroups _ (unit_equation_ratio_height_le (b p hp).1)
        rw [e, aeval_smul_of_homogeneous_3 level_subgroup_of_matrix_and_polynomial.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at mul_106
        exact ((disjoint_average_norm_dist_bounds f δ0).aeval_pull _ G).trans mul_106,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (disjoint_average_norm_dist_bounds f δ0).pull c2)
    rw [map_prod] at shifted_commutator_sandwich_eq_zero
    obtain ⟨i, -, mul_106⟩ := (C s.1).prime_height.exists_mem_finset_dvd shifted_commutator_sandwich_eq_zero
    obtain ⟨o⟩ := meromorphic_coordinate_criterion _ mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ v p, EtaleSolution (C s.1) v p → EtaleSolution (C i) (exists_residue_specialization o.φ v) (bounded_comparison_of_total_degree f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := coordinate_estimate_at_lift f δ0 p
      obtain ⟨scaled_product_le_scaled_sq, u, connected_invariant_open_comparison⟩ := o.exists_balanced_affine_rescaling e.2
      refine ⟨e.1.exists_residue_specialization (fun _ => ⟨_, rfl⟩) o (transfer_definable_iff_from_distinguished_model s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 scaled_product_le_scaled_sq, c • u, fun j => ?_⟩
      convert (connected_invariant_open_comparison j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, (h_loc_19712 _).2 ⟨unit_equation_ratio_height_le h0, ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ h1, t.image (bounded_comparison_of_total_degree f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (four_tuple_coordinates.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨unit_equation_ratio_height_le (b p hp).1, (b p hp).2.elim fun v e => ⟨_, ad_mul_vec_eq_inclusion_mul_ad_mul_projection v p e⟩⟩
  have ne : ∃ s, PairedRepresentationBounds s := by
    have shifted_commutator_sandwich_eq_zero : ∀ p : S, ∃ i, ∃ v : Place_1 (padic_matrix_set_transform K) (C i).Φ, v.valuation_tuple_compatibility (C i).y (up p.1.rep) := fun p => by
      have mul_106 := map_dvd (eval (up p.1.rep)) c2
      rw [determinant_bounds_of_local_subgroups _ (determinant_product_equations_of_fintype _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at mul_106
      exact mul_106.imp fun i e => (C i).coprime_curve_degree_criterion
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v wed_100 using shifted_commutator_sandwich_eq_zero
    obtain ⟨i, mul_106⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lie_representation_prod) polynomial_bound_by_sixth_power)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, EtaleSolution (C i) w p.1
    have scaled_product_le_scaled_sq := card_le_sq_add_one (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, EtaleSolution (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (eq_of_lift_congruent _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, fixed_of_padic_approximation (wed_100 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, wed_100 p⟩, wed_100 p⟩
    have connected_invariant_open_comparison := Nat.pow_le_pow_left (lie_derivation_defects i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, EtaleSolution (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (h_loc_19712 _).2 ⟨determinant_product_equations_of_fintype _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, EtaleSolution (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨determinant_product_equations_of_fintype _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, PairedRepresentationBounds s ∧ s.2.1.valuation_pow_degree_le_of_total_degree_le (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : Place_1 (padic_matrix_set_transform K) (C i).Φ | v.valuation_tuple_compatibility (C i).y (up p.rep)}).Finite :=
    fun i => map_zeta_ratio_inv_action.biUnion fun p _ => finite_compatible_places _ _
  have : Finite {s // PairedRepresentationBounds s ∧ s.2.1.valuation_pow_degree_le_of_total_degree_le (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod map_zeta_ratio_inv_action).image
    (Sigma.mk (β := fun i => Place_1 (padic_matrix_set_transform K) (C i).Φ × PadicComplexValuation K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (h_loc_19712 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine exists_differential_lie_comparison (σ := {s // PairedRepresentationBounds s ∧ s.2.1.valuation_pow_degree_le_of_total_degree_le (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (padic_matrix_set_transform K)).injective (frame_reciprocal_identity a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, shifted_commutator_sandwich_eq_zero, mul_106⟩ := mem_succ_of_bounded_iteration s h
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (hμ _ ⟨_, mul_106, rfl⟩).trans e.ge
  obtain ⟨l, ψ, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic, -, exi_119⟩ := exists_bounded_degree_map (fun _ => ⟨_, rfl⟩) o (transfer_definable_iff_from_distinguished_model s h) (transfer_definable_iff_from_distinguished_model _ mul_106) (hx s h).1 (hx _ mul_106).1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine ⟨⟨_, mul_106, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.antisymm (con_101 o.φ (hx s h).1.1 (hx _ mul_106).1.1).1).trans e⟩, l, ψ, analytic_at_of_local_condition, l1.trans o.algebraic_of_affine_coordinates,
    fun a => ?_, ?_⟩
  · have scaled_product_le_scaled_sq : exi_111 o.φ * (C i).e = δ * (C s.1).e := o.rank_mul_le_3
    have connected_invariant_open_comparison := (C s.1).ramification_index_pos
    rw [exists_square_decomposition_of_quartic a, one_mul] at scaled_product_le_scaled_sq
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have scaled_product_le_scaled_sq : bounded_comparison_of_total_degree f p ≠ bounded_comparison_of_total_degree f s.2.2 := fun e => b (four_tuple_coordinates a ((h_loc_19712 s).1 h).1 e)
    obtain ⟨c', connected_invariant_open_comparison⟩ := (exists_residue_specialization o.φ v).valuation_specialization_of_injective ((hx _ mul_106).1.1.reg _ fun e =>
      scaled_product_le_scaled_sq ((shifted_commutator_sandwich_eq_zero v p u).eq (e ▸ ((h_loc_19712 _).1 mul_106).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ mul_106).1.val (transfer_definable_iff_from_distinguished_model _ mul_106) (shifted_commutator_sandwich_eq_zero v p u).1 connected_invariant_open_comparison
    obtain ⟨t, t0, t1⟩ := exi_119 v c c' w connected_invariant_open_comparison
    exact ⟨t, t0, c', t1, _, unit_equation_ratio_height_le a, scaled_product_le_scaled_sq, _, shifted_commutator_sandwich_eq_zero v p u, connected_invariant_open_comparison⟩

end
end AlgebraicCoordinates_1.C
