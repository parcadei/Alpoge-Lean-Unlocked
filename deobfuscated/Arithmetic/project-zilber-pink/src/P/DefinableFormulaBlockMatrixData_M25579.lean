import P.WeightPairingOfTwistedConjugacy_M52665
import P.AevalPreservesCongruence_M95820
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {n M q : ℕ} {D : IsHypersurfacePresentation} {α β δ S : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {x y : complex_coordinate_condition D.n ℝ}

abbrev finite_type_countable_fibre_relations (n : ℕ) : transform_compatible n ℤ →+* transform_compatible n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev matrix_degree_condition_1 (n : ℕ) : Subring (transform_compatible n ℚ) := (finite_type_countable_fibre_relations n).range
theorem matrix_transfer_injective : Function.Injective (finite_type_countable_fibre_relations n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem substitution_sub_one_radius {A B : transform_compatible n ℤ} : ConjugatePeriodLattice M A B ↔ ∃ S ∈ matrix_degree_condition_1 n, finite_type_countable_fibre_relations n A = finite_type_countable_fibre_relations n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := matrix_transfer_injective (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem smul_mem_of_den_dvd {A : transform_compatible n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ matrix_degree_condition_1 n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem denominator_dvd_of_integral_smul {A : transform_compatible n ℚ} (p : 0 < q) (h : q • A ∈ matrix_degree_condition_1 n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem eq_of_nsmul_eq_of_pos {A B : transform_compatible n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (analytic_growth_of_local_bounds p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem is_unit_det_of_ordered_family_iso (h : D.OrderedFamilyIso D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijective_mul_vec_and_image_cover h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem ordered_family_iso_of_lift (u : IsUnit α.det) (h : SurjectiveParabolicLieEndomorphism D.L α) (m : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y ∈ D.X) : D.OrderedFamilyIso D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem paired_matrix_action_mul (α β : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D (α * β) y = aeval_preserves_congruence D α (aeval_preserves_congruence D β y) :=
  (congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec _ _ _).symm
theorem one_action_eq (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D 1 y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem action_matrix_mul_vec (γ : matrix_transformation_group D.n) : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem eval_mul_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (action_matrix_mul_vec γ)
theorem mul_vec_apply_mem_subring (h : D.OrderedFamilyIso D α) (m : y ∈ D.X) : aeval_preserves_congruence D α y ∈ D.X := h.2.2.2 y m
theorem ordered_family_iso_one : D.OrderedFamilyIso D 1 := ordered_family_iso_of_lift (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (one_action_eq y) m
theorem ordered_family_iso_mul_1 (h : D.OrderedFamilyIso D α) (h' : D.OrderedFamilyIso D β) : D.OrderedFamilyIso D (α * β) :=
  ordered_family_iso_of_lift (by rw [det_mul]; exact (is_unit_det_of_ordered_family_iso h).mul (is_unit_det_of_ordered_family_iso h')) (SurjectiveParabolicLieEndomorphism.mul h.2.2.1 h'.2.2.1) fun y m => by
    change aeval_preserves_congruence D _ y ∈ _
    rw [paired_matrix_action_mul]; exact mul_vec_apply_mem_subring h (mul_vec_apply_mem_subring h' m)
theorem ordered_family_iso_inv (h : D.OrderedFamilyIso D α) : D.OrderedFamilyIso D α⁻¹ :=
  ordered_family_iso_of_lift (isUnit_nonsing_inv_det _ (is_unit_det_of_ordered_family_iso h)) (SurjectiveParabolicLieEndomorphism.exi_104 h.2.2.1 (mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (bijective_mul_vec_and_image_cover h).2 m
    change aeval_preserves_congruence D _ (aeval_preserves_congruence D α z) ∈ _
    rwa [← paired_matrix_action_mul, nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso h), one_action_eq]
theorem preserves_bilinear_form (h : D.OrderedFamilyIso D α) : αᵀ * scaled_mul_mem_filtration D.L ℚ * α = scaled_mul_mem_filtration D.L ℚ := SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h.2.2.1 (mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h))
theorem exists_witness_of_equiv_pullbacks (h : D.OrderedFamilyIso D δ) (s : S ∈ matrix_degree_condition_1 D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ matrix_degree_condition_1 D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (preserves_bilinear_form h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : complex_coordinate_condition D.n ℤ, finite_type_countable_fibre_relations _ (ad D.L ℤ y) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => matrix_transfer_injective ?_, ?_⟩, substitution_sub_one_radius.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, int_mul_vec_cast_rat]
    exact h.2.2.1 _
  · rw [← funext (eval_mul_arithmetic_action γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (bijective_mul_vec_and_image_cover h).2
theorem congruence_subgroup_decomposition (h : γ ∈ D.norm_kronecker_eq_mul M) : D.OrderedFamilyIso D (inv_height_bound_iff_mul_mem γ) := (canonical_heights D M).2 γ (((canonical_heights D M).1 γ).1 h).1
theorem exists_entry_sub_one_eq_mul (h : γ ∈ D.norm_kronecker_eq_mul M) : ConjugatePeriodLattice M γ.1 1 := (((canonical_heights D M).1 γ).1 h).2
theorem determinant_fiber_bound_1 {N : ℕ} (h : γ ∈ D.norm_kronecker_eq_mul N) (c : ConjugatePeriodLattice M γ.1 1) : γ ∈ D.norm_kronecker_eq_mul M :=
  Subgroup.subset_closure ⟨(((canonical_heights D N).1 γ).1 h).1, c⟩
theorem rescaled_vector_mem (h : γ ∈ D.norm_kronecker_eq_mul M) (m : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := eval_mul_arithmetic_action γ y ▸ mul_vec_apply_mem_subring (congruence_subgroup_decomposition h) m
theorem congruent_one_of_intertwining {A : transform_compatible n ℤ} (h : ConjugatePeriodLattice M A 1) : ∃ S ∈ matrix_degree_condition_1 n, finite_type_countable_fibre_relations n A = 1 + M • S := by simpa only [map_one] using substitution_sub_one_radius.1 h
theorem affine_relation_arithmetic_action (h : D.OrderedFamilyIso D α) (a : q • α ∈ matrix_degree_condition_1 D.n) (a' : q • α⁻¹ ∈ matrix_degree_condition_1 D.n) (d : 3 * q ^ 2 ∣ M) {A : transform_compatible D.n ℤ} (c : ConjugatePeriodLattice M A 1) :
    ∃ S ∈ matrix_degree_condition_1 D.n, α * finite_type_countable_fibre_relations _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := congruent_one_of_intertwining c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem differential_condition_of_modular_data : analytic_differential_condition_3 := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := exists_common_positive_denominator (scaled_mul_mem_filtration D.L ℚ)⁻¹ (scaled_mul_mem_filtration D.L ℚ)⁻¹
  have entry_condition := Nat.mul_pos d0 q0
  have shifted_commutator_sandwich_eq_zero : ∀ α, BoundedPolynomialData D q α → (d * q) • α ∈ matrix_degree_condition_1 D.n ∧ (d * q) • α⁻¹ ∈ matrix_degree_condition_1 D.n := fun α h => by
    obtain ⟨B, e⟩ := smul_mem_of_den_dvd h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (smul_mem_of_den_dvd h.2) d, A * Bᵀ * scaled_mul_mem_filtration D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show finite_type_countable_fibre_relations _ A = d • (scaled_mul_mem_filtration D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show finite_type_countable_fibre_relations _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show finite_type_countable_fibre_relations _ (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (scaled_mul_mem_filtration D.L ℚ)⁻¹ * αᵀ * scaled_mul_mem_filtration D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, preserves_bilinear_form h.1, nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : BoundedPolynomialData D q 1 := ⟨ordered_family_iso_one, denominator_dvd_of_integral_smul q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at entry_condition shifted_commutator_sandwich_eq_zero
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (shifted_commutator_sandwich_eq_zero α h).1
  choose r r1 r2 using fun t : transform_compatible D.n (ZMod (3 * Q ^ 2)) => show ∃ β, BoundedPolynomialData D q β ∧ ∀ α, BoundedPolynomialData D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, BoundedPolynomialData D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (transform_compatible D.n (ZMod (3 * Q ^ 2)))
  have mul_106 : ∀ i, BoundedPolynomialData D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → transform_compatible D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(mul_106 i).1, denominator_dvd_of_integral_smul entry_condition (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).1⟩, ordered_family_iso_inv (mul_106 i).1, denominator_dvd_of_integral_smul entry_condition (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := affine_relation_arithmetic_action (mul_106 i).1 (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).1 (shifted_commutator_sandwich_eq_zero _ (mul_106 i)).2 m (exists_entry_sub_one_eq_mul g)
    obtain ⟨δ, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (mul_106 i).1 (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (mul_106 i).1)) s c
    exact ⟨δ, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (mul_106 i).1)]⟩
  · obtain ⟨S, s, c⟩ := substitution_sub_one_radius.1 (local_conjugacy_of_period_lattice.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := eq_of_nsmul_eq_of_pos entry_condition (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (M := 3) (ordered_family_iso_mul_1 h.1 (ordered_family_iso_inv b.1)) (mul_mem s (shifted_commutator_sandwich_eq_zero β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso b.1)]⟩

theorem ratio_eq_of_homogeneous_elimination_1 {κ : Type} {u v : κ → ℂ} (h : HomogeneousEliminationData u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem right_coordinate_ne_zero {κ : Type} {u v : κ → ℂ} (h : HomogeneousEliminationData u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem homogeneous_elimination_of_weighted_matrix {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : HomogeneousEliminationData u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem elimination_data_of_arithmetic_action {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.norm_kronecker_eq_mul M) (m : y ∈ D.X) :
    HomogeneousEliminationData (θ y) (θ (arithmeticAction_1 γ y)) := (h.sep _ m _ (rescaled_vector_mem g m)).2 ⟨γ, g, rfl⟩
theorem prime_power_modulus_comparison {a : ℕ} {𝒜 : Fin a → transform_compatible D.n ℚ} (h : Sig_100 M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem def_100 (C : D.LevelIndexedCoordinateFamily) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem exists_independent_descent (hk : siegel_uniformization_of_galois_compatibility) (pc : joint_weight_filtration) : number_field_prime_condition_16 := by
  rintro D C M a 𝒜 σ x x' u L unit_equation_ratio_height_le blo_106 m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (ratio_eq_of_homogeneous_elimination_1 ((C.ex M σ L.1 (prime_power_modulus_comparison L) blo_106).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (aeval_preserves_congruence D (𝒜 i) x) t / C.θ 3 (aeval_preserves_congruence D (𝒜 i) x) s) = C.θ 3 (aeval_preserves_congruence D (𝒜 i) x') t / C.θ 3 (aeval_preserves_congruence D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).1 _ (mul_vec_apply_mem_subring I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (graded_matrix_ring C) (graded_matrix_ring C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have is_compatible_lie_extension := Nat.mul_pos d0 M0
  have c1 : ConjugatePeriodLattice M (u' (d * M)) 1 := by
    have := conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u' (d * M))) (conjugate_period_lattice_trans (is_symm_congr (w.2.2.2.1 _ _ is_compatible_lie_extension (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact conjugate_period_lattice_trans (is_symm_congr this) (conjugate_period_lattice_of_dvd_1 (dvd_mul_left _ _) (e _ is_compatible_lie_extension))
  obtain ⟨S, s1, e1⟩ := affine_relation_arithmetic_action I (smul_mem_of_den_dvd a1) (smul_mem_of_den_dvd a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := congruent_one_of_intertwining (conjugate_period_lattice_trans (is_symm_congr ((C.wf _ _ _ _ m').2.2.2.1 3 _ is_compatible_lie_extension
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', mul_vec_eq_zero_of_det_ne_zero, spe_100⟩ := congruent_one_of_intertwining (reverse_mul_congruent_one (e _ is_compatible_lie_extension))
  obtain ⟨R, determinant_product_equations_of_pos, finite_prime_condition_of_max_valuation_diff⟩ := substitution_sub_one_radius.1 (l _ is_compatible_lie_extension)
  have hB' : finite_type_countable_fibre_relations _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at spe_100
  rw [map_mul, map_mul, show finite_type_countable_fibre_relations _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at finite_prime_condition_of_max_valuation_diff
  have integral_polynomial_hypothesis_of_aux_conditions : β = finite_type_countable_fibre_relations _ (v (d * M)) * α * finite_type_countable_fibre_relations _ (u' (d * M)) - M • (R * finite_type_countable_fibre_relations _ (u' (d * M)) + finite_type_countable_fibre_relations _ B * R') := by
    rw [eq_of_nsmul_eq_of_pos d0 finite_prime_condition_of_max_valuation_diff, add_mul, mul_assoc β, spe_100, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (M := 3) (ordered_family_iso_mul_1 J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem determinant_product_equations_of_pos ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ mul_vec_eq_zero_of_det_ne_zero)) (smul_mem_of_den_dvd a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) integral_polynomial_hypothesis_of_aux_conditions).trans ?_
    generalize R * finite_type_countable_fibre_relations _ (u' (d * M)) + finite_type_countable_fibre_relations _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize finite_type_countable_fibre_relations _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := elimination_data_of_arithmetic_action (def_100 C) evr_100 (mul_vec_apply_mem_subring I w.2.1)
  rw [← eval_mul_arithmetic_action, blm_100, ← paired_matrix_action_mul, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso I)] at p
  exact (map_div₀ σ _ _).trans ((ratio_eq_of_homogeneous_elimination_1 ((C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 _ _ _ m' c').2.2 s t).symm.trans (ratio_eq_of_homogeneous_elimination_1 p s t))

end finite_scale_index.Z.Ari_100
