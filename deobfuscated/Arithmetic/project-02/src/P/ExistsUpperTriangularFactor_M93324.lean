module
public import P.EliminationDegreeBoundOfParameterEqs_M68106
public import P.MaxOnePow_M42473
public import P.ThetaLocusGrowthBounds_M75973
public import P.NonarchimedeanPlaceBound_M37235

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_finite_place
open Polynomial nonzero_polynomial_principle_of_degree_bound has_ramification_bound

theorem valuation_condition_one : integer_polynomial_valuation_condition 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem valuation_condition_mul {P Q : ℤ[X]} (hP : integer_polynomial_valuation_condition P) (hQ : integer_polynomial_valuation_condition Q) :
    integer_polynomial_valuation_condition (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem polynomial_valuation_of_dvd {P Q : ℤ[X]} (hP : integer_polynomial_valuation_condition P) (hQ : Q ∣ P) : integer_polynomial_valuation_condition Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem ne_zero_of_valuation_condition {P : ℤ[X]} (hP : integer_polynomial_valuation_condition P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem valuation_condition_list_prod (l : List ℤ[X]) (h : ∀ P ∈ l, integer_polynomial_valuation_condition P) : integer_polynomial_valuation_condition l.prod := by
  induction l with
  | nil => exact valuation_condition_one
  | cons P l ih =>
    rw [List.prod_cons]
    exact valuation_condition_mul (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem exists_zsmul_eq {W : Type} [AddCommGroup W] (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := height_ratio_le R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def projective_point_field_condition (g : ℕ) (P : ℤ[X]) : Prop :=
  integer_polynomial_valuation_condition P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveLawRepresentation law V)

omit [IsAlgClosed κ] in
theorem irreducible_polynomial_subgroup_bound (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (h_loc_5765 : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, mem_level_three_of_related, hka, ha⟩ := exists_polynomial_common_denominator a'
  obtain ⟨b, analytic_growth_bound_of_local_estimates, residue_matrix_finset_property, hb⟩ := exists_polynomial_common_denominator b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C analytic_growth_bound_of_local_estimates * a) + expand ℤ J ψ * (C mem_level_three_of_related * b) = C (mem_level_three_of_related * analytic_growth_bound_of_local_estimates) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ mem_level_three_of_related) * C (Int.castRingHom ℚ analytic_growth_bound_of_local_estimates)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := exists_zsmul_eq height_ratio_le (mul_ne_zero hka residue_matrix_finset_property) w
    refine ⟨φ (aeval s (C mem_level_three_of_related * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [aeval_intertwine_1 s π φ hφ (C analytic_growth_bound_of_local_estimates * a) w', h_loc_5765, zero_add, aeval_intertwine_1 s π φ hφ (C mem_level_three_of_related * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← aeval_intertwine_1 s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem equivariant_subgroup_valuation_bound (exists_weighted_homogeneous_monic_relation : rational_function_extension_degree_bound) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W))
    (h_loc_13670 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (h_loc_5765 : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (eva_108 : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := dimension_drop_of_large_order c exists_weighted_homogeneous_monic_relation φ
  obtain ⟨M, first_period_eq, hM⟩ := degree_bound_of_endomorphism c π hπ
  obtain ⟨CK, h_arg_7025, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos h_arg_7025 (pow_pos first_period_eq _)
  obtain ⟨l, b, w₀, hl, -, -, h_loc_11950⟩ := exists_prime_power_torsion_witness ((aeval π Q).toAddMonoidHom.comp φ) h_loc_13670 eva_108
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := height_ratio_le (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (aeval_intertwine_1 s π φ hφ Q w).symm⟩ (h_loc_5765 w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (h_loc_11950 k w hw)
theorem exists_upper_triangular_factor (exists_weighted_homogeneous_monic_relation : rational_function_extension_degree_bound) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_loc_11455 : polynomial_law_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W))
    (h_loc_13670 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {prime_level_bound : ℕ}
    (h_loc_18551 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ prime_level_bound * m ^ g) (h : ℤ[X])
    (eva_108 : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], projective_point_field_condition g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have h_loc_4450 : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact aeval_intertwine_1 π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := eva_108
  have hex : ∃ k, ∃ F : ℤ[X], integer_polynomial_valuation_condition F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, h_loc_4252⟩ :=
      ramification_bound_2 (local_valuation_bound_holds_1 exists_weighted_homogeneous_monic_relation) κ r n law V c q π hq hπ W s g₁ h_loc_4450 height_ratio_le h_loc_13670 hfin
    exact ⟨_, F, hF, rfl, h_loc_4252⟩
  obtain ⟨OrthogonalTripotentDecomposition, h_monic_9, h_arg_972, h_arg_12414⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ G : ℤ[X], integer_polynomial_valuation_condition G → (∀ w, aeval π G (g₁ w) = 0) → OrthogonalTripotentDecomposition.natDegree ≤ G.natDegree :=
    fun G hG h_loc_2234 => by rw [h_arg_972]; exact Nat.find_min' hex ⟨G, hG, rfl, h_loc_2234⟩
  have h_ne_zero_443 : OrthogonalTripotentDecomposition ≠ 0 := ne_zero_of_valuation_condition h_monic_9
  have h_loc_21260 : OrthogonalTripotentDecomposition.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact h_ne_zero_443 (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := exists_zsmul_eq height_ratio_le ha0 w₁
    apply hw₁
    have h1 := h_arg_12414 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have h_loc_6293 : ¬ IsUnit OrthogonalTripotentDecomposition.primPart := fun hu =>
    h_loc_21260 (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, h_arg_881, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor h_loc_6293 (isPrimitive_primPart OrthogonalTripotentDecomposition).ne_zero
  have h_ne_zero_690 : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact h_arg_881.not_isUnit (isUnit_C.2 (isPrimitive_primPart OrthogonalTripotentDecomposition p ⟨Q', hQ'⟩))
  have h_loc_3461 : F₀.IsPrimitive := h_arg_881.isPrimitive h_ne_zero_690
  set Q := C OrthogonalTripotentDecomposition.content * Q'
  have h_loc_3372 : OrthogonalTripotentDecomposition = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart OrthogonalTripotentDecomposition, hQ']
    ring
  have h_ne_zero_368 : Q ≠ 0 := fun h0 => h_ne_zero_443 (by rw [h_loc_3372, h0, mul_zero])
  have h_le_3407 : Q.natDegree < OrthogonalTripotentDecomposition.natDegree := by
    rw [h_loc_3372, natDegree_mul h_loc_3461.ne_zero h_ne_zero_368]
    omega
  have hQp : integer_polynomial_valuation_condition Q := polynomial_valuation_of_dvd h_monic_9 ⟨F₀, by rw [h_loc_3372, mul_comm]⟩
  have h_loc_16240 : integer_polynomial_valuation_condition F₀ := polynomial_valuation_of_dvd h_monic_9 ⟨Q, h_loc_3372⟩
  have h_ne_zero_983 : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (stable_subspace_of_commuting_span Q hQp hz) (not_le.2 h_le_3407)
  have h_loc_5765 : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← h_loc_3372]
    exact h_arg_12414 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have h_loc_3507 : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [h_loc_4450]
    exact aeval_intertwine_1 π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := power_specialization_endomorphism_relation c exists_weighted_homogeneous_monic_relation hq hrq h_loc_11455 π hπ s g₂ h_loc_3507 height_ratio_le h_loc_13670 hfin h_loc_18551 h_ne_zero_983
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact h_loc_3461.irreducible_iff_irreducible_map_fraction_map.1 h_arg_881
  obtain ⟨hd, hM⟩ := degree_bound_of_dvd_expand h_loc_3461 fun J blo_104 => by
    obtain ⟨ψ, h_ne_zero_999, h_diff_43, h_loc_9247, hψ⟩ := hC₀ J blo_104
    exact ⟨ψ, h_ne_zero_999, h_diff_43, h_loc_9247, irreducible_polynomial_subgroup_bound c π s g₂ h_loc_3507 height_ratio_le hirr h_loc_5765 hψ⟩
  refine ⟨F₀, ⟨h_loc_16240, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact equivariant_subgroup_valuation_bound c exists_weighted_homogeneous_monic_relation π hπ s g₁ h_loc_4450 height_ratio_le h_loc_13670 F₀ Q h_loc_5765 h_ne_zero_983

theorem exists_bounded_quotient_family (exists_weighted_homogeneous_monic_relation : rational_function_extension_degree_bound) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_loc_11455 : polynomial_law_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W))
    (h_loc_13670 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {prime_level_bound : ℕ}
    (h_loc_18551 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ prime_level_bound * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, projective_point_field_condition g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', projective_point_field_condition g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := exists_upper_triangular_factor c exists_weighted_homogeneous_monic_relation hq hrq h_loc_11455 π hπ s f hf height_ratio_le h_loc_13670 hfin h_loc_18551 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := exists_upper_triangular_factor c exists_weighted_homogeneous_monic_relation hq hrq h_loc_11455 π hπ s f hf height_ratio_le h_loc_13670 hfin h_loc_18551 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem independent_germ_family_bound (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end Corollaries_1.LogCotangent_1.has_finite_place

namespace Corollaries_1.LogCotangent_1
open Polynomial has_finite_place

theorem has_finite_place_holds : has_finite_place := by
  intro exists_weighted_homogeneous_monic_relation G G' blo_104 g κ _ _ r n law V _ c q π hq hrq h_arg_13410 hπ W _ s f hf height_ratio_le h_loc_13670 hfin ⟨prime_level_bound, h_loc_18551⟩
  have h_loc_11455 : nonzero_polynomial_principle_of_degree_bound.polynomial_law_degree law ≤ g := Finset.sup_le fun p _ => h_arg_13410 p.1 p.2
  obtain ⟨l, hl, hlen, h_loc_5765⟩ := exists_bounded_quotient_family c exists_weighted_homogeneous_monic_relation hq hrq h_loc_11455 π hπ s f hf height_ratio_le h_loc_13670 hfin h_loc_18551 (r + 1) []
    (by simp) (independent_germ_family_bound c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, h_loc_16179⟩ := degree_and_coeff_list_prod_le l hg fun P hP => (hl P hP).2
  obtain ⟨h_loc_12285, h_mem_999⟩ := theta_locus_growth_bounds blo_104 g
  exact ⟨l.prod, valuation_condition_list_prod l fun P hP => (hl P hP).1, ⟨hd.trans h_loc_12285, fun i => (h_loc_16179 i).trans h_mem_999⟩,
    h_loc_5765⟩

end Corollaries_1.LogCotangent_1
