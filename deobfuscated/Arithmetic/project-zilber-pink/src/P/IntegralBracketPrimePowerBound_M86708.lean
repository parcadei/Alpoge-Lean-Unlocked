import P.PrimeLevelGroupMembership_M43640
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)
section h_arg_8201
variable {Γ : Type} [Group Γ]
end h_arg_8201
section h_arg_9069
open Matrix
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
end h_arg_9069
section h_arg_14419
open Matrix
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
end h_arg_14419
section h_arg_2229
open Matrix
theorem integral_bracket_prime_power_bound [PolynomialMethods.T.Sc] (h_arg_6647 : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) (c : ℕ) : PolynomialMethods.T.determinant_product_equations (PolynomialMethods.T.WeightedIrreducibilityBounds c) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 1) PolynomialMethods.T.WeightedIrreducibilityBounds fun prime_weight_condition_4 : ℕ => ∀ (n : ℕ) (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : rational_transform_condition_1 n l) (d : LocalMatrixAlgebraData L l c a β B δ w t), B → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (2 * a + prime_weight_condition_4 * β)) t := by
  obtain ⟨prime_weight_condition_4, hG⟩ := h_arg_6647 c
  refine ⟨prime_weight_condition_4, fun n L l _ a β B δ w t d hB => ?_⟩
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have nor_101 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_loc_11927 := hG n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : IntegralMatrixRealization L 2 d.x := d.ty.1.conjugate_matrix_action_bound.2.1
  have hxc : IntegralMatrixRealization L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.x := d.norm_sq_mul_pow_le_sum_of_squares.1 d.x (by simp)
  choose π _ h_loc_10901 hπ using fun i : ℤ => h_loc_11927 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ prime_weight_condition_4 := by positivity
  have hlo_118 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + prime_weight_condition_4 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ prime_weight_condition_4 := by
    rw [← pow_mul, ← pow_add, mul_comm β prime_weight_condition_4]
  rw [d.tt.2.1 hB, e2]
  refine ⟨weight_space_projector_expansion L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_loc_10901 hlo_118 hB0,
    weight_space_projector_expansion L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_loc_10901 hlo_118 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ level_ne_one (by push_cast; nlinarith)
  · intro i y hy
    exact inv_mul_vec_eigenvector (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ level_ne_one (by push_cast; nlinarith)
end h_arg_2229
section h_arg_2158
open Matrix
end h_arg_2158
section h_arg_4671
variable {Γ : Type} [Group Γ]
end h_arg_4671
section h_arg_1543
variable {Γ : Type} [Group Γ]
end h_arg_1543
section h_arg_12740
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end h_arg_12740
section h_arg_13987
open Matrix
theorem prime_matrix_of_polynomial_method [PolynomialMethods.T.Sc] (h_arg_13651 : finite_scale_index.finitary_prime_condition.T.polynomial_method_hypothesis) (h_arg_7504 : finite_scale_index.finitary_prime_condition.T.polynomial_scalar_condition) (h_arg_9108 : finite_scale_index.finitary_prime_condition.T.scaled_polynomial_hypothesis) (admissible_group_condition : finite_scale_index.finitary_prime_condition.T.stabilizer_index_and_conjugate_bounds) (h_arg_710 : conjugate_rel_index_product_formula) (h_arg_11881 : count_of_invariant_set_family)
    (h_arg_4109 : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) (h_arg_6647 : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) : finite_scale_index.finitary_prime_condition.T.local_subgroup_index_comparison_condition := by
  intro c
  obtain ⟨lie_filtration_condition, hD⟩ := h_arg_13651 c
  obtain ⟨differential_continuity_condition_35, hT⟩ := h_arg_7504 c
  obtain ⟨complex_matrix_function_condition, hM⟩ := h_arg_9108 c
  obtain ⟨coordinate_sublattice_2, hS⟩ := admissible_group_condition c
  obtain ⟨extend_local_section, hE⟩ := h_arg_4109 c
  obtain ⟨prime_weight_condition_4, hG⟩ := integral_bracket_prime_power_bound h_arg_6647 c
  refine ⟨max (max lie_filtration_condition differential_continuity_condition_35) (max (max complex_matrix_function_condition coordinate_sublattice_2) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_le_3236⟩, ⟨h_loc_15807, hCS⟩, integral_finset⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_arg_10023, hT'⟩ := hT C h_le_3236
  obtain ⟨h_arg_14041, hM'⟩ := hM C h_loc_15807
  obtain ⟨h_arg_14809, hS'⟩ := hS C hCS
  refine ⟨prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have mul_map_div_of_fixed : l.Prime := Fact.out
  have h_loc_9606 : 0 < l := mul_map_div_of_fixed.pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast mul_map_div_of_fixed.one_lt.le
  have hβ := positive_exponent_at_three L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_loc_17258 := prime_level_subgroup_1 L l ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} with h_arg_12492
  set integral_matrix_candidates := G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} with h_arg_7375
  have h_le_3558 : t ∈ integral_matrix_candidates := d.tt.1
  have h_le_4013 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_le_3558).1
  obtain ⟨h_mem_1957, s, h_ne_zero_1119, hst⟩ := hT' n L l a β B δ w t d hB
  have double_block_equiv_1 := (hE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.ok.1).2.1
  have denominator_mul_height_le_prod := hG n L l a β B δ w t d hB
  have h_le_3522 : h_loc_17258 ≤ integral_matrix_candidates := fun g hg =>
    Subgroup.mem_inf.2 ⟨(prime_level_group_membership L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_le_7704 : h_loc_17258 ≤ prime_level_subgroup_1 L l := inf_le_left
  have h_mem_225 : ∀ g ∈ prime_level_subgroup_1 L l, g ∈ integral_matrix_candidates → g ∈ h_loc_17258 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_loc_6236 := principal_subgroup_le_compact d C integral_finset
  have h_le_2657 : d.P C ≤ prime_level_subgroup_1 L l := h_loc_6236.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (prime_level_group_membership L (h_le_2657 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ smooth_mollifier_commutator_deriv_bound {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact mem_commutator_bound_mono (by simp) h5
  have h_loc_23231 : ∀ x y z : rational_transform_condition_1 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ integral_matrix_candidates, h_loc_17258.relIndex (h_loc_17258.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := exists_prime_power_inverse_bound z
    obtain ⟨s', _, hs'⟩ := exists_prime_level_cover h_arg_11881 L (2 * N) β hβ
    refine (relative_index_le_card_of_cover h_loc_17258 (prime_level_subgroup_1 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_loc_213, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_7704 hk)
      have h_loc_9730 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_loc_23231 _ _ _ h_loc_9730 h_loc_213 ((G L ℚ_[l]).inv_mem h_loc_9730)) (conjugate_inverse_bound hN ist_101 ite_101)
    · intro g hg g' hg' h3
      have hle := conjugate_subgroup_le_integral_matrices integral_matrix_candidates h_loc_17258 h_le_3522 hz
      exact h_mem_225 _ h3 (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem (hle hg)) (hle hg'))
  have hlo_102 := conjugate_mem_compact_of_prime_level d hB C integral_finset
  obtain ⟨sY, _, hsY⟩ := exists_prime_level_cover h_arg_11881 L (2 * (2 * a + prime_weight_condition_4 * β)) β hβ
  have h_le_3095 : {y : rational_transform_condition_1 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') = y}.Finite := by
    refine (finite_and_ncard_le_of_cover _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ prime_level_subgroup_1 L l then
      ((h.choose * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') else ((1 : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_loc_213, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_2657 hk)
    have hb : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (2 * (2 * a + prime_weight_condition_4 * β))) (t⁻¹ * k * t) := by
      have := conjugate_inverse_bound (normalized_inverse_data_inv denominator_mul_height_le_prod) ist_101 ite_101
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) h_loc_213 h_le_4013) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ prime_level_subgroup_1 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨matrix_comparison_of_local_data, h_le_6153⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hlo_102 _ ((d.P C).mul_mem ((d.P C).inv_mem matrix_comparison_of_local_data) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (prime_level_subgroup_1 L l).mul_mem ((prime_level_subgroup_1 L l).inv_mem h_le_6153) h3
  obtain ⟨s0, h_loc_4233, hs0⟩ := h_arg_11881 n L l 0 (C * β)
  let lie_bracket_matrix_intertwine : rational_transform_condition_1 n l → rational_transform_condition_1 n l := fun a' =>
    if h : ∃ m ∈ h_loc_17258, a'⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let determinant_product_equations_of_pos := (s0.filter (fun a' => ∃ m ∈ h_loc_17258, a'⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹)).image lie_bracket_matrix_intertwine
  have h_le_2642 : determinant_product_equations_of_pos.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_loc_4233
  have h_le_1065 : ∀ a' ∈ determinant_product_equations_of_pos, a' ∈ h_loc_17258 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [lie_bracket_matrix_intertwine, dif_pos hb']
    exact hb'.choose_spec.1
  have h_exists_51 : ∀ m ∈ h_loc_17258, ∃ a' ∈ determinant_product_equations_of_pos, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_le_6811, ist_101, ite_101⟩ := prime_level_group_membership L (h_le_7704 hm)
    obtain ⟨b, hb, dedekind_bound_of_eliminant⟩ := hs0 m h_le_6811 ⟨by simpa using ist_101, by simpa using ite_101⟩
    have hex : ∃ m ∈ h_loc_17258, b⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, dedekind_bound_of_eliminant⟩
    refine ⟨lie_bracket_matrix_intertwine b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [lie_bracket_matrix_intertwine, dif_pos hex]
    obtain ⟨hm0, h_arg_3845⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_loc_17258 := h_loc_17258.mul_mem (h_loc_17258.inv_mem hm0) hm
    have h_le_3296 : hex.choose⁻¹ * m ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).mul_mem ((bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).inv_mem h_arg_3845) dedekind_bound_of_eliminant
    exact mem_principal_of_congruence d hB C _ (h_le_7704 hmem) (Subgroup.mem_inf.1 hmem).2 h_le_3296
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (rational_transform_condition_1 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l) →
        ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_arg_11869, hs1⟩ := exists_prime_level_cover h_arg_11881 L (h_arg_14041 * β) β hβ
    let F : rational_transform_condition_1 n l → rational_transform_condition_1 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ prime_level_subgroup_1 L l then
        ((h.choose * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') else ((1 : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_arg_11869, ?_⟩
    rintro k hk ⟨g, hg, has_independent_restrictions, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_loc_13637 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_loc_13637) hg h_loc_13637
    have h_loc_18139 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : rational_transform_condition_1 n l) : transform_compatible n ℚ_[l]), has_independent_restrictions,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_loc_24669 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ prime_level_subgroup_1 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have noe_100 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_loc_18139 h_loc_24669
    have h_loc_3522 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) (hPG _ hq) h_le_4013
    obtain ⟨a', ha', h4⟩ := hs1 _ h_loc_3522 noe_100
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ prime_level_subgroup_1 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨matrix_comparison_of_local_data, hlo_139⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hlo_102 _ ((d.P C).mul_mem ((d.P C).inv_mem matrix_comparison_of_local_data) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (prime_level_subgroup_1 L l).mul_mem ((prime_level_subgroup_1 L l).inv_mem hlo_139) h4
  have h_loc_16054 : ∀ u, PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_arg_14809 * β) * (prime_level_subgroup_1 L l).relIndex (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ∧
      (h_loc_17258.map (MulAut.conj t).toMonoidHom).relIndex
        (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) ≤ l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨scalar_tower_submodule_bound, differential_mem_sup⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨scalar_tower_submodule_bound, ?_⟩
    obtain ⟨s2, h_arg_11321, det_eq_weight_two_minor⟩ := exists_prime_level_cover h_arg_11881 L (h_arg_14809 * β) β hβ
    refine ((relative_index_le_card_of_cover (h_loc_17258.map (MulAut.conj t).toMonoidHom) ((prime_level_subgroup_1 L l).map (MulAut.conj t).toMonoidHom)
      (integral_matrix_candidates ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) ((u * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_arg_11321)
    · intro g hg
      have h_lt_599 : g ∈ integral_matrix_candidates := (Subgroup.mem_inf.1 hg).1
      have h_le_7478 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_lt_599).1
      obtain ⟨a', ha', h4⟩ := det_eq_weight_two_minor _ (h_loc_23231 _ _ _ ((G L ℚ_[l]).inv_mem h_le_4013) h_le_7478 h_le_4013) (differential_mem_sup g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_lt_130⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_lt_130
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_lt_130]; group
      have h_loc_19227 : k ∈ integral_matrix_candidates := by
        rw [hk']
        exact integral_matrix_candidates.mul_mem (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem h_le_3558)
          (integral_matrix_candidates.mul_mem (integral_matrix_candidates.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_le_3558
      refine Subgroup.mem_map.2 ⟨k, h_mem_225 k hk h_loc_19227, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_lt_130
  have commuting_matrix_polynomial_relation : ∀ k ∈ d.P C, ∃ g ∈ arithmetic_matrix_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (arithmetic_matrix_subgroup L ℚ_[l]).mul_mem h_mem_1957
      (parabolic_automorphism_normalizes_subgroup L double_block_equiv_1 k (parabolic_automorphism_of_group_mem L (hPG k hk)) _ ((arithmetic_matrix_subgroup L ℚ_[l]).inv_mem h_mem_1957)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_loc_6236 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ prime_level_subgroup_1 L l := by
    rintro k _ k' _ ⟨g, hg, has_independent_restrictions, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [has_independent_restrictions]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (prime_level_subgroup_1 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') = ((k' * t : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, analytic_condition_12, h_loc_20465⟩ := subgroup_prime_power_window d.K' (prime_level_subgroup_1 L l) integral_matrix_candidates h_loc_17258 (d.P C) (arithmetic_matrix_subgroup L ℚ_[l]) t
    (fun u => PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l)
    (l ^ a) (l ^ (h_arg_14809 * β)) (l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2))
    (pow_pos h_loc_9606 a) inf_le_left h_loc_6236 h_le_3558 h_le_7704 h_le_3522 h_mem_225
    (hD' n L l a β B δ w t d)
    (fun u hu => mem_arithmetic_subgroup_of_period_isogeny L (exists_homogeneous_polynomial_over_algebra l) hu)
    (fun m hm g hg => parabolic_automorphism_normalizes_subgroup L double_block_equiv_1 m (parabolic_automorphism_of_group_mem L (prime_level_group_membership L (h_le_7704 hm)).1) g hg)
    h_loc_16054
    (fun S' h_arg_5329 h1 h2 => subgroup_commutation_reduction h_arg_710 integral_matrix_candidates h_loc_17258 S' t s h_le_3558 h_ne_zero_1119 hst h_le_3522 h_arg_5329 hcomm h1 h2)
    h_le_3095.toFinset (fun y => h_le_3095.mem_toFinset)
    determinant_product_equations_of_pos h_le_2642 h_le_1065 h_exists_51
    hrefl hsymm hsep hN1 commuting_matrix_polynomial_relation
  have h_le_7729 : prime_weight_condition_4 ≤ prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_le_2657, bounded_family_le_compact d _ (by omega), h_le_4013,
    normalized_inverse_data_mono denominator_mul_height_le_prod (pow_le_pow_right₀ level_ne_one (Nat.add_le_add_left (Nat.mul_le_mul h_le_7729 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(analytic_condition_12 k hk).1, (analytic_condition_12 k hk).2.1,
      fun k' hk' g hg has_independent_restrictions h3 => (analytic_condition_12 k hk).2.2 k' hk' ⟨g, hg, has_independent_restrictions, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_arg_14809 * β) + β) * n ^ 2 ≤ (2 * h_arg_14809 + 1) * c ^ 2 * β := by
    calc (2 * (h_arg_14809 * β) + β) * n ^ 2 = ((2 * h_arg_14809 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_arg_14809 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_arg_14809 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_arg_14041 * β) + β) * n ^ 2 ≤ (2 * h_arg_14041 + 1) * c ^ 2 * β := by
    calc (2 * (h_arg_14041 * β) + β) * n ^ 2 = ((2 * h_arg_14041 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_arg_14041 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_arg_14041 + 1) * c ^ 2 * β := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : h_arg_14809 * β + (2 * (h_arg_14809 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_arg_14041 * β) + β) * n ^ 2 ≤
      (prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β := by
    have e : (prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β =
        prime_weight_condition_4 * β + (h_arg_14809 * β + (2 * h_arg_14809 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_arg_14041 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have ten_101 : l ^ (h_arg_14809 * β) * l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) ≤
      l ^ ((prime_weight_condition_4 + h_arg_14809 + (2 * h_arg_14809 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_arg_14041 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_loc_9606 parabolic_lie_automorphism_exp_of_nilpotent_ad
  calc V.card * l ^ a ≤ l ^ (h_arg_14809 * β) * l ^ ((2 * (h_arg_14809 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_arg_14041 * β) + β) * n ^ 2) * S.card := h_loc_20465
    _ ≤ _ := Nat.mul_le_mul_right _ ten_101
end h_arg_13987
end finite_scale_index.finitary_prime_condition
