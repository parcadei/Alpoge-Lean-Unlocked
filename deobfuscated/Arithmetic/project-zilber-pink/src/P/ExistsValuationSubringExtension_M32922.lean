import P.EventuallyConstantAdjoinOfUltralimit_M59104
import P.ValuationEqOneOfMulEqOne_M53215
set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory SiegelGeometry.scalar_extension_condition_1 is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis not_mem_of_residue_relations)
open SiegelGeometry.CompatibleRealComplexCoordinates (valuation_eq_one_of_mul_eq_one_1)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem exists_valuation_subring_extension_1 (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem identity_lie_transform (l : ℕ) : lie_coordinate_transform l (1 : upper_half_plane_relation (g + r) ℤ) :=
  ⟨(submatrix_one _ injective_matrix_family_form).symm.subst
    (motive := (congruent_at_prime 32 · 1)) (scaled_corrections_mem_valuation_subring.congruent_at_prime_refl _ _), by rw [transpose_one, one_mul, mul_one]; exact scaled_corrections_mem_valuation_subring.congruent_at_prime_refl _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((spe_100 g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem valuation_estimate_of_evaluation_ne_zero (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (homogeneous_relation_of_graded_vanishing : hypersurface_number_field_valuation_bound) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (valuation_nat_cast_eq_one_of_ne_zero : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : FiniteRelationWitnesses g M} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {u : IntegralLieBracketBasis (g + r) → L}
    (hu : ∀ a, j (u a) = lattice_span_locus_mono l c₀ T a) {x : is_admissible_complex_matrix g r M → L} (hx : ∀ c, j (x c) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M) (s2 : s (not_mem_of_residue_relations (2 * l) 1) = not_mem_of_residue_relations (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (is_admissible_complex_matrix g r M)} (q : admissible_matrix_set_condition Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, PolarizedPeriodData l a → v (σ (u a) - u a) < 1) (a : IntegralLieBracketBasis (g + r)) (ha : PolarizedPeriodData l a) : σ (u a) = u a := by
  have analytic_at_of_local_condition := hl.pos
  obtain ⟨O, hO⟩ := exists_valuation_subring_extension_1 v j
  obtain ⟨A, -, k, hk⟩ := uniform_points_of_local_bounds_2 g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (galois_equivariant_correspondence_growth.dou_100 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, galois_equivariant_correspondence_growth.dou_100, ex_pow, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (number_field_prime_condition_16.quadratic_exp_invariant_int_shift (8 * k * d * l ^ 3))
  have y := valuation_nat_cast_eq_one_of_ne_zero (M * l) (by positivity)
  have := (homogeneous_relation_of_graded_vanishing g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (valuation_root_of_unity_2 _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (identity_lie_transform l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem polynomial_bound_of_height (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (homogeneous_relation_of_graded_vanishing : hypersurface_number_field_valuation_bound) (finite_family_of_valuation_bound : hypersurface_number_field_valuation_condition) (aut : F.zilber_pink_height_bound_13) : valuation_height_condition_3 := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O def_101 ist_100 matrix_criterion_of_valuation_reduction ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.field_tower_polynomial_criterion.1
  obtain ⟨c, finite_family_of_valuation_bound⟩ := finite_family_of_valuation_bound g r M m n lw
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := finite_family_of_valuation_bound L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (matrix_submodule T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[matrix_submodule T] L, ∃ σ : L ≃ₐ[matrix_submodule T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have affine_combination_mem_target : ∀ i, T i ∈ matrix_submodule T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[matrix_submodule T] L, ∀ a ∈ matrix_submodule T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have minpoly_eq_of_monic_irreducible : ∀ σ : L ≃ₐ[matrix_submodule T] L, ∀ a ∈ divisor_section_space_1 T, σ a ∈ divisor_section_space_1 T := fun σ a => map_mem_divisor_section_space (σ : L →+* L) fun i => fx σ _ (affine_combination_mem_target i)
  obtain ⟨v, wed_100⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[matrix_submodule T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ divisor_section_space_1 T, v a ≤ 1 := fun a h => (wed_100 a).trans_le ((O.valuation_le_one_iff _).2 (mem_iff_forall_valuation_subrings.1 (minpoly_eq_of_monic_irreducible σ₂ a h) O def_101 ist_100))
  have exists_monic_division_degree_bound : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ mem_valuation_subring_of_over T → a ∈ divisor_section_space_1 T := fun k a com_109 h => by
    have := mul_mem (rat_cast_mem T (k : ℚ)⁻¹) (mem_field_of_mem_valuation_set h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 com_109)] at this
  have valuation_nat_cast_eq_one_of_ne_zero : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k com_109 => valuation_eq_one_of_mul_eq_one_1 v (valuation_nat_cast_eq_one_of_base_mem v k) (le _ (rat_cast_mem T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 com_109), map_one])
  have h_mem_1044 : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => exists_monic_division_degree_bound N _ D.mod.pos.ne' (D.mod.hs i).1
  have com_109 : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have generator_u_ne_zero : ∀ a, PolarizedPeriodData l a → T 0 ^ X ^ c * G.U l a ∈ divisor_section_space_1 T ∧ T 0 ^ X ^ c * G.U' l a ∈ divisor_section_space_1 T := fun a h =>
    ⟨exists_monic_division_degree_bound _ _ com_109 (by rw [← mul_assoc]; push_cast; exact (determinant_product_equations_of_fintype a h _ (.inr le_rfl)).1),
      exists_monic_division_degree_bound _ _ com_109 (by rw [← mul_assoc]; push_cast; exact (determinant_product_equations_of_fintype a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * eval_int_mv_polynomial T J) = 1 := (wed_100 _).trans ((congrArg _ (fx _ _ (mul_mem (affine_combination_mem_target 0) (aeval_mem_of_integral_coeffs (matrix_submodule T) affine_combination_mem_target J)))).trans matrix_criterion_of_valuation_reduction)
  have wei_121 := valuation_eq_one_of_mul_eq_one_1 v (le _ (coordinate_mem_generated T 0)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) (coordinate_mem_generated T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | PolarizedPeriodData l a} ∪ G.U' l '' {a | PolarizedPeriodData l a},
      T 0 ^ e * a ∈ divisor_section_space_1 T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (minpoly_eq_of_monic_irreducible σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, affine_combination_mem_target 0⟩ : matrix_submodule T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← wed_100]; exact x)
    rwa [map_mul, map_pow, fx σ _ (affine_combination_mem_target 0), ← mul_sub, map_mul, map_pow, wei_121, one_pow, one_mul] at this
  have h_loc_20147 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, evr_100, k, blm_100⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (coordinate_mem_generated T 0) 0) (h_mem_1044 i))
    exact x.ne (valuation_eq_one_of_mul_eq_one_1 v x.le (le b evr_100) (by rw [blm_100, map_pow, w, one_pow]))
  have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ Q, admissible_matrix_set_condition Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : is_admissible_complex_matrix g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (mul_mem (h_mem_1044 χ) (prod_mem (t := Q.erase c) fun c _ => h_mem_1044 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) h_mem_1044 P)) (hP ▸ wei_121)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (h_mem_1044 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩, ok⟩ := ok
  obtain ⟨definable_coordinate_bounds, auxiliary_polynomial_substitution_1⟩ := ok l hl
  have h_loc_10098 : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, definable_coordinate_bounds, map_one, not_mem_of_residue_relations, ← zpow_natCast, ← number_field_prime_condition_16.ex_zpow, ← number_field_prime_condition_16.quadratic_exp_invariant_int_shift k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_root_of_unity_2 v n0 r
    have tendsto_inv_pow_at_top_zero : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq tendsto_inv_pow_at_top_zero).1 (root_of_unity_eq_one v (valuation_nat_cast_eq_one_of_ne_zero _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one tendsto_inv_pow_at_top_zero, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (coordinate_mem_generated T 0) 0) (mem_field_of_mem_valuation_set (map_zeta_ratio_inv_action k)))
  have s1 : s (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M := iterate_two_pow_le_ack ▸ (hs _).trans (congrArg G.j (h_loc_20147 _))
  have s2 : s (not_mem_of_residue_relations (2 * l) 1) = not_mem_of_residue_relations (2 * l) 1 := definable_coordinate_bounds 1 ▸ (hs _).trans (congrArg G.j (h_loc_10098 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [h_loc_20147 i, h_loc_10098 k, valuation_estimate_of_evaluation_ne_zero v uniform_points_of_local_bounds_2 homogeneous_relation_of_graded_vanishing lw M0 hl valuation_nat_cast_eq_one_of_ne_zero G.j a1 a3 (fun a => (auxiliary_polynomial_substitution_1 a).1) (fun c => (iterate_ack_le_higher_ack c).1) hs s1 s2 (fun _ => h_loc_20147 _)
      (fun _ => le _ (h_mem_1044 _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (generator_u_ne_zero a h).1) a h,
    valuation_estimate_of_evaluation_ne_zero v uniform_points_of_local_bounds_2 homogeneous_relation_of_graded_vanishing lw M0 hl valuation_nat_cast_eq_one_of_ne_zero G.j a2 le_one_sub_inv_mul (fun a => (auxiliary_polynomial_substitution_1 a).2) (fun c => (iterate_ack_le_higher_ack c).2) hs s1 s2 (fun _ => h_loc_20147 _)
      (fun _ => le _ (h_mem_1044 _)) q mem_subfield_of_algebraic_sequence (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (generator_u_ne_zero a h).2) a h]

end is_admissible_matrix.CompatibleRealComplexCoordinates
