import P.ValuationNeighborhoodCondition_M17130
import P.PowerBasisDifferentBound_M94213
import P.IsUnitOfSpecializedBlockMatrix_M88099
import P.FgAdjoinAndIsTranscendenceBasis_M10022
import P.ExistsIntegralAdjointSeparator_M20730
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.ArithmeticMatrixTheory SiegelGeometry.scalar_extension_condition_1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : IntegralLieBracketBasis g → L}

theorem valuation_bound_theta_conjugation (l : ℕ) (hl : Odd l) (S : DerivationEmbeddingInvariance (2 * l) ζ u) (H : vanishes_on_lifts (2 * l) u) (valuation_nat_cast_eq_one_of_ne_zero : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : satisfies_hypersurface_equations l ζ)
    (G : Num_100 v l u) {A : upper_half_plane_relation g ℤ} (hA : congruent_at_prime 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : IntegralLieBracketBasis g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using valuation_nat_cast_eq_one_of_ne_zero 2 two_ne_zero
  have analytic_at_of_local_condition : l ≠ 0 := hl.pos.ne'
  have c := theta_congruence_of_odd_level v l hl S H h2 (valuation_nat_cast_eq_one_of_ne_zero l analytic_at_of_local_condition) P G (scaled_corrections_mem_valuation_subring.congruent_at_prime_refl 32 1) hA (valuation_root_of_unity_2 v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have eventually_distance_bound_of_rationality : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => eventually_distance_bound_of_rationality.mul_dvd (hA i j) (scaled_corrections_mem_valuation_subring.congruent_at_prime_symm c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * map_aeval_eq_zero_of_ker_le (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, theta_pair_lattice_translation S, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := curve_function_field_subspace_bound v S H (Int.natCast_ne_zero.2 analytic_at_of_local_condition) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, theta_periodic S (b := 32 * l * map_aeval_eq_zero_of_ker_le (of B *ᵥ a) a)
    (2 * map_aeval_eq_zero_of_ker_le (of B *ᵥ a) m + 2 * map_aeval_eq_zero_of_ker_le (of B *ᵥ m) a + 4 * l * map_aeval_eq_zero_of_ker_le (of B *ᵥ m) m) (by
      simp only [map_aeval_eq_zero_of_ker_le, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, root_of_unity_eq_one v (valuation_nat_cast_eq_one_of_ne_zero (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', theta_phase_pow_eq_one S, one_pow, one_mul]) x, one_mul]

theorem valuation_eq_one_of_mul_eq_one_1 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem valuation_estimate_of_evaluation_ne_zero (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (sys : valuative_matrix_condition_2) {M l : ℕ} (lv : Ari_100 g M) (hl : Odd l) (valuation_nat_cast_eq_one_of_ne_zero : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (h0 : number_field_evaluation_estimate M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = not_mem_of_residue_relations (2 * l) k)
    (hu : ∀ a, j (u a) = bounded_doubled_coordinates l c₀ τ a) {x : FiniteRelationWitnesses g M → L} (hx : ∀ c, j (x c) = tangent_minor_cross_identity M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (FiniteRelationWitnesses g M)} (q : finite_witness_condition T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : IntegralLieBracketBasis g) : σ (u a) = u a := by
  have analytic_at_of_local_condition := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 analytic_at_of_local_condition.ne'
  have valuation_intertwining_error_le : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := uniform_points_of_local_bounds_2 g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have is_compatible_lie_extension : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ is_compatible_lie_extension (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine valuation_bound_theta_conjugation (ζ := ζ) v l hl (even_theta_relations_of_injective_map j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) valuation_nat_cast_eq_one_of_ne_zero (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (scaled_corrections_mem_valuation_subring.congruent_of_dvd (mul_dvd_mul_left 2 lv.1)
      (scaled_corrections_mem_valuation_subring.congruent_at_prime_trans (scaled_corrections_mem_valuation_subring.congruent_at_prime_symm (mk.cyclotomic_exponents_compatible _ _ is_compatible_lie_extension (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, bounded_doubled_coordinates, div_eq_inv_mul] using rational_witness_smul S.1 (number_field_evaluation_estimate M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := number_field_prime_condition_16.exists_int_of_ex_eq_one ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, bounded_doubled_coordinates, tangent_minor_cross_identity, theta_coefficient_1, number_field_evaluation_estimate]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← number_field_prime_condition_16.ex_zpow]
    exact (congrArg ex (by push_cast; field_simp)).trans (number_field_prime_condition_16.quadratic_exp_invariant_int_shift k)
end

theorem polynomial_condition_of_valuation_extension_1 (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (sys : valuative_matrix_condition_2) (finite_family_of_valuation_bound : bounded_intermediate_field_generators) (aut : F.zilber_pink_height_bound_13) : subfield_valuation_hypothesis := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O def_101 ist_100 matrix_criterion_of_valuation_reduction ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, finite_family_of_valuation_bound⟩ := finite_family_of_valuation_bound g M m n lv.1 M0
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := finite_family_of_valuation_bound L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (matrix_submodule T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[matrix_submodule T] L, ∃ σ : L ≃ₐ[matrix_submodule T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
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
  have com_109 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have generator_u_ne_zero : ∀ a, G.U a ∈ divisor_section_space_1 T ∧ G.U' a ∈ divisor_section_space_1 T := fun a =>
    ⟨exists_monic_division_degree_bound _ _ com_109 (by push_cast; exact (determinant_product_equations_of_fintype a).1), exists_monic_division_degree_bound _ _ com_109 (by push_cast; exact (determinant_product_equations_of_fintype a).2)⟩
  have w : v (T 0 * eval_int_mv_polynomial T J) = 1 := (wed_100 _).trans ((congrArg _ (fx _ _ (mul_mem (affine_combination_mem_target 0) (aeval_mem_of_integral_coeffs (matrix_submodule T) affine_combination_mem_target J)))).trans matrix_criterion_of_valuation_reduction)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ divisor_section_space_1 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (minpoly_eq_of_monic_irreducible σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← wed_100]; exact e)
  have h_loc_20147 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, evr_100, k, blm_100⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (h_mem_1044 i)
    exact x.ne (valuation_eq_one_of_mul_eq_one_1 v x.le (le b evr_100) (by rw [blm_100, map_pow, w, one_pow]))
  have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ Q, finite_witness_condition Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : FiniteRelationWitnesses g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (mul_mem (h_mem_1044 χ) (prod_mem (t := Q.erase c) fun c _ => h_mem_1044 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) h_mem_1044 P))
        (hP ▸ valuation_eq_one_of_mul_eq_one_1 v (le _ (coordinate_mem_generated T 0)) (le _ (aeval_mem_of_integral_coeffs (divisor_section_space_1 T) (coordinate_mem_generated T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact valuation_eq_one_of_mul_eq_one_1 v (le _ (h_mem_1044 _)) (le _ (h_mem_1044 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact h_loc_20147 i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, not_mem_of_residue_relations, ← zpow_natCast, ← number_field_prime_condition_16.ex_zpow, ← number_field_prime_condition_16.quadratic_exp_invariant_int_shift k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_root_of_unity_2 v n0 r
    have tendsto_inv_pow_at_top_zero : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq tendsto_inv_pow_at_top_zero).1 (root_of_unity_eq_one v (valuation_nat_cast_eq_one_of_ne_zero _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one tendsto_inv_pow_at_top_zero, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mem_field_of_mem_valuation_set (map_zeta_ratio_inv_action k))
  · exact valuation_estimate_of_evaluation_ne_zero v uniform_points_of_local_bounds_2 sys lv hl valuation_nat_cast_eq_one_of_ne_zero G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (iterate_ack_le_higher_ack c).1) iterate_two_pow_le_ack hs (h_loc_20147 _) (fun _ => h_loc_20147 _)
      (fun a => le _ (generator_u_ne_zero a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (generator_u_ne_zero a).1) a
  · exact valuation_estimate_of_evaluation_ne_zero v uniform_points_of_local_bounds_2 sys lv hl valuation_nat_cast_eq_one_of_ne_zero G.j a2 le_one_sub_inv_mul ok.root (fun a => (ok.sys a).2) (fun c => (iterate_ack_le_higher_ack c).2) iterate_two_pow_le_ack hs (h_loc_20147 _) (fun _ => h_loc_20147 _)
      (fun a => le _ (generator_u_ne_zero a).2) q mem_subfield_of_algebraic_sequence (fun a => lt _ (.inr ⟨a, rfl⟩) (generator_u_ne_zero a).2) a

end SiegelGeometry.CompatibleRealComplexCoordinates
