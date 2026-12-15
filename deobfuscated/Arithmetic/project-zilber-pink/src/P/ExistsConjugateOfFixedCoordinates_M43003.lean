import P.IsIntegralOfPrimeLocalTests_M50720
import P.PowerSeriesMapOfDerivations_M10892

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.H.polynomial_ideal_degree_condition
open SiegelGeometry.scalar_extension_condition_1 finite_scale_index.N PolynomialMethods.analytic_descent_1
open PolynomialMatrix_4 (E le_expansion exp_iterate_add exp_bound_mono ContainsSpecialLinear_1)
attribute [local irreducible] PolynomialMatrix_4.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def bounded_coordinate_condition (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ WeightedIrreducibilityBounds x ψ Y) ∧ (∀ b ∈ B, WeightedIrreducibilityBounds x b Y) ∧
    ∀ a, ∃ t, CompatibleLevelOperators x Ψ B N a t ∧ ∀ i, WeightedIrreducibilityBounds t (A * x i) Y
section
open Polynomial
theorem exists_conjugate_of_fixed_coordinates {x : Fin n → K} {φ : K} (h : WeightedIrreducibilityBounds x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, WeightedIrreducibilityBounds x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, local_congruence_of_intertwining, e⟩ := h
  have p0 := (local_congruence_of_intertwining.1.map (eval_int_mv_polynomial x)).ne_zero
  obtain ⟨s, s1, s2⟩ := polynomial_relation_of_integral local_congruence_of_intertwining x
  refine ⟨s, s1, fun r hr => ⟨P, local_congruence_of_intertwining, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (eval_int_mv_polynomial x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (eval_int_mv_polynomial x) = j.comp (eval_int_mv_polynomial x) from RingHom.ext
      (aeval_mem_of_integral_coeffs (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem exists_coordinates_of_zero_free_polydisc {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (fixed_subfield : F ≠ 0) (hX : ContainsSpecialLinear_1 X)
    (measure_element : n + 1 ≤ X) (hF : IntegralSpecialization_1.ZeroFreePolydisc F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, WeightedIrreducibilityBounds (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, WeightedIrreducibilityBounds x (x' i) (E 5 X)) ∧ WeightedIrreducibilityBounds x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ WeightedIrreducibilityBounds x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * eval_int_mv_polynomial x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, h_loc_2383, hc, hd, dX, hl, hQ, ev⟩ := IntegralSpecialization_1.finite_polynomial_system_estimate level_subgroup.analytic_composition_bound box_parametrization_principle.finite_polynomial_system_estimate fixed_subfield hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, IntegralSpecialization_1.ZeroFreePolydisc (Q.coeff k) (E 1 X) := fun k => IntegralSpecialization_1.closed_projective_embedding_mono (hQ k) (map_bilinear_expression hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := le_expansion 1 X
  have exists_square_decomposition_of_quartic := le_expansion 1 (E 1 X)
  have exi_119 := le_expansion 1 (E 1 (E 1 X))
  have count_le_succ_height_mul_pi : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [exp_iterate_add]; rfl
  have exists_affine_fourth_power_repr : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((le_expansion 1 _).trans (le_expansion 1 _)).trans count_le_succ_height_mul_pi
  have total_degree_X_and_coeff_le_one : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (map_bilinear_expression hX)).trans exists_square_decomposition_of_quartic
  have h_le_8746 : ν.natAbs ≤ E 1 (E 1 X) := le_trans (IntegralSpecialization_1.nat_abs_le_of_constant_bound (hl ▸ hQ _)) (map_bilinear_expression h1)
  have c1 := total_degree_X_and_coeff_le_one 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, WeightedIrreducibilityBounds x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact weighted_irreducibility_zero h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact weighted_irreducibility_at_coordinate h2 i
  have lc : eval_int_mv_polynomial (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (eval_int_mv_polynomial fun i => x i - c i * (x 0 / c 0))).roots,
      WeightedIrreducibilityBounds x' (c 0 ^ IntegralSpecialization_1.definable_coordinate_bounds (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => scale_dominates_trace_sum_mul _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have nat_matrix_cast := (card_roots' (Q.map (eval_int_mv_polynomial fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 h_loc_2383), lc] at ev
  generalize (Q.map (eval_int_mv_polynomial fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev nat_matrix_cast
  obtain ⟨M, leibniz_defect_le_1⟩ : ∃ M, M = c 0 ^ IntegralSpecialization_1.definable_coordinate_bounds (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := leibniz_defect_le_1 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero h_loc_2383 h_loc_2383))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [leibniz_defect_le_1, Int.natAbs_mul]; exact map_bilinear_expression h2
  have FreeGradedGenerators : M ≤ E 1 (E 1 (E 1 X)) := by rw [leibniz_defect_le_1, Int.natAbs_mul]; exact map_bilinear_expression h2
  have hM : (M : K) = c 0 ^ IntegralSpecialization_1.definable_coordinate_bounds (E 1 (E 1 X)) * (ν * ν) := by
    rw [leibniz_defect_le_1, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), WeightedIrreducibilityBounds T a (E 1 (E 1 (E 1 X))) → WeightedIrreducibilityBounds T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → WeightedIrreducibilityBounds T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.polynomial_expression_bound_map_of_monomials h3 b u v c d).mono count_le_succ_height_mul_pi
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have is_compatible_lie_extension : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 h_loc_2383)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, is_compatible_lie_extension, ⟨MX.trans exists_affine_fourth_power_repr, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le nat_matrix_cast))).trans
        (le_trans (map_bilinear_expression (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (weighted_irreducibility_at_coordinate h3 none) (weighted_irreducibility_zero h3) (c1.trans exi_119) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (weighted_irreducibility_at_coordinate h3 (some i)) (weighted_irreducibility_at_coordinate h3 none) FreeGradedGenerators
            ((Int.natAbs_neg _).trans_le ((total_degree_X_and_coeff_le_one _).trans exi_119)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (weighted_irreducibility_at_coordinate h3 _) (weighted_irreducibility_at_coordinate h3 _) (c1.trans exi_119) ((total_degree_X_and_coeff_le_one _).trans exi_119) (by rw [hx']; simp; rfl),
    ln M 0 (weighted_irreducibility_at_coordinate h3 0) (weighted_irreducibility_zero h3) FreeGradedGenerators (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact weighted_irreducibility_zero (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (fraction_field_image_of_independent hx).eval_ne_zero_iff_eventually fixed_subfield (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact map_bilinear_expression h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (inv_nat_cast_mem_of_dvd d is_compatible_lie_extension ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (inv_nat_cast_mem_of_dvd d is_compatible_lie_extension ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, eval_int_eq_aeval, ← ev]
    push_cast
    ring

end

theorem finite_family_weighted_bound {x : Fin n → K} {Φ : Finset K} (hX : ContainsSpecialLinear_1 X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → IntegralSpecialization_1.ZeroFreePolydisc F (E 1 (E 1 X)) → bounded_coordinate_condition x {eval_int_mv_polynomial x F} Y) (h_loc_22668 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ WeightedIrreducibilityBounds x φ X) : bounded_coordinate_condition x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => exists_conjugate_of_fixed_coordinates (hΦ φ h).2
  obtain ⟨F, fixed_subfield, constraint_indicator_product, hF'⟩ := galois_prime_set_estimate (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (map_bilinear_expression hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').fg_adjoin_and_is_transcendence_basis hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).mem_of_automorphic_norm_identity
  obtain ⟨Ψ, B, N, A₁, sub, is_compatible_lie_extension, ⟨exists_preimage_of_mem_degree_zero, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, hΨ, hB, H⟩ := H F fixed_subfield constraint_indicator_product
  have h_le_4436 : X ≤ Y := (((le_expansion 1 X).trans (le_expansion 1 _)).trans (le_expansion 1 _)).trans l
  have weierstrass_coordinate_data := h_loc_22668.trans h_le_4436
  have mF := sub (Finset.mem_singleton_self _)
  have h_loc_21736 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ WeightedIrreducibilityBounds x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono h_le_4436)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (eval_int_mv_polynomial x F / ·) _, WeightedIrreducibilityBounds x b (E 1 Y) := fun b h => WeightedIrreducibilityBounds.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => WeightedIrreducibilityBounds x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (h_loc_21736 ψ h).imp_right WeightedIrreducibilityBounds.mem_of_automorphic_norm_identity
  have h2 := fun b h => (h2' b h).mem_of_automorphic_norm_identity
  refine ⟨_, _, N, A₁, Finset.subset_union_right, is_compatible_lie_extension, ⟨exists_preimage_of_mem_degree_zero, map_zeta_ratio_inv_action.trans (le_expansion 1 Y), determinant_product_equations_of_fintype.trans (le_expansion 1 Y),
    (Finset.card_union_le _ _).trans (map_bilinear_expression (hX.mono h_le_4436))⟩, h_loc_21736, h2', fun a => (H a).imp fun t exists_ring_maps_with_nilpotent_images => ⟨?_, fun i => (exists_ring_maps_with_nilpotent_images.2 i).up 1⟩⟩
  replace exists_ring_maps_with_nilpotent_images := exists_ring_maps_with_nilpotent_images.1
  have sp : WeightFiltrationSplitting x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (eval_int_mv_polynomial x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, combine_algebra_blocks, e⟩ := exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ combine_algebra_blocks, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (exists_ring_maps_with_nilpotent_images.mem i), exists_ring_maps_with_nilpotent_images.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := exists_ring_maps_with_nilpotent_images.ord L j 𝒪 z A (c.mono is_compatible_lie_extension dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ mem_valuation_subring_of_over x, j b ∈ O := fun O o b hb => mem_valuation_intersection_iff.1 hb (O.comap j) (exists_ring_maps_with_nilpotent_images.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.map_zeta_ratio_inv_action O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.exists_symplectic_action_with_shift O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o map_zeta_ratio_inv_action g compatible_lift_of_unit_eval fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mul_lt_one_of_le_of_lt_3 (valuation_aeval_le_pow (az O o b (h2 b hb))) (compatible_lift_of_unit_eval _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, map_zeta_ratio_inv_action, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (eval_int_mv_polynomial x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_aeval_le_pow (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem bounded_polynomial_evaluation_1 (hX : ContainsSpecialLinear_1 X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (fixed_subfield : F ≠ 0) (hF : IntegralSpecialization_1.ZeroFreePolydisc F X) : bounded_coordinate_condition x {eval_int_mv_polynomial x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 fixed_subfield
  have s : WeightedIrreducibilityBounds x (eval_int_mv_polynomial x (.C c)) (E 1 X) := (mem_ideal_span_iff_polynomial_lift hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (IntegralSpecialization_1.nat_abs_le_of_constant_bound hF) (map_bilinear_expression hX), map_bilinear_expression hX,
    (Finset.card_singleton _).trans_le (map_bilinear_expression hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.mem_subfield_of_algebraic_sequence ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact exists_monic_of_mem_valuation_subrings (k.exists_symplectic_action_with_shift O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem bounded_coordinates_transfer (hX : ContainsSpecialLinear_1 X) (measure_element : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ WeightedIrreducibilityBounds x φ (E 1 (E 5 X))) → bounded_coordinate_condition x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (fixed_subfield : F ≠ 0) (hF : IntegralSpecialization_1.ZeroFreePolydisc F X) : bounded_coordinate_condition x {eval_int_mv_polynomial x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, is_compatible_lie_extension, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩, h_le_2793, a2, a3, hP', hA, hS, d0, d2, e⟩ := exists_coordinates_of_zero_free_polydisc hx fixed_subfield hX measure_element hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right WeightedIrreducibilityBounds.mem_of_automorphic_norm_identity
  have analytic_at_of_local_condition := le_expansion 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (le_expansion 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := le_expansion 1 Y
  have exists_square_decomposition_of_quartic := le_expansion 1 (E 1 Y)
  have exi_119 := le_expansion 1 (E 1 (E 1 Y))
  have exists_affine_fourth_power_repr := le_expansion 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, WeightedIrreducibilityBounds x' b Y → WeightedIrreducibilityBounds x b (E 1 Y) := fun b h => h.trdeg_of_independent_coordinate_polynomials hY (by rw [Fintype.card_fin]; omega) fun i => (h_le_2793 i).mono ZY
  have ist_101 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := ex_cons y x'
    obtain ⟨b, c⟩ := (h (· ∈ divisor_section_space_1 T)).1 (coordinate_mem_generated T)
    exact (algebraic_independent_of_section_generators hx (hA (divisor_section_space_1 T) c b (by simpa using rat_cast_mem T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, h_loc_457, ⟨exists_preimage_of_mem_degree_zero, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) ist_101
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (map_bilinear_expression h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.fg_adjoin_and_is_transcendence_basis h5 (hP' q m').2⟩
  have transfer_definable_iff_from_distinguished_model : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, h_loc_18236, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (eval_int_mv_polynomial x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (eval_int_mv_polynomial x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have coordinate_linear_map_2 := mul_pos is_compatible_lie_extension h_loc_457
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd is_compatible_lie_extension d0).trans (by omega)
  have u0 := mul_pos (pow_pos exists_preimage_of_mem_degree_zero (IntegralSpecialization_1.definable_coordinate_bounds Y)) exists_preimage_of_mem_degree_zero
  have u1 : A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Y * A₁ ≤ E 1 Y := map_bilinear_expression hY
  have mem_subfield_of_algebraic_sequence := u1.trans (exists_square_decomposition_of_quartic.trans exi_119)
  have triple_sub_one_mul_eq_zero : N * N' ≤ E 1 Y := map_bilinear_expression hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := map_bilinear_expression hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Y * A₁) ^ IntegralSpecialization_1.definable_coordinate_bounds (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, coordinate_linear_map_2,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 is_compatible_lie_extension), by omega, map_bilinear_expression h3, by omega⟩, (cs _).2 ⟨⟨(fraction_field_image_of_independent hx).eval_ne_zero_iff_eventually fixed_subfield,
      (mem_ideal_span_iff_polynomial_lift hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).polynomial_expression_bound_map_of_monomials (hY.E 1) (a2.mono (by omega)) 1 (-1) (map_bilinear_expression hY) (map_bilinear_expression hY)).mono exists_affine_fourth_power_repr,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, exists_ring_maps_with_nilpotent_images, cont_diff_at_smul_fderiv_apply⟩ := H a
  obtain ⟨p, mp, homogeneous_relation_matrix⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := ex_cons p t
  have sz : ∀ i, WeightedIrreducibilityBounds T (((A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Y * A₁) ^ IntegralSpecialization_1.definable_coordinate_bounds (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace cont_diff_at_smul_fderiv_apply := fun i => (cont_diff_at_smul_fderiv_apply i).exists_polynomial_lift_with_support (T' := T) Fin.succ (congrFun T1)
    have q := scale_dominates_trace_sum_mul _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) exists_preimage_of_mem_degree_zero determinant_product_equations_of_fintype cont_diff_at_smul_fderiv_apply ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine scale_dominates_trace_sum_mul _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 mem_subfield_of_algebraic_sequence (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((polynomial_bound_by_sixth_power i).mono (by omega))
    · convert ((hT (WeightedIrreducibilityBounds T · (E 1 Y))).1 (weighted_irreducibility_at_coordinate (hY.E 1))).1.polynomial_expression_bound_map_of_monomials (hY.E 1) q (A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Y * A₁ : ℕ) A₁ u1 (determinant_product_equations_of_fintype.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((cont_diff_at_smul_fderiv_apply i).up 1).polynomial_expression_bound_map_of_monomials (hY.E 1) q (A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ exists_preimage_of_mem_degree_zero).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (exists_ring_maps_with_nilpotent_images.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := exists_ring_maps_with_nilpotent_images.int O o' (inv_nat_cast_mem_of_dvd h coordinate_linear_map_2 (dvd_mul_left _ _))
    exact hA O.toSubring this ((witt_coordinate_lift_of_subset_adjoin (S := O.toSubring) (mem_valuation_intersection_iff.1 (hP p mp).2 O this)).1 o)
      (inv_nat_cast_mem_of_dvd (A := O) h coordinate_linear_map_2 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have map_ring_bifiltration_exp_mul_exp : ∀ q ∈ P, ι (j q) = j q := fun q m => (transfer_definable_iff_from_distinguished_model q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (witt_coordinate_lift_of_subset_adjoin (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have lie_bracket_matrix_intertwine := hA (((ι : L →+* L).comp j).eqLocus j) f2 (map_ring_bifiltration_exp_mul_exp y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_mem_of_integral_coeffs _ lie_bracket_matrix_intertwine F, map_ring_bifiltration_exp_mul_exp, f1⟩, lie_bracket_matrix_intertwine⟩
  have M := exists_ring_maps_with_nilpotent_images.ord L j 𝒪 z A (c.mono coordinate_linear_map_2 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_mem_1687 : ∀ q ∈ P, Mat_100 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o) (homogeneous_relation_matrix q m))
    obtain e | d := transfer_definable_iff_from_distinguished_model q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.map_zeta_ratio_inv_action O o)
      (c.triple_sub_one_mul_eq_zero q (s1 q m) p (s1 p mp) (s2 _ d) (homogeneous_relation_matrix q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => Mat_100 j 𝒪 z (a ψ) ψ).2 ⟨c.mem_subfield_of_algebraic_sequence _ s0 (S.map a).sum fun O o => ?_, h_mem_1687, M⟩
  have h := inv_nat_cast_mem_of_dvd (c.exists_symplectic_action_with_shift O o) coordinate_linear_map_2 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, exists_monic_of_mem_valuation_subrings h is_compatible_lie_extension d1, exists_monic_of_mem_valuation_subrings h is_compatible_lie_extension d2, one_pow, one_mul] at this
  exact this.trans (rational_adjoint_span_prod S (fun q m => h_mem_1687 q (hS q m)) O o)

theorem bounded_coordinates_of_weighted_bounds (n : ℕ) : ∀ (X : ℕ), ContainsSpecialLinear_1 X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ WeightedIrreducibilityBounds x φ X) → bounded_coordinate_condition x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [exp_iterate_add] using finite_family_weighted_bound hX le_rfl (bounded_polynomial_evaluation_1 ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have exists_square_decomposition_of_quartic := l.trans ((le_expansion 1 X).trans (le_expansion 1 _))
    have := finite_family_weighted_bound hX (by simp only [exp_iterate_add]; exact exp_bound_mono (by omega) X) (bounded_coordinates_transfer h2 exists_square_decomposition_of_quartic (le_expansion _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le exists_square_decomposition_of_quartic).trans ((le_expansion 5 _).trans (le_expansion 1 _)))) i) c h
    simp only [exp_iterate_add] at this
    convert this using 2
    omega

theorem _root_.PolynomialMethods.analytic_descent_1.mono : PolynomialMethods.analytic_descent_1.bounded_finset_enlargement_of_alg_indep := by
  intro n K _ _ _ x Φ X Y hX measure_element l hx h_loc_22668 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, is_compatible_lie_extension, ⟨exists_preimage_of_mem_degree_zero, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩, hΨ, hB, H⟩ := bounded_coordinates_of_weighted_bounds n X hX measure_element x Φ hx h_loc_22668 hΦ
  have int_109 := ContainsSpecialLinear_1.E hX (13 * n + 4)
  have h_le_8611 := measure_element.trans (le_expansion (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [exp_iterate_add]; exact exp_bound_mono (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have exists_square_decomposition_of_quartic := (le_expansion 1 _).trans l
  have l1 := (le_expansion 1 _).trans exists_square_decomposition_of_quartic
  have analytic_at_of_local_condition := (le_expansion 1 _).trans l1
  obtain ⟨M, leibniz_defect_le_1⟩ : ∃ M, M = A₁ ^ IntegralSpecialization_1.definable_coordinate_bounds Z := ⟨_, rfl⟩
  have finite_pair_index_1 : 0 < N * M := leibniz_defect_le_1 ▸ mul_pos is_compatible_lie_extension (pow_pos exists_preimage_of_mem_degree_zero _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, finite_pair_index_1, Nat.factorial_pos _, leibniz_defect_le_1 ▸ le_trans (map_bilinear_expression int_109) l1, le_trans (map_bilinear_expression ((int_109.E 1).E 1)) l,
    unit_equation_ratio_height_le.trans analytic_at_of_local_condition, fun ψ m => (hΨ ψ m).imp_right (·.mono analytic_at_of_local_condition), fun a => (H a).imp fun t ⟨exists_ring_maps_with_nilpotent_images, cont_diff_at_smul_fderiv_apply⟩ => ?_⟩
  have matrix_relation_of_mem : ∀ b ∈ mem_valuation_subring_of_over x, b ∈ divisor_section_space_1 t := fun b h => mem_iff_forall_valuation_subrings.2 fun O o r => mem_valuation_intersection_iff.1 h O (exists_ring_maps_with_nilpotent_images.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, WeightedIrreducibilityBounds t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, leibniz_defect_le_1, Nat.cast_pow]
    exact ((weighted_irreducibility_of_special_linear int_109 map_zeta_ratio_inv_action).up 1).mul (int_109.E 1) (scale_dominates_trace_sum_mul _ _ K t x b Z A₁ int_109 ((Fintype.card_fin n).trans_le h_le_8611) exists_preimage_of_mem_degree_zero determinant_product_equations_of_fintype cont_diff_at_smul_fderiv_apply
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).mem_of_automorphic_norm_identity
  have h_loc_1964 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨algebraic_independent_of_section_generators hx fun i => matrix_relation_of_mem _ (generator_mem_1 x i), exists_ring_maps_with_nilpotent_images.mem, h_loc_1964, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono exists_square_decomposition_of_quartic⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := exists_conjugate_of_fixed_coordinates (sz ψ (Finset.mem_union_left _ m))
    have := eve_101 (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => fixed_of_pow_fixed_near_one (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 finite_pair_index_1.ne') this
  refine ⟨fun ι h => ⟨he ι h, (exists_ring_maps_with_nilpotent_images.weighted_monomial_mem L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT inverse_matrix_relations hf hq q0 bracket_quadratic_form_le hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact exists_ring_maps_with_nilpotent_images.ord L j _ _ A ((complex_of_rooted_direction_system valuation_small_coordinate_estimate exists_uniformizer_pow_mul_unit_1 hT (Nat.factorial_pos _) inverse_matrix_relations h_loc_1964 he hf hq q0 bracket_quadratic_form_le hN ha).mono finite_pair_index_1 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end finite_scale_index.H.polynomial_ideal_degree_condition
