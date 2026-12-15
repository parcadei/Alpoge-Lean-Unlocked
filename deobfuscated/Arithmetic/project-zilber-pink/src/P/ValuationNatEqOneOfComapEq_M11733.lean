import P.PadicComplexValuation_M73946
import P.StableFieldBound_M39573

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9
section
open MvPolynomial finite_scale_index.H.PolynomialValuations finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation SiegelGeometry.scalar_extension_condition_1
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : iterated_ratio_closure C ζ m l Y} {I : PairedCoordinateIndices C m'} {p : complex_coordinate_condition D.n ℝ} {Ψ h_loc_7115 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem RationalBoxApproximation.homogeneous_relation_matrix (S : RationalBoxApproximation Λ I.c₀ p Ψ t N e M ν a i J T u V) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (inertia_action_of_finite_order : valuative_polynomial_condition) (pu : arithmetic_valuation_condition_7) (valuation_small_coordinate_estimate : finite_scale_index.N.valuation_extension_condition_16)
    {x} {k : Equ_100} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : EtaleSolution I ζ x fun i => y i)
    (operator_relations_of_anticommutation : ArithmeticMatrix.PairedAnticommutationRelations C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (self_adjoint_lie_projection_option : ∀ i, (y i : ℂ) ∈ O)
    (sum_109 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (h_loc_16222 : O.valuation π < 1)
    (homogeneous_relation_matrix : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (mem_zero_locus_iff : O.valuation (y I.z) = O.valuation π ^ j) (euler_derivation_extension : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (mem_subfield_of_algebraic_sequence : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (triple_sub_one_mul_eq_zero : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_int_mv_polynomial T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : PlaneCurveParametrizationData Λ F) (ev : mem_valuation_subring_of_over ξ →+* ℂ) (gt : G.witt_lift_compatibility_1 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ mem_valuation_subring_of_over ξ)
    (φ : mem_valuation_subring_of_over T →+* F) (g : Λ.G) (pair_eq_code_of_equality : ∀ x, φ x ∈ mem_valuation_subring_of_over ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (map_ring_bifiltration_exp_mul_exp : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (lie_bracket_matrix_intertwine : ∀ x, val φ (ν * V x) = ν * Λ.exists_ring_maps_with_nilpotent_images g (G.U false) x) : ∃ s : Finset (mem_valuation_subring_of_over ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.exists_ring_maps_with_nilpotent_images g (G.U false) a) → FilteredCoefficientConditions Λ (pow_100 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have hlo_163 := is_unit_of_common_dvd (dvd_mul_right _ _) triple_sub_one_mul_eq_zero
  have h_loc_2383 := nz (is_unit_of_common_dvd (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have eventually_eq_of_equal_invariants : j ≠ 0 := by rintro rfl; exact euler_derivation_extension (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : mem_valuation_subring_of_over T →+* ℂ, ∀ b ∈ mem_valuation_subring_of_over T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ pair_eq_code_of_equality), fun b h => by
    rw [val_of_cross_mul _ h, val_of_cross_mul φ h, val_of_cross_mul ev (pair_eq_code_of_equality _)]; rfl⟩
  have map_mem_valuation_subring_of_mem : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : mem_valuation_subring_of_over T, q b ∈ O := fun O h b => by
    rw [← val_eq_hom, hq _ b.2, val_eq_hom]
    exact mem_valuation_intersection_iff.1 (valuation_subring_mem_map ev (generator_mem_1 ξ) (pair_eq_code_of_equality b) (pair_eq_code_of_equality b)) O fun i => hy i ▸ h i
  have skew_adjoint_of_hermitian_contraction : ∀ b : mem_valuation_subring_of_over T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap ℚ ℂ)).2 fun O h => map_mem_valuation_subring_of_mem O (fun i =>
    (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have bracket_quadratic_form_le : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (generator_mem_1 T _), ← hy, ← f1, val_of_cross_mul φ (generator_mem_1 T _), valuation_bound_of_curve_expansion ev (pair_eq_code_of_equality _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← bracket_quadratic_form_le, h, zero_pow S.e0.ne'])
  have eva_104 : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.scaled_image_mem_valuation h), map_ring_bifiltration_exp_mul_exp ψ h, residue_congr_mul ev (natCast_mem _ _) (generator_mem_1 ξ _), val_nat_cast, hy]
  have h_loc_20627 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [residue_congr_mul ev (natCast_mem _ _) (mU z), val_nat_cast, gt]
  have definable_exists_finite_coefficient_data : ∀ z, val q (ν * V z) = ν * Λ.exists_ring_maps_with_nilpotent_images g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.relation_coefficients z).2, lie_bracket_matrix_intertwine]; exact h_loc_20627 _
  obtain ⟨W, hW⟩ := prime_quotient_substitution_relations (mem_valuation_subring_of_over T).subtype Subtype.val_injective q O (map_mem_valuation_subring_of_mem O self_adjoint_lie_projection_option)
  have lt : ∀ b ∈ mem_valuation_subring_of_over T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => val_of_cross_mul q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (val_nat_cast q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨map_mem_valuation_subring_of_mem O self_adjoint_lie_projection_option b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, bracket_quadratic_form_le, mem_zero_locus_iff]; exact pow_lt_one₀ zero_le' h_loc_16222 eventually_eq_of_equal_invariants)) triple_sub_one_mul_eq_zero fun ψ h => ⟨(sum_109 ψ h).1, by
        rw [eva_104 ψ h, map_mul, hlo_163, one_mul, (sum_109 ψ h).2, ← bracket_quadratic_form_le, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.exists_unique_controlled_labelling (y := y) (z := z) pu (fun r => (hW ⟨_, generator_mem_1 T r⟩).1)
    (S.derivation_of_leibniz_1 valuation_small_coordinate_estimate (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un mem_subfield_of_algebraic_sequence) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[matrix_submodule (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.automorphism_fixes_generators ι (S.fixed_of_lift_fixed ι (alg_equiv_fix_generator ι)) (val q · = 0) (fun b c d f h => by rw [residue_congr_mul q c f, h, zero_mul])
      (fun ψ b => (val_sub_1 q (alg_equiv_mem_valuation_subring_of_mem S.e0 ι _ (S.scaled_image_mem_valuation b)) (S.scaled_image_mem_valuation b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [residue_congr_mul q (natCast_mem _ _) (S.scaled_image_mem_valuation b), val_nat_cast, eva_104 ψ b]
        exact mul_ne_zero (nz hlo_163) (mul_ne_zero (nz hlo_163) (O.valuation.ne_zero_iff.1
          ((sum_109 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have scaled_pair_sum : ∀ (ι : L ≃ₐ[matrix_submodule (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.exists_ring_maps_with_nilpotent_images γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.exists_ring_maps_with_nilpotent_images (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => observable_fiber_injective Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ h_loc_2383 ((definable_exists_finite_coefficient_data (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := inertia_action_of_finite_order k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow eventually_eq_of_equal_invariants] at mem_zero_locus_iff; exact z0 (O.valuation.zero_iff.1 mem_zero_locus_iff)) h_loc_16222 homogeneous_relation_matrix mem_zero_locus_iff euler_derivation_extension mem_subfield_of_algebraic_sequence bracket_quadratic_form_le
  obtain ⟨ι₀, h₀⟩ := exists_alg_equiv_of_fixed_values S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (germ_submodule_of_spanning r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.arithmeticAction_1 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.scaled_image_mem_valuation b)).symm.trans (by
    rw [eva_104 ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have h_loc_10038 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := uniform_points_of_local_bounds_2 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 h_loc_10038 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.exists_independent_descent σ _ _ w h_loc_10038 mk
  have e₀ := scaled_pair_sum ι₀ γ₀ h a₀ fun z => (h₀ _ (S.relation_coefficients z).2).symm.trans (by
    rw [definable_exists_finite_coefficient_data, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (alg_equiv_mem_valuation_subring_of_mem S.e0 ι₀ b c) c)).2 (by
    rw [val_sub_1 q (alg_equiv_mem_valuation_subring_of_mem S.e0 ι₀ b c) c, ← h₀ b c, val_of_cross_mul q c]; exact s1 _ (skew_adjoint_of_hermitian_contraction _) (map_mem_valuation_subring_of_mem O self_adjoint_lie_projection_option _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, FilteredCoefficientConditions Λ (pow_100 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have mul_idempotent_both := fun ι => mem_valuation_subring_of_pow_mem_1 (T := T) S.e0 (S.exi_112 ι ▸ one_mem _)
    have one := ((valuation_bound_of_curve_expansion q (mul_idempotent_both z.1) _).symm.trans (congrArg _ (S.exi_112 z.1))).trans (val_100 q)
    obtain ⟨c, hc⟩ := mul_vec_eq_zero_of_det_ne_zero (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← residue_congr_mul q (mul_idempotent_both ι₀) (generator_mem_1 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (generator_mem_1 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (mul_idempotent_both _) _) (pow_mem (mul_idempotent_both _) _))).2 (by
      rw [val_sub_1 q (pow_mem (mul_idempotent_both _) _) (pow_mem (mul_idempotent_both _) _), valuation_bound_of_curve_expansion q (mul_idempotent_both _), valuation_bound_of_curve_expansion q (mul_idempotent_both _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (commute_power_basis_expressions (operator_relations_of_anticommutation σ w mk l lp.pos)).pow_left c⟩
  have := (is_transcendence_basis_up S.e0 S.bas).isAlgebraic_field
  have := finite_scale_index.N.exists_galois_extension_of_solution (K := matrix_submodule (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨galois_action_on_tuples_locally_constant (K := matrix_submodule (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.exists_ring_maps_with_nilpotent_images γ V z) ∧ ¬ FilteredCoefficientConditions Λ (pow_100 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[matrix_submodule (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.exists_ring_maps_with_nilpotent_images γ V z) ∧ ¬ FilteredCoefficientConditions Λ (pow_100 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : mem_valuation_subring_of_over T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => finite_scale_index.N.eventually_eq_of_finite b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, pair_eq_code_of_equality b⟩, fun τ γ b c d => by_contra fun reduction_of_canonical_height_hypotheses => ?_⟩
  obtain ⟨ι, hι⟩ := exists_alg_equiv_of_fixed_values S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ mem_valuation_subring_of_over T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.arithmeticAction_1 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (alg_equiv_mem_valuation_subring_of_mem S.e0 ι _ (S.scaled_image_mem_valuation h)), hq _ (S.scaled_image_mem_valuation h), hι _ (S.scaled_image_mem_valuation h), map_ring_bifiltration_exp_mul_exp ψ h, map_mul, map_natCast, b])
  have e' := scaled_pair_sum ι γ' γ a' fun z => by
    rw [hq _ (alg_equiv_mem_valuation_subring_of_mem S.e0 ι _ (S.relation_coefficients z).2), hι _ (S.relation_coefficients z).2, lie_bracket_matrix_intertwine, map_mul, map_natCast, iterated_ratio_closure.exists_ring_maps_with_nilpotent_images, d]; exact h_loc_20627 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ reduction_of_canonical_height_hypotheses⟩)
  have prime_ideal_matrix_lift := alg_equiv_mem_valuation_subring_of_mem S.e0 ι _ z.2
  refine f ((lt _ (sub_mem prime_ideal_matrix_lift z.2)).2 ?_)
  rw [hq _ (sub_mem prime_ideal_matrix_lift z.2), val_sub_1 φ prime_ideal_matrix_lift z.2, hι _ z.2, val_eq_hom]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.ValuedFieldIntegration finite_scale_index.H.PolynomialValuations finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)

theorem valuation_nat_eq_one_of_comap_eq {k : Equ_100} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff] at this
  simpa using this

open Classical in
theorem _root_.ArithmeticMatrix.R.stable_field_bound (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (hm : valuation_approximation_condition_2) (free : continuous_measure_condition) (inertia_action_of_finite_order : valuative_polynomial_condition) (pu : arithmetic_valuation_condition_7) (valuation_small_coordinate_estimate : finite_scale_index.N.valuation_extension_condition_16) : ArithmeticMatrix.R.tagged_matrix_uniform_bound := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp is_compatible_lie_extension e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_loc_7115
  intro hb
  have h0 : Ψ ⊆ h_loc_7115 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ mem_valuation_subring_of_over t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := exists_common_annihilating_polynomial (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, h_arg_13275⟩ := IsNoetherian.noetherian (RingHom.ker (eval_int_mv_polynomial (Subtype.val : h_loc_7115 → K)))
  choose sz log_height_le_of_size_bound using exists_zero_free_polydisc_1 (τ := h_loc_7115)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, fr⟩ := free D C ζ hz m₀
  have x1 := (IntegralSpecialization_1.Int_100.const e).mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  have deformed_anticommutator := x1.mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  have mixed_anticommutator_eq_scaled_delta := (deformed_anticommutator.add IntegralSpecialization_1.Int_100.analytic_at_matrix_of).add (IntegralSpecialization_1.Int_100.const (c1 + N * M + 1))
  have map_zeta_ratio_inv_action := ((integral_lie_realization_map (integral_lie_realization_map mixed_anticommutator_eq_scaled_delta)).add (IntegralSpecialization_1.Int_100.const 1)).add (mem_of_pow_mem_3 2 ((mem_of_pow_mem_3 (Fintype.card (Fin (C.r 3)))
    ((IntegralSpecialization_1.Int_100.const (n ^ n)).mul mixed_anticommutator_eq_scaled_delta)).mul mixed_anticommutator_eq_scaled_delta))
  have cubic_parameter_bound := (IntegralSpecialization_1.Int_100.const m₀).mul IntegralSpecialization_1.Int_100.analytic_at_matrix_of
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := (((IntegralSpecialization_1.Int_100.const (N * M)).add (mem_of_pow_mem_3 curve_point_vanishing_of_fiber_hypotheses IntegralSpecialization_1.Int_100.analytic_at_matrix_of)).add (x1.add (deformed_anticommutator.mul deformed_anticommutator))).add
    ((cubic_parameter_bound.mul cubic_parameter_bound).mul (((map_zeta_ratio_inv_action.mul map_zeta_ratio_inv_action).mul (map_zeta_ratio_inv_action.mul map_zeta_ratio_inv_action)).add ((map_zeta_ratio_inv_action.add (IntegralSpecialization_1.Int_100.const 1)).mul map_zeta_ratio_inv_action)))
  refine ⟨integer_ring_criterion_of_saturation + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc coordinate_field_const z0 r1 r2 add_le_mul_add_div hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl DedekindArithmetic_10 => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, blo_104, mon, tr⟩ := exists_chart_for_parameter_fiber ht j fun r => e * Nat.card Λ.G * a (t r)
  have valuation_intertwining_error_le : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ valuation_intertwining_error_le
  have ju : ∀ o, J (i (b o) / M) = graded_coordinate_value C ζ I.c₀ p o := fun o => by
    rw [map_div₀, blo_104, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := exists_polynomial_valuation_lift Λ hp p0 J fun c => ju (some c)
  have coordinate_variable : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have residue_coordinate_1 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e coordinate_variable) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, mul_pow_add_sq_le, polynomial_comparison⟩ := bounded_integer_family_estimate hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (polynomial_valuation_bound_mono hq' (by omega)) (polynomial_valuation_bound_mono hq (by omega)) (mul_pos is_compatible_lie_extension M0) (padic_conjugate_estimate Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((finite_place_sum.exists_complex_lattice_realization _).pow _).mul (finite_place_sum.exists_complex_lattice_realization _)).mono (by have := residue_coordinate_1 (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_two_pow_1 _),
        mul_mem (pow_mem (mem_matrix_submodule T _) _) (mem_matrix_submodule T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show eval_int_mv_polynomial (fun r => i (t r)) = i.comp (eval_int_mv_polynomial t) from RingHom.ext fun f => (map_aeval_of_commuting_algebra_maps i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 mul_pow_add_sq_le polynomial_comparison
  generalize int_109 : definable_coordinate_bounds (definable_coordinate_bounds Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at polynomial_comparison
  have S : RationalBoxApproximation Λ I.c₀ p Ψ t N e M ((N * M) ^ definable_coordinate_bounds Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (polynomial_comparison _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_int_mv_polynomial T) (((N * M) ^ definable_coordinate_bounds Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (polynomial_comparison _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_integral_polynomial_relation_1 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos is_compatible_lie_extension M0) _).ne')
      (sub_ne_zero.2 h)) (bounded_algebraic_integer_mono this.1 (by omega)) ((finrank_le_card_of_conjugates hT this.2).trans (by omega))
    exact ⟨N', le_one_sub_inv_mul, iterate_two_pow_le_ack, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 power_growth_estimate_of_le_pow using key
  obtain ⟨NF, pair_eq_code_of_equality, f1, f2⟩ := fr l Y Λ DedekindArithmetic_10
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos is_compatible_lie_extension M0) pair_eq_code_of_equality) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    padic_conjugate_estimate (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le Nat.lt_two_pow_self.le (padic_conjugate_estimate f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) curve_point_vanishing_of_fiber_hypotheses)))
      (finite_span_pow_mul_and_finrank_le (padic_conjugate_estimate Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e coordinate_variable)) (factorial_le_two_pow_sq (residue_coordinate_1 le_rfl))))
      (padic_conjugate_estimate (prod_le_two_pow_card_mul n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v operator_relations_of_anticommutation => ⟨0, fun h_loc_21430 O h _ nd hO => ?_⟩⟩
  obtain ⟨twm_100, analytic_tensor_entry, π, j', eventually_eq_of_equal_invariants, matrix_difference_condition, invariant_period_coefficient, h_le_6298, exponent_table⟩ := hQ h_loc_21430 h
  rw [← hO] at twm_100 analytic_tensor_entry invariant_period_coefficient h_le_6298 exponent_table
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy cont_diff_at_smul_fderiv_apply
  replace cont_diff_at_smul_fderiv_apply : ∀ f, ZeroFreePolydisc f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    cont_diff_at_smul_fderiv_apply f a ((map_aeval_of_commuting_algebra_maps (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := valuation_nat_eq_one_of_comap_eq hO nd
  have transform_germ_index := is_unit_of_common_dvd (dvd_mul_right _ _) u
  have ub := is_unit_of_common_dvd (dvd_mul_right _ _) transform_germ_index
  have unit_of_sub_mem_nonunits := is_unit_of_common_dvd (dvd_mul_left _ _) transform_germ_index
  have dyadic_weighted_fiber_estimate := is_unit_of_common_dvd (dvd_mul_right _ _) ub
  have map_zeta_ratio_inv_action : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff, map_pow, map_pow] at h; exact h
  have shifted_commutator_sandwich_eq_zero : ∀ f : MvPolynomial h_loc_7115 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (eval_int_mv_polynomial fun ψ : h_loc_7115 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (cont_diff_at_smul_fderiv_apply (rename (fun ψ : h_loc_7115 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : h_loc_7115 => s ψ) t f ▸ closed_projective_embedding_mono (log_height_le_of_size_bound f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (h_arg_13275.le (Ideal.subset_span hf))))))
      (h_arg_13275.ge hf))
  have mul_106 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using cont_diff_at_smul_fderiv_apply _ (closed_projective_embedding_mono (zero_free_polydisc_sub (closed_projective_embedding_mono (zero_free_polydisc_variable (s (b o))) (Nat.le_add_left 1 M)) (zero_free_polydisc_mul_1
        (zero_free_polydisc_nat_cast (n := M) Nat.lt_two_pow_self.le) (zero_free_polydisc_variable (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using cont_diff_at_smul_fderiv_apply _ ((((ClosedProjectiveEmbedding.X (s (t r))).mono (by omega) le_rfl).fg_adjoin_and_is_transcendence_basis ((((ClosedProjectiveEmbedding.X I.z).pow (a (t r))).mul
        (ClosedProjectiveEmbedding.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using effective_bound_of_prime_power_window (a := 1) (b := P) (by omega))) (by simp [add_le_mul_add_div])
  have scaled_product_le_scaled_sq : ∀ z, V z ∈ mem_valuation_subring_of_over fun o => i (b o) / M := fun z => map_mem_valuation_subring_of_forall_mem (.id L)
    (fun c => generator_mem_1 (fun o => i (b o) / M) (some c)) (mem_iff_is_integral.2 ⟨q', hq'.1, (hV z).2⟩)
  have connected_invariant_open_comparison : ξ I.z ≠ 0 := fun h => map_zeta_ratio_inv_action ((hy _).symm.trans (by rw [h, place_val_zero]))
  obtain ⟨φ, g, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := S.field_range_le_of_ratios_generate tr h0 (fun o => ⟨(hb o).1, hu o⟩) scaled_product_le_scaled_sq G ok connected_invariant_open_comparison shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨q'', V', hq'', hV'⟩ := exists_polynomial_valuation_lift Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.homogeneous_relation_matrix uniform_points_of_local_bounds_2 inertia_action_of_finite_order pu valuation_small_coordinate_estimate loc operator_relations_of_anticommutation lp map_zeta_ratio_inv_action twm_100 (fun ψ h => ⟨(analytic_tensor_entry ψ h).1.le, exists_uniform_valuation_bound_of_is_algebraic (analytic_tensor_entry ψ h).2⟩) ((SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O _ _).1 invariant_period_coefficient)
    (fun z h c => (SiegelGeometry.ArithmeticMatrixTheory.residue_finrank_bound_of_degree O _ _ _).1 (h_le_6298 ⟨z, h⟩ ((SiegelGeometry.ArithmeticMatrixTheory.valuation_comap_lt_one_iff_map_lt_one O _ _).2 c))) (exists_uniform_valuation_bound_of_is_algebraic exponent_table)
    (Nat.not_dvd_of_pos_of_lt eventually_eq_of_equal_invariants (by omega)) (fun O => f2 p hp _ O p0) ?_ (is_unit_of_common_dvd (dvd_mul_right _ _) unit_of_sub_mem_nonunits) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g symmetric_shear_conjugation g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, dyadic_weighted_fiber_estimate, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, is_unit_of_common_dvd (dvd_mul_right _ _) dyadic_weighted_fiber_estimate, is_unit_of_common_dvd (dvd_mul_left _ _) unit_of_sub_mem_nonunits, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := power_growth_estimate_of_le_pow (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ is_unit_of_common_dvd ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact map_mem_valuation_subring_of_forall_mem (.id F) (fun c => generator_mem_1 ξ _) (mem_iff_is_integral.2 ⟨q'', hq''.1, (hV' z).2⟩)

end finite_scale_index.H.PolynomialValuation_9
