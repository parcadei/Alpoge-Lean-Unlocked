import P.ArithmeticAction_M12112

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9
open MvPolynomial finite_scale_index.H.PolynomialValuations finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation SiegelGeometry.scalar_extension_condition_1
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : iterated_ratio_closure C ζ m l Y} {I : PairedCoordinateIndices C m'} {p : complex_coordinate_condition D.n ℝ} {Ψ h_loc_7115 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem commute_power_basis_expressions {k : ℕ} {A B : transform_compatible k ℤ} (h : ConjugatePeriodLattice l (A * B) (B * A)) : Commute (pow_100 l A) (pow_100 l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem RationalBoxApproximation.field_range_le_of_ratios_generate (S : RationalBoxApproximation Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ h_loc_7115)
    (hb : ∀ o, b o ∈ h_loc_7115 ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ mem_valuation_subring_of_over u) {ξ : Fin m' → F} (G : PlaneCurveParametrizationData Λ F) (ok : G.AffineRelationSystem I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial h_loc_7115 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (add_le_mul_add_div : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : mem_valuation_subring_of_over T →+* F) (g : Λ.G), (∀ x, φ x ∈ mem_valuation_subring_of_over ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.exists_ring_maps_with_nilpotent_images g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have h_lt_532 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : h_loc_7115 ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : h_loc_7115 => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_valuation_preserving_hom (Polynomial.eval₂RingHom (i.comp (eval_int_mv_polynomial (Subtype.val : h_loc_7115 → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (eval_int_mv_polynomial fun ψ : h_loc_7115 => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (eval_int_mv_polynomial Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (eval_int_mv_polynomial _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : h_loc_7115 => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [eval_int_mv_polynomial]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [eval_int_mv_polynomial, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [h_lt_532], by simp [eval_int_mv_polynomial, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [eval_int_mv_polynomial, add_le_mul_add_div, ← hτ]⟩)
  have tendsto_padic_of_pow_dvd_sub := generator_mem_1 w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ mem_valuation_subring_of_over w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨tendsto_padic_of_pow_dvd_sub (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have dot_product_singleton_words : ∀ o, u o ∈ mem_valuation_subring_of_over w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨tendsto_padic_of_pow_dvd_sub (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have ad_cube_apply_eq_ad_apply : ∀ r, T r ∈ mem_valuation_subring_of_over w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨tendsto_padic_of_pow_dvd_sub (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : mem_valuation_subring_of_over T ≤ mem_valuation_subring_of_over w := fun _ => map_mem_valuation_subring_of_forall_mem (.id L) fun r => (ad_cube_apply_eq_ad_apply r).1
  have mem_range_iff_mul_vec_eq : ∀ x, V x ∈ mem_valuation_subring_of_over w := fun x => map_mem_valuation_subring_of_forall_mem (.id L) (fun o => (dot_product_singleton_words o).1) (hV x)
  have mem_zero_locus_iff : ∀ x ∈ mem_valuation_subring_of_over T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (val_of_cross_mul _ h).trans (val_of_cross_mul φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.relation_coefficients x).1)
    (G.j.comp φ) (fun o => (dot_product_singleton_words o).1) mem_range_iff_mul_vec_eq fun o => by
      rw [val_comp, (dot_product_singleton_words o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((mem_zero_locus_iff _ (generator_mem_1 T _)).trans (ad_cube_apply_eq_ad_apply (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (valuation_bound_of_curve_expansion _ (generator_mem_1 T _) _).trans e1⟩,
    fun r => ⟨_, (mem_zero_locus_iff _ (generator_mem_1 T _)).trans (ad_cube_apply_eq_ad_apply (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← val_eq_hom, mem_zero_locus_iff _ x.2]
    refine map_mem_valuation_subring_of_forall_mem (.id F) (fun k => hφ k ▸ ?_) (valuation_subring_mem_map φ (generator_mem_1 w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [generator_mem_1 _ _, generator_mem_1 _ _, mem_valuation_subring_of_pow_mem_1 S.e0 (hτ ▸ generator_mem_1 _ _), generator_mem_1 _ _]
  · rw [mem_zero_locus_iff _ (S.scaled_image_mem_valuation h), residue_congr_mul φ (natCast_mem _ _) (m1 ψ h).1, val_nat_cast, (m1 ψ h).2]
  · rw [mem_zero_locus_iff _ (S.relation_coefficients x).2, residue_congr_mul φ (natCast_mem _ _) (mem_range_iff_mul_vec_eq x), val_nat_cast]
    exact congrArg _ (G.j.injective (((val_comp φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem RationalBoxApproximation.local_number_field_estimate (S : RationalBoxApproximation Λ I.c₀ p Ψ t N e M ν a i J T u V) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (inertia_action_of_finite_order : valuative_polynomial_condition) (pu : arithmetic_valuation_condition_7) (valuation_small_coordinate_estimate : finite_scale_index.N.valuation_extension_condition_16) (operator_relations_of_anticommutation : graded_family_valuation_condition C)
    {x} {k : Equ_100} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : EtaleSolution I ζ x fun i => y i) (ad : root_coordinate_condition D U (x false))
    (pr : D.HomogeneousMetricData U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (self_adjoint_lie_projection_option : ∀ i, (y i : ℂ) ∈ O)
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
      exact (commute_power_basis_expressions (operator_relations_of_anticommutation σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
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

end finite_scale_index.H.PolynomialValuation_9
