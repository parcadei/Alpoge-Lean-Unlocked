import P.ExistsQuarticDuplicationMatrix_M12150
import P.ScaleDominates_M63191
import P.OneMatrixAction_M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Matrix
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (WeightedPullbackData Eqv Gal_100 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem valuation_property_and (h : eventual_valuation_property P) (k : eventual_valuation_property Q) : eventual_valuation_property fun p V => P p V ∧ Q p V := by
  obtain ⟨⟨N, a, b⟩, N', c, d⟩ := h, k
  exact ⟨N * N', Nat.mul_pos a c, fun p hp n V v => ⟨b p hp (fun e => n (e.mul_right _)) V v, d p hp (fun e => n (e.mul_left _)) V v⟩⟩
theorem witt_lift_of_chart {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (it : field_valuation_bound) {x : T.X} (h : m.cartier_image_condition Alg_100 x) : eventual_valuation_property fun _ V => 1 ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ → m.WittCoordinateLift V x := by
  obtain ⟨S, a, -, N, b, c⟩ := it T m 0 {x} (fun _ e => e ▸ h) fun f k d z => by
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full f).1 k)
    have e : ∀ P : MvPolynomial m.κ Alg_100, (T.recursive_weight_bound (MvPolynomial.aeval m.z P)).coeff 0 = algebraMap Alg_100 T.R (P.coeff 0) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i _ => simp [weight_eq_monomial (m.map_zeta_ratio_inv_action i), ← MvPolynomial.constantCoeff_eq]
    have q := (Polynomial.coeff_monomial_same 0 _).symm.trans ((congrArg (·.coeff 0) (weight_eq_monomial d)).symm.trans (e P))
    have := z x rfl
    rw [q, AlgHom.commutes, map_eq_zero] at this
    rw [q, this, map_zero]
  exact ⟨N, b, fun p hp n V v o => by_contra fun k => o ((c p hp n V v).1 1 (fun s x => by simp) fun y e =>
    absurd ((c p hp n V v).2 y e) (a e ▸ k))⟩
theorem weighted_pullback_mul {D : IsHypersurfacePresentation} {d e : ℕ} {α} (h : WeightedPullbackData D D d α) (e0 : 0 < e) : WeightedPullbackData D D (d * e) α := by
  obtain ⟨a, b, β, c, f, g, k⟩ := h
  have : ∀ q : ℚ, (d * q).den = 1 → ((d * e : ℕ) * q).den = 1 := fun q z => by
    rw [Nat.cast_mul, mul_right_comm, ← Rat.den_eq_one_iff _ |>.1 z, ← Int.cast_natCast e, ← Int.cast_mul, Rat.den_intCast]
  exact ⟨Nat.mul_pos a e0, b, β, c, f, g, fun i j => ⟨this _ (k i j).1, this _ (k i j).2⟩⟩

theorem exists_intertwining_congruence_element {D : IsHypersurfacePresentation} {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le γ.1) := by
  have k := fun γ h => ((L.canonical_heights D M).2 γ (((L.canonical_heights D M).1 γ).1 h).1).2.2
  have e : ∀ a b : matrix_transformation_group D.n, a * b = 1 → pairing_condition_of_abs_det_le a.1 * pairing_condition_of_abs_det_le b.1 = 1 := fun a b e =>
    (map_mul (Int.castRingHom ℚ).mapMatrix a.1 b.1).symm.trans (by rw [← Units.val_mul, e, Units.val_one, map_one])
  exact ⟨one_pos, k γ h, pairing_condition_of_abs_det_le γ⁻¹.1, k _ (inv_mem h), e _ _ (inv_mul_cancel γ), e _ _ (mul_inv_cancel γ), fun i j =>
    ⟨by simp, by simp [-coe_units_inv]⟩⟩

theorem small_kernel_vector_of_independence_holds : small_kernel_vector_of_independence := by
  classical
  intro sp _ co it zero_free_polydisc_iff_ring_bifiltration first_factor_relation_of_product nb cp de ta D 𝔱 ρ C M T o m on M0 lie_word_functional_list is
  obtain ⟨K₀, π, s, d₀, sp⟩ := sp T m
  obtain ⟨d, F, -, co⟩ := co T m K₀ π s d₀
  obtain ⟨x, x1, deformed_anticommutator, de⟩ := de D 𝔱 ρ C M T o m on M0 lie_word_functional_list is
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 lie_word_functional_list is x x1
  have al : ∀ f, T.ev x f ∈ Alg_100 := fun f => mem_algebraicClosure_iff.2 (((m.is_integral_over_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun a => m.generated_subring_le (S := Alg_100.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Alg_100 by rw [AlgHom.commutes]; exact c.2) deformed_anticommutator a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, S1, paired_coordinate_locus_1, it'⟩ := it T m (d + 2) {y | ∃ g, Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) ∧ g • x = y} (by
    rintro _ ⟨g, -, rfl⟩ i
    rw [← inv_inv g, ← eval_action]
    exact al _) fun f _ k z => de _ f k fun g c => z _ ⟨g, c, rfl⟩
  have := (paired_coordinate_locus_1.insert x).to_subtype
  choose g g1 g2 using fun y : ↥(insert x S) => show ∃ g, Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) ∧ g • x = y.1 from
    y.2.elim (fun e => ⟨1, by simp, (one_smul _ _).trans e.symm⟩) fun e => S1 e
  choose e he using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have := Fintype.ofFinite ↥(insert x S)
  have e0 : 0 < e 1 * ∏ y, e (g y) := Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1)
  have e1 : ∀ y, WeightedPullbackData D D (e 1 * ∏ y, e (g y)) (o.mat (g y)) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), mul_left_comm]
    exact weighted_pullback_mul (he _) (Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1))
  have e2 := weighted_pullback_mul (he 1) (Finset.prod_pos (s := .univ) fun y _ => (he (g y)).1)
  generalize e 1 * ∏ y, e (g y) = e at e0 e1 e2
  have := d₀.1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)) (by
    rintro _ ⟨q, rfl⟩
    simp only [← g2]
    rw [← inv_inv (g _), ← eval_action]
    exact (mem_algebraicClosure_iff.1 (al _)).isIntegral)
  obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ : ∃ K, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ y ∈ insert x S, m.cartier_image_condition K y := ⟨K₀ ⊔ .adjoin ℚ
    (Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)), le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun y a i => le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ ⟨(⟨y, a⟩, i), rfl⟩)⟩
  obtain ⟨N, is_compatible_lie_extension, H⟩ := valuation_property_and (valuation_property_and (valuation_property_and (sp K K1 K2).2 (cp D 𝔱 ρ C M T o m on M0 lie_word_functional_list is)) (valuation_property_and it' (witt_lift_of_chart m it deformed_anticommutator)))
    (nb D 𝔱 ρ M M0 lie_word_functional_list on.2.1)
  refine ⟨K, e ^ 2, x, K2, pow_pos e0 2, x1, prime_level_subgroup_1 x (.inl rfl), N * e, Nat.mul_pos is_compatible_lie_extension e0, fun p hp n V h => ?_⟩
  obtain ⟨⟨⟨g_of_lefschetz_and_symmetric_operators, cp⟩, ⟨ist_101, ite_101⟩, pt⟩, nb⟩ := H p hp (fun e => n (e.mul_right _)) V h
  replace pt := pt ((Ideal.ne_top_iff_one _).1 g_of_lefschetz_and_symmetric_operators.linear_dependence_of_minpoly_degree_bound.ne_top)
  have G : PairedRepresentationBounds m V p := ⟨hp, K, π, s, (sp K K1 K2).1, g_of_lefschetz_and_symmetric_operators⟩
  have h_loc_15512 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.norm_kronecker_eq_mul g)
    fun γ a => (o.inj.2 _).2 ⟨1, exists_intertwining_congruence_element a⟩
  refine ⟨G, cp, pt, h_loc_15512, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, WeightedPullbackData D D e (o.mat g) → Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ ((hp.coprime_iff_not_dvd.2 fun e => n (e.mul_left _)).symm) a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr count_le_succ_height_mul_pi using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => first_factor_relation_of_product T m m V p κ κ r r G G R R o.can.1 cp _ (h_loc_15512 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_coordinate_valuation_one_1 pt
      have q := eval_smul_coordinate (t j) (δ j • x) i
      rw [exi_119, ← inv_inv (δ j), ← eval_action] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (is_unit_at_iff_valuation_eq_one.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (exists_square_decomposition_of_quartic j)) ⟨pt, (exi_119 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : Inv_100 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨exi_119 j, fun i => count_le_succ_height_mul_pi i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨exists_affine_fourth_power_repr j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, constraint_indicator_product, joint_observable_filtration⟩ := co K V p K1 (sp K K1 K2).1 g_of_lefschetz_and_symmetric_operators κ r R
  refine ⟨t, Φ, φ, fa, zero_free_polydisc_iff_ring_bifiltration T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S constraint_indicator_product (joint_observable_filtration 1) ist_101 fun y a =>
    ⟨ite_101 y a, fun i => hK _ (prime_level_subgroup_1 y (.inr a) i) ((ite_101 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 ⟨y, .inr a⟩) (g1 _))
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  have q := g2 ⟨y, .inr a⟩
  generalize g ⟨y, .inr a⟩ = g at q
  obtain rfl : g • x = y := q
  simp [mul_smul, ← T.adjoint_commutator_estimate, (T.adjoint_commutator_estimate _ _ _).trans (exi_119 j)]

end finite_scale_index.IntegralValuations.P
