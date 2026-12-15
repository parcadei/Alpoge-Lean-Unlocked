import P.IsRelativeDerivation_M81053
import P.BoundedAevalOfCommonDenominator_M34939

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.differential_independence_3.N
open Set Function finite_scale_index.valuation_matrix_subring.P finite_scale_index.exists_large_orbit_image_subset NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization Is)
open extended_lie_algebra (LocalEvaluationField BoundedThetaHom SelfAdjointLieProjection)
open PolynomialMethods PolynomialMethods.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem eval_injective_iff_subtype {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem exists_symmetric_matrix_decomposition (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : HasComplexityBound R (f ∘ ρ) (f a)) : HasComplexityBound R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem denominator_mem_bounded_indices {ρ : τ → A} {a : A} (h : HasComplexityBound R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem integral_mvpoly_mem_range (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem germ_mem_adjoin {O : Subring Alg_100} {R : ℕ} (h : ∀ z, is_dependent_over_set R z → z ∈ O) {f : T.R} (p : M.GermExpressionBound m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (finite_type_countable_fibre_relations i) _)
theorem exists_ordered_family_iso (pt : etale_solution_specialization_lift) (a : FermionicVacuumRelations o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, OrderedFamilyIso a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.toArithmeticConvexChart).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := ordered_family_iso_map p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem exists_quartic_duplication_matrix (pt : etale_solution_specialization_lift) {C₀ C : D.LevelIndexedCoordinateFamily} (h_arg_3322 : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : scaled_measure_family.ParameterIdentities C o m ε) {r : ℕ} (a : Fin r → FermionicVacuumRelations o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, WeightedPullbackData (a i) (a j)) {K : extended_lie_algebra.BoundedLieFiltration}
    (complex_function_space : FiniteDimensional ℚ K) (j : K →+* Alg_100) (hj : ∀ a, (j a).1 = a) (h_le_8508 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → Alg_100} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (scaled_mul_mem_filtration s.L ℤ).det.natAbs ∣ N₀) (le_mul_pow_succ_of_div_le : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : Alg_100)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring Alg_100} (hO : O = .closure (range ϑ))
    (adjoin_image_eq_top_of_base_change : ∀ b : 𝓞 K, j b ∈ O) (local_orbit_comparison : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.compare_compatible_matrix_images c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap Alg_100 T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (h_le_427 : T.k ≤ R₀) (h_arg_8506 : PlaneCurveParametrizationData R₀ ξ)
    (eval_complexity_bound : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → BoundedThetaHom (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, OrderedFamilyIso (a i).P 𝒬 e g) → BoundedThetaHom (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        valuative_polynomial_comparison N₀ (a i).P 𝒬 ∧ polynomial_system_valuation_divisibility N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : LocalEvaluationField D C s K) (ψ : W.F ≃+* T.F), local_field_valuation_condition_1 R₀ W ∧ extended_lie_algebra.LocalModelCompatibility o m ε W ψ ∧ ∀ G : W.LocalArithmeticCompatibility H N₀ → W.LocalArithmeticCompatibility H N₀, SelfAdjointLieProjection (G · |>.fin) ∧
      SelfAdjointLieProjection (G · |>.gen) ∧ SelfAdjointLieProjection (G · |>.local_orbit_comparison) ∧ SelfAdjointLieProjection (G · |>.exists_unique_adic_variable_lift) ∧ SelfAdjointLieProjection (G · |>.scalar_tower_of_partial_relations) ∧ SelfAdjointLieProjection (G · |>.fr) ∧ SelfAdjointLieProjection (G · |>.analytic_at_orbit_coordinates) ∧ SelfAdjointLieProjection (G · |>.hk) := by
  classical
  have va := prime_field_principle_holds_1
  choose δ hδ using fun i => is_homogeneous_det_1 (m.map_zeta_ratio_inv_action i)
  obtain ⟨c1, c2⟩ := exists_bounded_eliminant_of_invariant_family O is li
  have h_mem_1919 : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have lattice_span_locus_mono := fun j => (mem_adjoin_and_derivation (a j).toArithmeticConvexChart (h_mem_1919 j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) Alg_100), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (mem_adjoin_and_derivation (a j).toArithmeticConvexChart (h_mem_1919 j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, mem_subfield_of_algebraic_sequence⟩ := d1
    obtain ⟨k', u', triple_sub_one_mul_eq_zero, u4⟩ := Isr_100.witt_filtration_finset_prod fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := exists_homogeneous_integral_polynomial ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (CompatibleLevelOperators.total_degree_mul_le_of_add_le (m.map_zeta_ratio_inv_action _)
      fun t x => by simp [fun i => homogeneous_iff_eval_smul.1 (m.map_zeta_ratio_inv_action i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (lattice_span_locus_mono j)
      ⟨k + k', _, mul_mem u1 triple_sub_one_mul_eq_zero, by rw [pow_add, mem_subfield_of_algebraic_sequence, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q differential_coefficient_eval hQ complex_auxiliary_function_1 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) Alg_100), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, evr_100, blm_100⟩ := local_orbit_comparison c p
      exact (relative_derivation_multiindex_bound ε lattice_span_locus_mono evr_100 blm_100 (prod_mem fun _ _ => finite_type_countable_fibre_relations _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b valuation_det_le_of_span hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have h_exists_192 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have weierstrass_invariants_and_torsion_mem := fun i N is_compatible_lie_extension (v : d₀ ∣ N) => ring1 (a i).toArithmeticConvexChart (hδ _) κ hγ is_compatible_lie_extension (fun q p => h_exists_192 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (mem_closure_of_inverse_and_coordinates (a i).toArithmeticConvexChart (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap Alg_100 T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (adjoin_image_eq_top_of_base_change (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have localize_at_element := fun i N is_compatible_lie_extension (v : d₀ ∣ N) => localization_relation_of_weighted_sum_eq_zero is_compatible_lie_extension (weierstrass_invariants_and_torsion_mem i N is_compatible_lie_extension v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).toConvexCoordinateChart).1
  have is_unit_of_invertible_change := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((weierstrass_invariants_and_torsion_mem i d₀ d0 dvd_rfl).2.1 ((is_unit_of_invertible_change i e).1 ▸ ((a i).P.t e).2)) ((weierstrass_invariants_and_torsion_mem i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => derivation_denominator_bound (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap Alg_100 T.F), derivation_algebraic_eq_zero]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap Alg_100 T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => derivation_denominator_bound (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_nonzero_nat_smul_eq_algebra_map_integer K)
    _ _ _ (hx i) (fun e c => derivation_algebraic_eq_zero (algebraMap Alg_100 T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have definable_formula_forall_of_reindex : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap Alg_100 T.F).comp κ) (a i).t) := fun i =>
    have p := weierstrass_invariants_and_torsion_mem i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (eval_injective_iff_subtype (((algebraMap Alg_100 T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (is_unit_of_invertible_change i e).1).1 (injective_of_etale (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (is_unit_of_invertible_change i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (weierstrass_invariants_and_torsion_mem i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := localize_at_element i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact bounded_theta_hom_base_change (B := Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (is_unit_of_invertible_change i e).1)) (exists_ordered_family_iso pt (a i) (u0 i))
  clear e1 e2
  have mul_ad_eq_zero_of_weights : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration s.L S).det = ((scaled_mul_mem_filtration s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := exists_common_denominator_1 κ (h_exists_192 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) Alg_100, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set Alg_100) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (differential_coefficient_eval i)) (iUnion_subset fun q => this _ (valuation_det_le_of_span q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have affine_lie_morphism_of_torsion_fixed : ∀ (P : MvPolynomial (Fin (C.r 3)) Alg_100) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set Alg_100) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : Alg_100) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => affine_lie_morphism_of_torsion_fixed (Q i) i subset_union_left
  choose b' hb' using fun q i => affine_lie_morphism_of_torsion_fixed (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set Alg_100)) q).trans subset_union_right)
  choose L ev hL exists_uniform_adjoint_residual_bound using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.mem_range_iff_exists_quotient _).2 ⟨1, _, _, CompatibleLevelOperators.ideal_tuple_condition_action (g := g⁻¹) (m.map_zeta_ratio_inv_action (ε.symm l)), T.denominator_ne_zero_and_spec.2, rfl⟩
  choose c hc1 nor_101 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => weierstrass_invariants_and_torsion_mem i N₀ n0 v1
  let h_loc_7544 : T.G → T.F ≃ₐ[Alg_100] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap Alg_100 T.F q) = _ from map_algebraic_numbers q, ext_apply_inclusion]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjective_of_integral_lie_realization va (hπ g)⟩
  let W : LocalEvaluationField D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => h_loc_7544 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap Alg_100 T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => exists_residue_specialization _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have compatible_lift_of_unit_eval := leftInverse_invFun o.inj.1
  have stable_under_fiber_extension : ∀ x f z, W.IntegralMatrixHypotheses (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1.symm
    exact (and_iff_right (projection_mem o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ exists_integral_fraction_of_valuation_le_one t⁻¹ h, exists_integral_fraction_of_valuation_le_one t⟩))
  have map_zeta_ratio_inv_action : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, compatible_lift_of_unit_eval]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [map_zeta_ratio_inv_action, map_zeta_ratio_inv_action, div_div_div_cancel_right₀ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.map_zeta_ratio_inv_action _), pow_one]))
  have theta_valuation_criterion : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have mem_weight_of_fixed_of_mem_weight : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← complex_auxiliary_function_1]; simp [W, hQ', mul_left_comm]
  have exists_compatible_valuation_family : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (theta_valuation_criterion _ _).trans (by
    rw [mem_weight_of_fixed_of_mem_weight, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => generated_algebra_of_prime_scaling _ (hδ _) (u0 i) fun f p =>
    ⟨_, (stable_under_fiber_extension x f _).1 ⟨projection_mem o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((stable_under_fiber_extension x f _).2 (val_bot_of_val
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((stable_under_fiber_extension x _ _).2 (eval_weighted_constraint ⊥ x q)).2.1⟩
  have is_term_eval_section : ∀ i x (e : W.S i →+* ℂ), W.WittCoordinateLift (o.pr x) e → (a i).EtaleSolution x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => val_unique_2 (val_bot_of_val (p.2 f)) ((stable_under_fiber_extension x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => is_unit_nat_cast (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ)) n0
  have bracket_quadratic_form_le : ∀ i, (W.P i).AffineRelationSystem := fun i => affine_relation_system_up (a i).ok.1 (fun e f => Subtype.ext ((is_unit_of_invertible_change i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have definable_formula_exists_arrays : ∀ i, PeriodIsogenyData s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((mul_ad_eq_zero_of_weights _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have eva_104 : ∀ i, extended_lie_algebra.BoundedThetaHom (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := localize_at_element i N₀ n0 v1
    exact bounded_theta_hom_base_change (B' := Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ)) N₀) le_mul_pow_succ_of_div_le (st i).1
  have definable_exists_finite_coefficient_data : extended_lie_algebra.LocalModelCompatibility o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, map_algebraic_numbers, stable_under_fiber_extension,
    fun g f => (congrArg (fun g => T.φ (π g f)) (compatible_lift_of_unit_eval g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (compatible_lift_of_unit_eval g)).trans (by rw [hζ, div_mul_cancel₀ _ (inclusion_ne_zero T.denominator_ne_zero_and_spec.1)])⟩
  have normal_level_polynomial_bound : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.map_zeta_ratio_inv_action _)).trans (by rw [pow_one])
  have definable_determinant_product_equations : local_field_valuation_condition_1 R₀ W := ⟨h_le_427, ξ, h_arg_8506, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (is_unit_of_invertible_change i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (map_algebraic_numbers _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    polynomial_condition_reindex _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := localize_at_element i N₀ n0 v1
      have := eval_complexity_bound i
      exact PolynomialLocalization.stable_field_bound R₀ N₀ s _ _ (Adj_101 (exists_simultaneous_valuation_decomposition (a i).toArithmeticConvexChart (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((is_unit_of_invertible_change i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, definable_determinant_product_equations, definable_exists_finite_coefficient_data, fun _ =>
    ⟨⟨complex_function_space, h_le_8508, n0, fun f q e => congrArg (algebraMap Alg_100 T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, normal_level_polynomial_bound i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨eva_104 i, bracket_quadratic_form_le i, definable_formula_exists_arrays i, fun _ _ => rfl, fun κ' h => etale_eval_of_injective κ' (eva_104 i)
        ((eval_injective_iff_subtype κ' _ h fun e => (is_unit_of_invertible_change i e).1).2 (definable_formula_forall_of_reindex i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h localize_at_element wei_121 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [exists_compatible_valuation_family, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (closure_inverse_power_eq n0 _ _ a₀)
  · rw [exists_compatible_valuation_family]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (inclusion_ne_zero (u0 i)) (pow_ne_zero _ (inclusion_ne_zero ((differential_independence_3.mem_adjoin_and_derivation (a i).toArithmeticConvexChart).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [theta_valuation_criterion, map_mul, mem_weight_of_fixed_of_mem_weight, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, ordered_iso_up_iff.2 (p2 ▸ ordered_family_iso_map h2 ψ), projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := (a i).fr x _ (is_term_eval_section i x e h)
    refine ⟨f1.imp fun _ => ordered_iso_up_iff.2, fun g q => (f2 g (ordered_iso_up_iff.1 q).1).imp_right (· (ordered_iso_up_iff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : matrix_transformation_group D.n) y, integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le β.1) y = arithmeticAction_1 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.norm_kronecker_eq_mul 3, D.Hom D (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le β.1) := fun β q => ⟨finite_scale_index.L.mul_ad_eq_ad_mul (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (finite_scale_index.L.lift_mul_inv_and_inv_mul β).2, (finite_scale_index.L.lift_mul_inv_and_inv_mul β).1, by simp⟩
    have := map_ring_bifiltration_exp_mul_exp g ((h_arg_3322.norm_kronecker_eq_mul g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).analytic_at_orbit_coordinates x w (is_term_eval_section i x _ h).1 localize_at_element wei_121
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.WittCoordinateLift (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨projection_mem o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      val_unique_2 ((is_term_eval_section i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (localize_at_element.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (projection_eq_of_bracket_eq_zero u v).congr_deriv
      (congrArg (fun M : transform_compatible s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          val_unique_2 ((stable_under_fiber_extension _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (eval_weighted_constraint ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = h_loc_7544 g from congrArg h_loc_7544 (compatible_lift_of_unit_eval g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (compatible_lift_of_unit_eval g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (h_loc_7544 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).adjoint_sub_eq_smul_imaginary_unit, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (h_loc_7544 g).symm ((a i).d e (h_loc_7544 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (h_loc_7544 g).symm ((a i).d e (h_loc_7544 g z))) (is_unit_of_invertible_change i' t).1) ((h_loc_7544 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (nor_101 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (stable_under_fiber_extension _ _ _).2 (h.1 u v), h.2⟩

open prime_finset_condition_6 (up diagonal_exponent_le_add_one definable_vector_combination contains_special_linear_iterate graded_fraction_bound_2 dependent_map abs_le_of_dependence det_complexity_bound weighted_irreducibility_form blm_100) in
theorem prime_bound_of_iteration {F : ℕ → ℕ} (g : PolynomialMethods.GradedFractionGenerators F) (pt : etale_solution_specialization_lift) (vb : weighted_basis_coordinate_comparison F) (exists_extension_matrix_data : number_field_realization_condition F) (prime_condition_of_exponent_one : arithmetic_valuation_hypothesis_2 F) (sl : field_valuation_compatibility F) : local_arithmetic_projection_conditions (mem_succ_of_bounded_iteration F) :=
    fun T D o C₀ m h_arg_3322 C ε R s l H ν 𝒬 E₀ is li cont_diff_at_smul_fderiv_apply sh finite_closure_of_mul_sub_mul al => by
  classical
  have b : ContainsSpecialLinear_1 R := cont_diff_at_smul_fderiv_apply.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, adjoin_image_eq_top_of_base_change, el, cl, norm_bound_operator_action⟩ := exists_extension_matrix_data (F R) (definable_vector_combination g b)
  have h_le_8508 : C.ζ 3 ∈ M.exists_germ_in_orbit (F R) := IntermediateField.subset_adjoin _ _ (AckermannBounds_1.is_dependent_over_set_mono_1 al (diagonal_exponent_le_add_one g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, spe_100⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, finite_prime_condition_of_max_valuation_diff⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, integral_polynomial_hypothesis_of_aux_conditions⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := diagonal_exponent_le_add_one g R
  have exists_square_decomposition_of_quartic := (diagonal_exponent_le_add_one g _).trans_eq e2
  have exi_119 := (diagonal_exponent_le_add_one g _).trans_eq spe_100
  have exists_affine_fourth_power_repr := (diagonal_exponent_le_add_one g _).trans_eq finite_prime_condition_of_max_valuation_diff
  have count_le_succ_height_mul_pi := (diagonal_exponent_le_add_one g _).trans_eq integral_polynomial_hypothesis_of_aux_conditions
  have height_succ_le_pow_two : R₅.factorial ≤ F R₅ := (AckermannBounds_1.is_unit_factorial_of_le_1 _).trans (graded_fraction_bound_2 g (b.trans (by omega)) (k := 1))
  have base_le_threshold : F (F R₅) ≤ mem_succ_of_bounded_iteration F R := by rw [← integral_polynomial_hypothesis_of_aux_conditions, ← finite_prime_condition_of_max_valuation_diff, ← spe_100, ← e2]; exact prime_finset_condition_6.up g R 7 99
  have h_loc_10482 := diagonal_exponent_le_add_one g R₅
  have polynomial_continuity_2 := diagonal_exponent_le_add_one g (F R₅)
  have mul_ad_eq_zero_of_weights : |(scaled_mul_mem_filtration s.L ℤ).det| ≤ R₄ := by
    rw [← finite_prime_condition_of_max_valuation_diff, ← spe_100, ← e2]
    exact abs_le_of_dependence (det_complexity_bound g (contains_special_linear_iterate g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (prime_finset_condition_6.up g R 0 3)) (weighted_irreducibility_form g ⟨b, sh.sz.1⟩))
  have com_109 := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (scaled_mul_mem_filtration s.L ℤ)).trans_ne (sh.exists_uniformization_lattice.1 ▸ sh.exists_uniformization_lattice.2.1.scaled_mul_mem_filtration)))
  have h_loc_12487 : 2 ≤ R := blm_100 b
  rw [e2] at d1 adjoin_image_eq_top_of_base_change el norm_bound_operator_action
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have complex_function_space : FiniteDimensional ℚ (M.exists_germ_in_orbit (F R)) := (congrArg (fun E : extended_lie_algebra.BoundedLieFiltration => FiniteDimensional ℚ E) adjoin_image_eq_top_of_base_change.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.exists_germ_in_orbit (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.exists_germ_in_orbit (F R)) →+* Alg_100, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.exists_germ_in_orbit (F R)))).toRingHom, fun _ => rfl⟩
  have h_loc_6080 : algebraMap Alg_100 ℂ ∘ ![j ξ, (d₀ : Alg_100)⁻¹] = ![((ξ : (M.exists_germ_in_orbit (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap Alg_100 ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have exists_compatible_ring_lift : ∀ z : Alg_100, is_dependent_over_set (F R) z → HasComplexityBound R₂ ![j ξ, (d₀ : Alg_100)⁻¹] z := fun z h =>
    exists_symmetric_matrix_decomposition (algebraMap Alg_100 ℂ) (RingHom.injective _) (by rw [h_loc_6080]; exact el _ (dependent_map _ h))
  obtain ⟨r, a, -, hk, local_orbit_comparison, pd⟩ := vb T D o C₀ m h_arg_3322 R s l H ν 𝒬 E₀ R₂ _ cont_diff_at_smul_fderiv_apply sh finite_closure_of_mul_sub_mul exists_square_decomposition_of_quartic (Fin.forall_fin_two.2
    ⟨dependent_map (j.comp (algebraMap (𝓞 (M.exists_germ_in_orbit (F R))) (M.exists_germ_in_orbit (F R)))) adjoin_image_eq_top_of_base_change.1, AckermannBounds_1.dependent_inv (by
      simpa using AckermannBounds_1.exists_int_eq_coordinate (K := Alg_100) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) exists_compatible_ring_lift
  choose cs ρ pd r1 r2 using pd
  rw [spe_100] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := exists_quartic_duplication_matrix pt h_arg_3322 is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) complex_function_space j hj h_le_8508
    (N' := R₄.factorial) (R₀ := mem_succ_of_bounded_iteration F R) (ϑ := ![j ξ, (d₀ : Alg_100)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial com_109 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le mul_ad_eq_zero_of_weights)).trans count_le_succ_height_mul_pi))
    (Nat.factorial_dvd_factorial count_le_succ_height_mul_pi) rfl rfl (fun i => cs _) rfl (fun c => integral_mvpoly_mem_range (algebraMap Alg_100 ℂ) (RingHom.injective _) (by
      rw [h_loc_6080, show algebraMap Alg_100 ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, evr_100, blm_100⟩ := local_orbit_comparison c p
      exact ⟨k, fun j => b (e j), fun j => germ_mem_adjoin (fun z h => denominator_mem_bounded_indices (exists_compatible_ring_lift z h)) (evr_100 _), blm_100.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (cont_diff_at_smul_fderiv_apply.2.1.1.2.2.2.2.1.trans (by omega)) ⟨AckermannBounds_1.is_dependent_over_set_mono_1 adjoin_image_eq_top_of_base_change.1 (by omega), adjoin_image_eq_top_of_base_change.2⟩ (fun i => PolynomialLocalization.exists_section_derivative_matrix (pd _).1) fun i N is_compatible_lie_extension specialize_integer_variables iso => by
      have e1 := prime_condition_of_exponent_one R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) is_compatible_lie_extension specialize_integer_variables
      rw [finite_prime_condition_of_max_valuation_diff] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (compatible_residue_maps_extend exists_affine_fourth_power_repr (pd _).1) s l H ν 𝒬 _ (monomial_circuit_base_change (by omega) sh) (a (e i)).ok.1
        (finite_polynomial_base_change exists_affine_fourth_power_repr (pd _)) iso e1 _ R₅.factorial_pos (by rw [integral_polynomial_hypothesis_of_aux_conditions])
      exact ⟨e1, this.1, polynomial_condition_base_change ((g.mono height_succ_le_pow_two).trans base_le_threshold) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => norm_bound_operator_action p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end finite_scale_index.valuation_matrix_subring.differential_independence_3.N
