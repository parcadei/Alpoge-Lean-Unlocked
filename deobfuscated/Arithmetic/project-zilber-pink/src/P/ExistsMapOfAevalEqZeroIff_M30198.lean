import P.WeightPairingOfTwistedConjugacy_M68640
import P.CoordinateDerivativeOfSimpleRoot_M59343

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Matrix MvPowerSeries Finset
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p N N' : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {φ φ' : κ →+* κ}
  {x : T.X} {I : FiniteRelationWitnesses m} {τ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ}
theorem parametrization_list_prod (R : ReductionCompatible r) (L : List (κ →+* κ)) (h : ∀ φ ∈ L, ConvexEquivariantParametrization r r φ p) : ConvexEquivariantParametrization r r L.prod (p ^ L.length) := by
  induction L with
  | nil => exact ⟨fun j => bidegree_component_of_ideal_tuple (m.map_zeta_ratio_inv_action j), field_range_filtration_iff_surjective.2 Function.surjective_id, Set.image_id _⟩
  | cons φ L ih =>
    have a := h φ (.head _)
    have b := ih fun φ k => h φ (.tail _ k)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨fun j => bidegree_component_map R a (b.1 j), polynomial_growth_filtration_mul a.2.1 b.2.1, (Set.image_comp φ _ _).trans (by rw [b.2.2, a.2.2])⟩
theorem list_prod_mem_range (L : List (κ →+* κ)) (h : ∀ a ∈ L, Commute a φ) (k : φ ∈ L) (y : κ) : L.prod y ∈ φ.range := by
  induction L with
  | nil => cases k
  | cons a L ih =>
    obtain rfl | k := List.mem_cons.1 k
    · exact ⟨_, rfl⟩
    obtain ⟨t, e⟩ := ih (fun b q => h b (.tail _ q)) k
    exact ⟨a t, (RingHom.congr_fun (h a (.head _)) t).symm.trans (congrArg a e)⟩
theorem integral_lie_realization_comp {s s' g g'} {Φ Φ' : T.R ≃ₐ[Alg_100] T.R} (b : Int_100 s g Φ) (b' : Int_100 s' g' Φ') : Int_100 (s' * s) (g' * g) (Φ'.trans Φ) :=
  fun x f => by rw [AlgEquiv.trans_apply, b, b', T.adjoint_commutator_estimate, mul_smul, mul_smul]

theorem exists_map_of_aeval_eq_zero_iff (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) (k : valuation_relation_condition m V x I τ) : ∃ (L : Type) (_ : Field L) (η : ZeroFreePolydisc T V →+* L) (e : κ →+* L),
    (∀ F, η F = 0 → V.valuation (constantCoeff F).1 < 1) ∧ (∀ Φ φ, separates_subsets Φ r r φ τ → ∃ σ : m.A V ⊤ →+* ZeroFreePolydisc T V,
      ∀ a, MvPowerSeries.map V.subtype (σ a) = τ (Φ a.1) ∧ e (φ (r a)) = η (σ a)) ∧ separates_subsets .refl r r 1 τ ∧
    ∀ c D, V.valuation (T.ev x (transfer_derivation_bounds m c I)) = 1 → DualDerivationBasis p r c I D → ∀ y F i, e y = η F → e (D i y) = η (pderiv i F) := by
  have i := (weighted_polynomial_degree T m V p G x).2 I τ k
  obtain ⟨L, _, η, h1, h2⟩ := weight_pairing_of_twisted_conjugacy (Fin (T.n + 1)) V
  obtain ⟨σ, s⟩ := lift ((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype) fun a => (i a).1
  obtain ⟨e, he⟩ := exists_bounded_conjugate_fields R (η.comp σ) fun a => (h1 _).trans (s a ▸ (i a).2)
  replace he : ∀ a, e (r a) = η (σ a) := he
  refine ⟨L, _, η, e, fun F z => (h1 F).1 z 0, fun Φ φ c => (lift (((τ : T.R →+* ZeroFreePolydisc T ℂ).comp (Φ : T.R →+* T.R)).comp
    (m.A V ⊤).subtype) fun a => (c a).1).imp fun σ' s' a => ⟨s' a, ?_⟩, fun a => ⟨(i a).1, fun b b' q => (i (a * b' - b)).2.2
      ((R.1 _).1 (by rw [map_sub, map_mul, ← q]; exact sub_self _))⟩, fun c D u d y F j q => ?_⟩
  · obtain ⟨b, b', z, q⟩ := exists_valuation_extension_adjoin R (φ (r a))
    refine mul_right_cancel₀ ((map_ne_zero e).2 z) ?_
    rw [← map_mul, q, he, he, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, h1, map_sub, map_mul, s, s, s']
    simpa using (c a).2 b b' q
  have adjoin_bound_of_polynomial_relation : ∀ a, e (D j (r a)) = η (pderiv j (σ a)) := fun a => by
    obtain ⟨N, b, q, q'⟩ := d.reg j a ⟨_, transfer_derivation_mem G c I⟩ rfl
    refine mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero e).2 fun z => (valuation_eval_lt_one_2 k.1.1 ((R.1 ⟨_, transfer_derivation_mem G c I⟩).1 z)).ne u)) ?_
    rw [← map_pow, ← map_mul, q, map_pow, he, he, ← map_pow, ← map_mul]
    exact congrArg η (series_map_subtype_injective V (by rw [map_mul, map_pow, ← pderiv_map_1, s, s, s, ← derivative_chart_column]; exact (q' x τ (eva_108 u).1 k.2.2).symm))
  obtain ⟨a, b, z, t⟩ := exists_valuation_extension_adjoin R y
  have := h2 j (F * σ b - σ a) (by rw [map_sub, map_mul, ← q, ← he, ← he, ← map_mul, t, sub_self])
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, ← adjoin_bound_of_polynomial_relation, ← he, ← q, ← t] at this
  exact mul_left_cancel₀ ((map_ne_zero e).2 z) (by linear_combination -this)

theorem list_condition_of_different_bound (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (cm : general_type_finite_sup_condition) (pow_100 : exists_dual_derivation_basis_3) : commuting_family_product_condition := by
  rintro T m - V p κ - _ - r - G - R - can x s δ Φ φ ⟨pf, ⟨pt, fx⟩, v, l, ⟨v1, v2⟩, tg⟩
  obtain ⟨I, τ, k⟩ := (weighted_polynomial_degree T m V p G x).1 pt
  obtain ⟨L, _, η, e, h1, h2, h3, h4⟩ := exists_map_of_aeval_eq_zero_iff weighted_polynomial_degree G R k
  have c : ∀ j, separates_subsets (Φ j) r r (φ j) τ := fun j => (pf j).reg 1 (one_mem _) 1 (one_mem _) _ x I τ (by simpa using (pf j).pb) k
    (by simpa [fx] using pt)
  have co : ∀ i j, Commute (φ i) (φ j) := fun i j => RingHom.ext fun y => by
    have a := fun i j => h2 _ _ (cm T m m V p κ κ r r G G R R m κ r _ _ _ _ x I τ _ _ I τ (pf i).pb k (c i) ((fx i).1.symm ▸ k) (c j))
    obtain ⟨⟨σ, a1⟩, σ', a2⟩ := a i j, a j i
    have : ∀ a, φ i (φ j (r a)) = φ j (φ i (r a)) := fun a => e.injective ((a1 a).2.trans (.trans (congrArg η (series_map_subtype_injective V (by
      rw [(a1 a).1, (a2 a).1]
      exact congrArg τ (eq_of_agree_on_eigenvectors fun x => by
        rw [integral_lie_realization_comp (pf i).pb (pf j).pb, integral_lie_realization_comp (pf j).pb (pf i).pb, mul_comm, ((fx j).2 i).eq])))) (a2 a).2.symm))
    obtain ⟨a, b, rfl⟩ := R.2 y
    simp only [RingHom.mul_def, RingHom.comp_apply, map_div₀, this]
  have exists_congruent_lift_of_small_coordinates := parametrization_list_prod R (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun j => (pf j).exists_congruent_lift_of_small_coordinates)
  rw [List.length_ofFn] at exists_congruent_lift_of_small_coordinates
  refine ⟨co, exists_congruent_lift_of_small_coordinates, fun j₁ j₂ => ?_⟩
  have d0 : bidegree_component_1 r 0 _ := bidegree_component_map R exists_congruent_lift_of_small_coordinates (bidegree_component_div (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V j₁) (m.map_zeta_ratio_inv_action _)) (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V j₂) (m.map_zeta_ratio_inv_action _)))
  have weierstrass_invariants_and_torsion_mem := fun j => list_prod_mem_range (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun i => co i j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    (r (projective_filtration_family m V j₁) / r (projective_filtration_family m V j₂))
  generalize (List.ofFn φ).prod _ = y at d0 weierstrass_invariants_and_torsion_mem
  obtain ⟨-, ⟨c₀, hc, u⟩, t⟩ := k
  obtain ⟨D, d⟩ := pow_100 T m m V p κ κ r r G G R R can c₀ hc I ⟨_, transfer_derivation_mem G c₀ I⟩ rfl fun z => (valuation_eval_lt_one_2 pt.1 ((R.1 _).1 z)).ne u
  have := abs_charpoly_coeff_le G R
  have := Fact.mk G.1
  choose σ s1 using fun j => h2 _ _ (c j)
  obtain ⟨σ₀, s0⟩ := h2 _ _ h3
  have mp : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Fin T.n → transform_compatible (T.n + 1) A) (w : Fin (T.n + 1) → A),
      f (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) w).det = (∑ j, adjugate (of fun i b => f (M j i b)) +
        vecMulVec (Pi.single 0 1) fun i => f (w i)).det := fun f M w => by
    rw [f.map_det, map_add, map_sum]
    exact congrArg det (congrArg₂ _ (sum_congr rfl fun j _ => f.map_adjugate _) (Matrix.ext fun i b => by
      simp [vecMulVec_apply, Pi.single_apply, apply_ite f]))
  refine (d.ker y).1 (congrFun (eq_zero_of_mulVec_eq_zero (M := ∑ j, adjugate (of fun i b => D i (φ j (r (projective_filtration_family m V (I b))))) +
    vecMulVec (Pi.single 0 1) fun i => r (projective_filtration_family m V (I i))) (fun z => ?_) ?_))
  · have frame_residual := (definable_matrix_mul_eq_one (pt.1 _) (m.eval_mem_of_generators_mem_1 pt.1 _ (relation_mem_top_algebra G I)) (definable_matrix_mul_eq_one (m.eval_mem_of_generators_mem_1 pt.1 _ (m.mem_submonoid_of_conjugate_period_lattice V (K := ⊤) c₀))
      (mul_mem (pt.1 (I 0)) (m.eval_mem_of_generators_mem_1 pt.1 _ (relation_mem_top_algebra G I))) (by rwa [← map_mul, ← map_mul])).2).1
    have exists_orbit_parameters : ∀ i f, v i f = ∑ b, v i (m.z (I b)) * constantCoeff (pderiv b (τ f)) := fun i => derivation_eval_formula_1 G hc (eva_108 u).1 t (v i).toAddMonoidHom (v1 i) fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (map_smul (v i) a 1).trans (smul_eq_zero_of_right _ (by simpa using v1 i 1 1))
    have map_partial_sum := fun f => residue_eval_of_small_pderiv G hc (eva_108 u).1 t (f := f)
    refine (h1 (∑ j, adjugate (of fun i b => pderiv i (σ j (projective_filtration_family m V (I b)))) + vecMulVec (Pi.single 0 1) fun i => σ₀ (projective_filtration_family m V (I i))).det
      (by rw [← map_zero e, ← z, mp, mp]; simp only [of_apply, h4 _ _ u d _ _ _ (s1 _ _).2, ← (s0 _).2]; rfl)).ne
      ((congrArg _ (mp (V.subtype.comp constantCoeff) _ _)).trans ?_)
    simp only [RingHom.comp_apply, ← constantCoeff_map, of_apply, ← pderiv_map_1, (s1 _ _).1, (s0 _).1, t.1]
    refine exists_invertible_matrix_of_embeddings (P := of (Fin.cons (fun b => T.ev x (m.z (I b))) fun i b => v i (m.z (I b)))) (l := fun j => Fin.cons 1 (l j))
      (fun z => ?_) frame_residual (fun j => Matrix.ext fun i b => ?_) (fun j i => i.cases (fun _ => map_one _) fun i n =>
        (tg j i).2.trans (if_neg fun q => n (congrArg _ q))) fun j => ((tg j j).2.trans (if_pos rfl)).trans_lt (exists_uniform_exponent_for_matrix_coefficients G)
    · obtain ⟨w, wei_121, q⟩ := exists_vecMul_eq_zero_iff.2 z
      replace q : ∀ b, w 0 * T.ev x (m.z (I b)) + ∑ i : Fin T.n, w i.succ * v i (m.z (I b)) = 0 := fun b =>
        (Fin.sum_univ_succ _).symm.trans (congrFun q b)
      have := congrFun (v2 (w 0) (fun i => w i.succ) fun j => by
        rw [map_partial_sum _ (m.map_zeta_ratio_inv_action j), sum_congr rfl fun i _ => congrArg (w i.succ * ·) (exists_orbit_parameters i _)]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_eq_zero fun b _ => by rw [← sum_mul, ← add_mul]; exact mul_eq_zero_of_left (q b) _)
      exact wei_121 (funext (Fin.cases (by simpa [this, (is_unit_at_iff_valuation_eq_one.1 frame_residual).1] using q 0) this))
    rw [diagonal_mul, mul_apply]
    refine i.cases ((map_partial_sum _ fun t x => ?_).symm.trans (((pf j).pb x _).trans (by rw [(fx j).1]; exact (one_mul _).symm)))
      fun i => (exists_orbit_parameters i _).symm.trans ((tg j i).1 _)
    simp only [(pf j).pb _, T.adjoint_commutator_estimate, smul_comm (s j) t]
    exact m.map_zeta_ratio_inv_action _ t _
  rw [add_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct, d.integral_fraction_of_adjoin 0 y d0, sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨w, rfl⟩ := weierstrass_invariants_and_torsion_mem j
  obtain ⟨θ, exists_theta_ne_zero⟩ := exists_derivation_extension_of_separable (pf j).exists_congruent_lift_of_small_coordinates.2.1 (pf j).ins.1 (pf j).ins.2
  have sp := d.span κ (.id κ) θ.toLinearMap.toAddMonoidHom θ.leibniz
  rw [show (fun i => D i (φ j w)) = (of fun i b => D i (φ j (r (projective_filtration_family m V (I b))))) *ᵥ fun b => φ j (D b w) from funext fun i =>
    d.span κ (φ j) ((D i).toLinearMap.toAddMonoidHom.comp (φ j).toAddMonoidHom) (fun a b => (congrArg (D i) (map_mul (φ j) a b)).trans
      ((D i).leibniz _ _)) w, mulVec_mulVec, adjugate_mul, show (of fun i b => D i (φ j (r (projective_filtration_family m V (I b))))).det = 0 from
    exists_vecMul_eq_zero_iff.1 ⟨fun i => θ (r (projective_filtration_family m V (I i))), fun z =>
    exists_theta_ne_zero (Derivation.ext fun y => (sp y).trans (sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun z i) _)),
    funext fun b => (sp _).symm.trans (θ.map_algebraMap ⟨_, _, rfl⟩)⟩, zero_smul, zero_mulVec]

theorem exists_bounded_degree_map (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (cm : general_type_finite_sup_condition) (dp : commuting_family_product_condition) (transformed_chart_value : continuous_differential_condition) : sized_presentation_condition := by
  rintro T m - V p κ - _ - r - G - R - can cp x s δ Φ φ F d D S padic_field_derivation hD it hS j l
  obtain ⟨-, g, H⟩ := dp T m m V p κ κ r r G G R R can x s δ Φ φ F
  obtain ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := transformed_chart_value T m m V p κ κ r r G G R R can cp cp _ g H
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun j => hD _ (c1.1 j) (curve_point_vanishing_of_fiber_hypotheses j)
  by_cases z : r (projective_filtration_family m V l) = 0
  · simp [z, G.1.ne_zero]
  have q := c2 _ (bidegree_component_div (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V j) (m.map_zeta_ratio_inv_action _)) (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V l) (m.map_zeta_ratio_inv_action _)))
  have z' := (map_ne_zero χ).2 z
  have := (R.1 _).2 (it (P j * projective_filtration_family m V l - P l * projective_filtration_family m V j) (fun t y => by
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul, scaled_corrections_mem_valuation_subring _ t y, projective_filtration_family, eval_smul_coordinate]; ring) fun y hy => by
      obtain ⟨pt, sum_range_mul_projector, exists_integral_commutator_expansion⟩ := hS y hy
      obtain ⟨I, τ, k⟩ := (weighted_polynomial_degree T m V p G y).1 pt
      obtain ⟨L, _, η, e, h1, h2, h3, -⟩ := exists_map_of_aeval_eq_zero_iff weighted_polynomial_degree G R k
      obtain ⟨Ξ, x1, deformed_anticommutator⟩ : ∃ Ξ, separates_subsets Ξ r r (List.ofFn φ).prod τ ∧ ∀ f, T.ev y (Ξ f) = T.ev y f := by
        have : ∀ a ∈ List.ofFn φ, ∃ s g Ξ, Int_100 s g Ξ ∧ s • g • y = y ∧ separates_subsets Ξ r r a τ := List.forall_mem_ofFn_iff.2 fun j => by
          obtain ⟨γ, a, γ', a', b⟩ := exists_integral_commutator_expansion j
          have : Int_100 (s j) (γ' * δ j * γ) (((T.ρ γ'⁻¹).trans (Φ j)).trans (T.ρ γ⁻¹)) := fun x f => by
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, eval_action, (F.pf j).pb, eval_action, inv_inv, inv_inv, T.adjoint_commutator_estimate, mul_smul, mul_smul]
          exact ⟨_, _, _, this, b, (F.pf j).reg γ a γ' a' _ y I τ this k (b.symm ▸ pt)⟩
        generalize List.ofFn φ = L at this
        induction L with
        | nil => exact ⟨.refl, h3, fun _ => rfl⟩
        | cons a L ih =>
          obtain ⟨⟨s, g, Ξ, evr_100, blm_100, def_100⟩, h_arg_3910, par_102, auxiliary_height_bound⟩ := this a (.head _), ih fun a k => this a (.tail _ k)
          exact ⟨_, cm T m m V p κ κ r r G G R R m κ r _ _ _ _ y I τ _ _ I τ evr_100 k def_100 (blm_100.symm ▸ k) par_102, fun f => by
            rw [AlgEquiv.trans_apply, evr_100, blm_100, auxiliary_height_bound]⟩
      obtain ⟨⟨σ, s1⟩, σ₀, s0⟩ := h2 _ _ x1, h2 _ _ h3
      let ε := (IsLocalRing.residue V).comp ((constantCoeff (σ := Fin (T.n + 1))).comp σ₀)
      have e0 : ∀ a, (constantCoeff (σ₀ a)).1 = T.ev y a.1 := fun a => (congrArg constantCoeff (s0 a).1).trans (k.2.2.1 _)
      have e1 : ∀ a, constantCoeff (σ a) = constantCoeff (σ₀ a) := fun a => Subtype.ext
        ((congrArg constantCoeff (s1 a).1).trans ((k.2.2.1 _).trans ((deformed_anticommutator _).trans (e0 a).symm)))
      have e2 : ∀ a, ε a = 0 ↔ V.valuation (T.ev y a.1) < 1 := fun a => e0 a ▸ period_map_eq_of_normalized _
      have spe_100 : ∀ i, ε (projective_filtration_family m V i) ^ p = ε (projective_filtration_family m V i) := fun i => by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, e2]; simpa [projective_filtration_family] using sum_range_mul_projector i
      have a := (period_map_eq_of_normalized _).2 (h1 (σ₀ (P j) ^ p * σ (projective_filtration_family m V l) - σ₀ (P l) ^ p * σ (projective_filtration_family m V j)) (by
        rw [map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero p z') ((map_ne_zero _).2 z)] at q
        simp only [map_sub, map_mul, map_pow, ← (s0 _).2, ← (s1 _).2, RingHom.one_def, RingHom.id_apply, ← BinaryPolynomial_1]
        linear_combination e (r D) ^ p * (by simpa only [map_mul, map_pow] using congrArg e q :
          e (χ (r (projective_filtration_family m V j))) ^ p * _ = _ * e (χ (r (projective_filtration_family m V l))) ^ p)))
      have := Fact.mk G.1
      have := submodule_bound_of_compatible_valuations G.1 (exists_uniform_exponent_for_matrix_coefficients G)
      rw [← e2, ← pow_eq_zero_iff G.1.ne_zero, map_sub, map_mul, map_mul, sub_pow_char, mul_pow, mul_pow, spe_100, spe_100]
      simp only [map_sub, map_mul, map_pow, e1] at a
      exact a)
  rw [map_sub, map_mul, map_mul, ← BinaryPolynomial_1, ← BinaryPolynomial_1, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' padic_field_derivation, mul_comm _ (r (projective_filtration_family m V j)),
    ← div_eq_div_iff z' z] at this
  rw [← q, map_div₀, this]

end finite_scale_index.IntegralValuations.P
