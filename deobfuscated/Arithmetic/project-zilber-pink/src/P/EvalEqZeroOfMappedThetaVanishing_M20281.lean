import P.ExistsCommonAlgebraicGermScaling_M80438
import P.ExistsColumnChoiceForDetProduct_M95755
import P.Core_M89135
import P.EvalEqZeroOfMappedThetaVanishing_M51349

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.M.LinearPresentation
open finite_scale_index finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators PolynomialMethods.K PolynomialMethods.K.R PolynomialMethods.K.P AckermannBounds_1 MvPolynomial Function
open valuation_polynomial_data_1 (CompatibleLevelOperators)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds := is_lie_invariant.eval_eq_zero_of_mapped_theta_vanishing box_parametrization_principle.norm_pairing_le_of_orthogonal box_parametrization_principle.exists_bounded_conjugate_fields box_parametrization_principle.weighted_vanishing_transfer box_parametrization_principle.number_field_valuation_condition_holds_6 box_parametrization_principle.polynomial_methods_valuation_extension_principle
theorem graded_fraction_iterate_bound (g : GradedFractionGenerators F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ mem_succ_of_bounded_iteration F R := generated_subring_le g (n := 99) h R
theorem aeval_mixed_monomial_eq_specialization (x : T.X) (P : MvPolynomial m.κ Alg_100) : aeval (smul_mixed_monomial_inl m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem germ_bound_of_dvd (h : GermExpressionBound m n f) (l : n ≤ R) : GermExpressionBound m R f := h.imp fun _ q => ⟨closed_projective_embedding_mono q.1 l, q.2⟩
theorem lowering_mono (h : lowering_eq_inv_smul_raising m n f) (l : n ≤ R) : lowering_eq_inv_smul_raising m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => germ_bound_of_dvd (q.2.2.1 i) l, q.2.2.2⟩
theorem integer_estimate_mono (h : integer_exponent_data m n) (l : n ≤ R) : integer_exponent_data m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem integer_exponent_data_extension (h : integer_exponent_data m R) (j : ℕ) : integer_exponent_data m (A j R) := integer_estimate_mono h (le_growth_of_le j le_rfl)
theorem exists_polynomial_aeval_eq : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ↔ ∃ P : MvPolynomial m.κ Alg_100, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem affine_lie_morphism_of_torsion_fixed {Q : Polynomial T.R} {p : MvPolynomial m.κ Alg_100 → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ Alg_100), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[Alg_100] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem zero_free_polydisc_zero_iff {σ : Type} (h : 1 ≤ n) : ZeroFreePolydisc n (0 : MvPolynomial σ Alg_100) := C_0 (σ := σ) (R := Alg_100) ▸ zero_free_polydisc_const (zero_is_dependent h)
theorem lie_representation_data_map {L : Type} [CommRing L] [Nontrivial L] [Algebra Alg_100 L] (h : lowering_eq_inv_smul_raising m n f) (ψ : T.R →ₐ[Alg_100] L) : LieRepresentationData n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := affine_lie_morphism_of_torsion_fixed c (zero_free_polydisc_zero_iff ((c 0).elim fun _ u => projective_scaling_pos (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((map_eval_of_algebra_hom ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (map_eval_of_algebra_hom ..).2.trans_ne (a.map _).ne_zero⟩
theorem exists_normalized_general_position_point (m : T.PadicComplexRealization) : ∃ ξ : T.X, GeneralPosition_1 ξ := by
  have : Algebra.FiniteType Alg_100 (aeval m.z : _ →ₐ[Alg_100] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := siegel_height_consequence (k := Alg_100) (B := (aeval m.z : _ →ₐ[Alg_100] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ Alg_100, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt hypersurface_adjoint_relation T.denominator_ne_zero_and_spec.1)
  obtain ⟨c, u, v⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.homogeneous_system_of_integral_extension w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  obtain ⟨q, -, -, rfl⟩ := affine_lie_morphism_of_torsion_fixed (p := fun _ => True) (fun i => (exists_polynomial_aeval_eq.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using uniform_matrix_estimate_of_arithmetic (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (map_eval_of_algebra_hom ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem aeval_mem_ideal_tuple {P : MvPolynomial m.κ Alg_100} (h : P.IsHomogeneous j) : T.ideal_tuple_condition j (aeval m.z P) := fun s x => by
  simp only [← aeval_mixed_monomial_eq_specialization, show smul_mixed_monomial_inl m (s • x) = s.1 • smul_mixed_monomial_inl m x from funext fun i => (m.map_zeta_ratio_inv_action i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem coeff_aeval_eq_homogeneous (P : MvPolynomial m.κ Alg_100) (j : ℕ) : (T.recursive_weight_bound (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, weight_eq_monomial (aeval_mem_ideal_tuple (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem weight_le_of_valuation_le (h : LieRepresentationData n m.z f) : (T.recursive_weight_bound f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (exists_arithmetic_action_factorization (ψ := T.recursive_weight_bound) (LeftInverse.injective weight_polynomial_eval_one)).2 h
  refine nat_degree_root_le o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.recursive_weight_bound ∘ m.z) : _ →ₐ[Alg_100] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, coeff_aeval_eq_homogeneous,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem germ_mem_upper_algebra (h : GermExpressionBound m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.derivation_variable_mem_supported ((box_parametrization_principle.arithmetic_valuation_condition_holds R _ (dependent_map (algebraMap Alg_100 ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.coordinate_mem_of_irreducible_chart V i) _)
theorem lowering_mem_lower_algebra (h : lowering_eq_inv_smul_raising m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.sum_smul_div_pow_mem.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, dist_le_of_observable_family_close.T.is_integral_of_monic_eval_eq_zero _ q (fun i => germ_mem_upper_algebra (c i) p a b V v) e⟩
theorem polynomial_relation_of_integral (h : LieRepresentationData n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, LieRepresentationData n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[Alg_100] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[Alg_100] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (map_eval_of_algebra_hom (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.mem_subgroup_space_of_mem_top i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem field_tower_polynomial_criterion (h : LieRepresentationData n m.z f) : ∃ A, ValuationLinearAlgebra.Ari_100 m A ∧ f ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := polynomial_relation_of_integral h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (rho_mul_apply ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem elementary_symmetric_height_bound {σ τ : Type} [Fintype σ] [Fintype τ] (b : ContainsSpecialLinear_1 R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, ArithmeticProjectorData ℂ R a (c x)) (k : ℕ) : LieRepresentationData (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨s⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨t⟩
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (o097893 (coordinate_row_pairing b) _ 1)⟩
  exact lie_representation_of_projector (arithmetic_projector_transport b (dimension_le_of_card_le s) (dimension_le_of_card_le t) (o097893 (coordinate_row_pairing b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (exi_101 (coordinate_row_pairing b) 8)
    fun x => h x.1 ()) ()
variable (h : integer_exponent_data m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, LieRepresentationData R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) Alg_100) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | ZeroFreePolydisc (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := exists_normalized_general_position_point m
  have e : ∀ P : MvPolynomial _ Alg_100, aeval (Sum.elim (smul_mixed_monomial_inl m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := exists_column_choice_for_det_product h.1 h.2.1 eval_eq_zero_of_mapped_theta_vanishing c h.2.2.2.2.2 (a := smul_mixed_monomial_inl m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [aeval_mixed_monomial_eq_specialization, map_eq_zero_iff _ g] at y; rw [aeval_mixed_monomial_eq_specialization, y, map_zero]) (fun i => (exists_arithmetic_action_factorization g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem mixed_evaluation_range_condition : bounded_automorphy_condition (A 25 R) (· ∈ Set.range fun x => (smul_mixed_monomial_inl m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨h.2.1⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨c⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ Alg_100 // ZeroFreePolydisc (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (degree_bound_of_zero_free_polydisc Q.2.1)).comp
  have : bounded_automorphy_condition (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (smul_mixed_monomial_inl m) ∧
    ∀ Q : {Q : MvPolynomial _ Alg_100 // ZeroFreePolydisc (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := quotient_mem_of_not_exceptional (coordinate_row_pairing b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses u
  obtain ⟨x', e⟩ := m.specialize_of_kernel_inclusion (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := ThetaLevelHypotheses B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.mem_subgroup_space_of_mem_top i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval Alg_100 (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[Alg_100] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.homogeneous_system_of_integral_extension _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [smul_mixed_monomial_inl] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem exists_homogeneous_representative (r : LieRepresentationData R m.z f) (a : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) :
    ∃ P : MvPolynomial m.κ Alg_100, ZeroFreePolydisc (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.ideal_tuple_condition j f → P.IsHomogeneous j := by
  have b := h.1
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := exists_polynomial_aeval_eq.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.recursive_weight_bound f).support, homogeneousComponent j P) := by
    refine (weight_polynomial_eval_one f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← coeff_aeval_eq_homogeneous, e]; rfl
  have D := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) (mixed_evaluation_range_condition h (u := fun _ : Unit => f) (o097893 (coordinate_row_pairing b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .wei_100))
  obtain ⟨Q, s, t, v⟩ := rep (extend_rational_matrix_algebra b 27) (le_growth_of_le _ h.2.1) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 27 (h := D)) (P := map (algebraMap Alg_100 ℂ) _) (le_growth_of_le _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (weight_le_of_valuation_le r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, aeval_mixed_monomial_eq_specialization, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, closed_projective_embedding_mono s (weighted_polynomial_submodule_of_lattice_pairs 19 27 R).le, eq_of_agree_on_eigenvectors fun x => (v (_, _) ⟨x, rfl⟩).trans (aeval_mixed_monomial_eq_specialization ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [weight_eq_monomial d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem lowering_of_lie_representation (r : LieRepresentationData R m.z f) : lowering_eq_inv_smul_raising m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := polynomial_relation_of_integral r
  obtain ⟨ξ, g⟩ := exists_normalized_general_position_point m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (le_growth_of_le _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, zero_free_polydisc_zero_iff (exists_rescaled_parameter_bounds (extend_rational_matrix_algebra h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : LieRepresentationData (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact elementary_symmetric_height_bound (extend_rational_matrix_algebra h.1 11) (le_growth_of_le 11 h.2.1) (le_growth_of_le 11 d) (c := fun x : s => T.ev ξ x) (fun x => projector_data_of_lie_representation h.1 h.2.1 ((exists_arithmetic_action_factorization g).2 (q _ x.2))) _
  rw [exists_arithmetic_action_factorization g, weighted_polynomial_submodule_of_lattice_pairs] at k
  obtain ⟨P, u, v, -⟩ := exists_homogeneous_representative (integer_exponent_data_extension h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [weighted_polynomial_submodule_of_lattice_pairs] at u
  exact ⟨P, u, v⟩
omit h
variable (g : GradedFractionGenerators F)
include g
theorem projector_data_fst : parametrization_local_valuation_hypothesis (mem_succ_of_bounded_iteration F) := fun _ _ _ _ R b p q _ _ _ u v => arithmetic_projector_mono_1 (K.R.projector_data_fst b p q (o097893 (coordinate_row_pairing b) _ 0) u v) (graded_fraction_iterate_bound g R 18)
theorem valuation_comparison_divisibility_consequence : intermediate_field_valuation_bound F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.valuation_comparison_divisibility_consequence b s box_parametrization_principle.flat t h p a (((index_monotonicity (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem exists_pullback_graph_subgroup : graded_vanishing_filtration_bound_1 (mem_succ_of_bounded_iteration F) := fun _ _ R h _ _ _ c r => expression_bound_condition_mono (mixed_evaluation_range_condition h c fun i => lie_representation_data_map (r i) (.id _ _)) (graded_fraction_iterate_bound g R 25)
theorem exists_uniform_residue_bound : local_field_valuation_condition_2 (mem_succ_of_bounded_iteration F) := fun _ _ R h _ => ⟨fun _ a r => lowering_mono (lowering_of_lie_representation h ((exists_arithmetic_action_factorization a).1 (lie_representation_of_projector r ()))) (graded_fraction_iterate_bound g R 75), fun s =>
  ⟨fun _ => arithmetic_projector_mono_1 (projector_data_of_lie_representation h.1 h.2.1 (lie_representation_data_map s _)) (graded_fraction_iterate_bound g R 11), lowering_mem_lower_algebra s, fun _ _ _ a => (exists_homogeneous_representative h (lie_representation_data_map s (.id _ _)) a).imp fun _ u =>
    ⟨closed_projective_embedding_mono u.1 (graded_fraction_iterate_bound g R 46), u.2.1⟩, field_tower_polynomial_criterion (lie_representation_data_map s (.id _ _))⟩⟩

end PolynomialMethods.M.LinearPresentation
