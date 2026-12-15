import P.ExistsBoundedRadicalCertificate_M23651
import P.WeightedIrreducibilityBounds_M56581
import P.MatrixComparisonOfLocalData_M50368

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses ValuativeRankOneBounds)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization)
open PolynomialMethods.C.HomogeneousCoordinates (BoundedFiltration_1)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : BoundedMatrixComparison B N n}
theorem iterated_derivative_growth {S : ℕ → B → Prop} (k : BoundedFiltration_1 R S) (exists_symplectic_action_with_shift : N ≤ R) (n1 : n ≤ R) (ok : P.AffineRelationSystem) (bounded_complexity_of_uniform_implication : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (tendsto_diagonal_of_uniform : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.exists_glued_residue_data u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.exists_glued_residue_data [i] b p - P.l i p * P.exists_glued_residue_data [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.exists_glued_residue_data w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace exists_symplectic_action_with_shift := (Fintype.card_fin N).trans_le exists_symplectic_action_with_shift
  have e : ∀ i u a, P.exists_glued_residue_data (i :: u) a = P.d i ∘ P.exists_glued_residue_data u a + P.exists_glued_residue_data u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using tendsto_diagonal_of_uniform (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.exists_glued_residue_data u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.pointwise_sum_mem ((Fintype.card_fin n).trans_le n1) fun i =>
        k.fg_adjoin_and_is_transcendence_basis (k.mul (tendsto_diagonal_of_uniform [] i (by simp) q) (tendsto_diagonal_of_uniform _ _ (by simp) p)) (k.mul (tendsto_diagonal_of_uniform [] i (by simp) p) (tendsto_diagonal_of_uniform _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.exists_glued_residue_data (i :: u) a ᵥ* P.c p) q = P.d i ((P.exists_glued_residue_data u a ᵥ* P.c p) q) + (∑ l, (P.exists_glued_residue_data u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.exists_glued_residue_data u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.aev_100 i p), vecMul_add, vecMul_add, ← vecMul_vecMul, matrix_relation_combine, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (bounded_complexity_of_uniform_implication i _ _ (by omega) (ih p q)) (k.add (k.dot_singleton_coordinate exists_symplectic_action_with_shift (ih p) fun l => k.le (g i l q)) (k.dot_singleton_coordinate exists_symplectic_action_with_shift (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem coefficients_mem_range (ok : P.AffineRelationSystem) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.exists_glued_residue_data w b = Pi.single i 1) : ∃ P' : BoundedMatrixComparison B' N n, P'.AffineRelationSystem ∧ P'.bounded_lattice_pairs_of_mem φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : BoundedMatrixComparison B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.bounded_lattice_pairs_of_mem φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', affine_relations_of_mem_span up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((map_glued_data up w b).trans s) k).symm)⟩
end
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ψ : T.F →+* μ.M} {x : T.X}
theorem homogeneous_circuit_bound (el : fib_100.number_field_elimination_condition) (mul_le_small_rpow : intermediate_field_valuation_bound_6) (fs : finite_matrix_bound) (va : prime_field_principle) (pt : etale_solution_specialization_lift) (fr : weighted_irreducibility_automorphism_condition) (hk : differential_lie_comparison_factorization) (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) {s : ValuativeRankOneBounds} {l : ℕ}
    {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {ν 𝒬 E₀} (sh : HomogeneousMonomialCircuit s H ν 𝒬) (finite_closure_of_mul_sub_mul : ProductCoordinateModel D s E₀) {a : ArithmeticConvexChart m s.m} {P : BoundedMatrixComparison a.A s.N s.m} {c : WeightedAutomorphyFactor μ s.m} {𝓔}
    (dt : ModularDivisibilityData o ψ a P c 𝓔) (eval_annihilator_eq_zero_iff : polynomial_matrix_compatibility P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (nilpotent_ad_exp : T.ev x a.u ≠ 0)
    (W : ∀ a : ArithmeticConvexChart m s.m, BoundedMatrixComparison a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : FermionicVacuumRelations o m H 𝒬 E₀, ModularDivisibilityData o ψ b.toArithmeticConvexChart b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.toArithmeticConvexChart b.P := by
  classical
  obtain ⟨exists_common_period_mod_ideal, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have weierstrass_invariants_and_torsion_mem := dt.weierstrass_invariants_and_torsion_mem
  have f := fun x ε (h : a.EtaleSolution x ε) => fr D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul K μ c a.A P _ 𝓔 _ ε ok dt.re (weierstrass_invariants_and_torsion_mem x (generated_algebra_of_eval_ne_zero a h.1)) (integral_matrix_of_etale_solution transcendence_basis_specialization_step h)
  have iso : ∀ x ε, a.EtaleSolution x ε → ∃ g, OrderedFamilyIso P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 eval_annihilator_eq_zero_iff).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.is_unit_of_invertible_change, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q eval_annihilator_eq_zero_iff).1, fun γ p => ?_, fun integral_projection_criterion z hd => ?_⟩, fun x w u localize_at_element wei_121 => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => nilpotent_ad_exp (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ integral_extension_map_1 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← substitution_comp_1, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (chart_element_mem_group a γ p ▸ (T.eval_smul_transform γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => fixed_of_conjugate_fixed q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.is_unit_of_invertible_change b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (mul_le_small_rpow _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : transform_compatible s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, BoundedMatrixComparison.estimate_of_single_depth_weight]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((transcendence_basis_specialization_step.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (is_complex_matrix_lift.tendsto_of_flat_valuation_transfer (projection_mem o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (projection_mem o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (exists_coprime_multiplier a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := matrix_comparison_of_local_data mul_le_small_rpow va pt hk transcendence_basis_specialization_step dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ Q : Polynomial ℚ, V * intermediate_field_of_polynomial_hypotheses (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show intermediate_field_of_polynomial_hypotheses _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine congruence_orbit_bound (sh.exists_uniformization_lattice.1 ▸ sh.exists_uniformization_lattice.2.1.scaled_mul_mem_filtration) gi (fun f => integral_projection_criterion _ _ (val_bot_of_val (h.2 f))) (fun i j => integral_projection_criterion _ _ (v i j)) Q
      (gi.1.mul_left_cancel (analytic_growth_of_local_bounds (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← exists_uniform_valuation_bound_of_is_algebraic, ← a3]
    exact congrArg (fun M : transform_compatible D.n ℂ => g * (V * M)) (map_matrix_ad (Rat.castHom ℂ) z).symm
  · have exists_ring_maps_with_nilpotent_images : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := differentiable_chart_and_eventual_inverse K localize_at_element (Metric.mem_ball_self one_pos)
      wei_121 ▸ ((analytic_matrix_data.Ab.tendsto_chart_point_within K.toHomogeneousConePresentation (localize_at_element.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_on_section_eval K o a.hu.1 _
      (projection_mem o x)).tendsto.comp exists_ring_maps_with_nilpotent_images).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (localize_at_element.2.1 z p1)).1
    have r := e ▸ weierstrass_invariants_and_torsion_mem _ (generated_algebra_of_eval_ne_zero a p2)
    have v := e ▸ integral_matrix_of_etale_solution transcendence_basis_specialization_step h
    have h_loc_19584 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (integral_matrix_of_etale_solution transcendence_basis_specialization_step (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (localize_at_element.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_at_basis_expansion localize_at_element p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_at_basis_expansion localize_at_element p1 r (h_loc_19584 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (is_complex_matrix_lift.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_loc_19584 i k, rfl⟩) i k).2)

end finite_scale_index.valuation_matrix_subring.P
